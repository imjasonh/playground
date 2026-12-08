# GCP deployment for ci-substrate's GKE cluster, Agent Substrate components,
# GitHub event reconciler, CloudEvents broker, and workqueue using
# chainguard-dev/terraform-infra-common and
# driftlessaf/terraform-infra-reconcilers.

locals {
  enabled         = var.enable_reconciler
  cluster_enabled = var.enable_cluster
  net_enabled     = local.enabled || local.cluster_enabled
  regions_set     = toset(local.enabled ? var.regions : [])

  cas_sa_email = (
    var.cas_service_account != "" ? var.cas_service_account :
    (local.cluster_enabled ? google_service_account.cas[0].email : "")
  )

  cas_http_addr = (
    var.cas_http_addr != "" ? var.cas_http_addr :
    (local.cluster_enabled ? "http://${try(kubernetes_service.cas_internal[0].status[0].load_balancer[0].ingress[0].ip, "cas.ci-substrate.svc.cluster.local")}:8080" : "")
  )

  cas_token_secret_id = (
    var.cas_token_secret != "" ? var.cas_token_secret :
    (local.cluster_enabled ? google_secret_manager_secret.cas_token[0].secret_id : "")
  )

  webhook_secret_adder = (
    var.github_webhook_secret_adder != "" ? var.github_webhook_secret_adder :
    (local.enabled ? "serviceAccount:${google_service_account.reconciler[0].email}" : "")
  )
}

# Regional VPC + subnets shared by the GKE cluster and Cloud Run direct VPC egress.
module "networking" {
  count  = local.net_enabled ? 1 : 0
  source = "github.com/chainguard-dev/terraform-infra-common//modules/networking?ref=5d5a3da2d1aa0fb0f2218ccfb1c90efaf524e4c8" # v1.115.0

  name       = "${var.name}-net"
  project_id = var.project_id
  regions    = var.regions
  team       = var.team

  depends_on = [google_project_service.services]
}

# CloudEvents 1.0 broker (regional ingress Cloud Run service + Pub/Sub topics).
module "cloudevent_broker" {
  count  = local.enabled ? 1 : 0
  source = "github.com/chainguard-dev/terraform-infra-common//modules/cloudevent-broker?ref=5d5a3da2d1aa0fb0f2218ccfb1c90efaf524e4c8" # v1.115.0

  name                  = "${var.name}-broker"
  project_id            = var.project_id
  regions               = module.networking[0].regional-networks
  notification_channels = var.notification_channels
  team                  = var.team
  deletion_protection   = var.deletion_protection
}

# Authorize cas's GKE Workload Identity GSA to publish dev.ci-substrate.*
# CloudEvents directly to the broker ingress using BES_WEBHOOK_AUTH=gcp.
module "cas_publishes_events" {
  for_each = local.enabled && local.cas_sa_email != "" ? local.regions_set : toset([])
  source   = "github.com/chainguard-dev/terraform-infra-common//modules/authorize-private-service?ref=5d5a3da2d1aa0fb0f2218ccfb1c90efaf524e4c8" # v1.115.0

  project_id      = var.project_id
  region          = each.key
  name            = module.cloudevent_broker[0].ingress.name
  service-account = local.cas_sa_email
}

# GitHub webhook trampoline publishing dev.chainguard.github.* CloudEvents into
# the CloudEvents broker.
module "github_events" {
  count  = local.enabled ? 1 : 0
  source = "github.com/chainguard-dev/terraform-infra-common//modules/github-events?ref=5d5a3da2d1aa0fb0f2218ccfb1c90efaf524e4c8" # v1.115.0

  name                  = "${var.name}-gh-events"
  project_id            = var.project_id
  regions               = module.networking[0].regional-networks
  ingress               = module.cloudevent_broker[0].ingress
  notification_channels = var.notification_channels
  secret_version_adder  = local.webhook_secret_adder
  github_organizations  = var.github_organizations
  team                  = var.team
  deletion_protection   = var.deletion_protection
}

# Dedicated service account for the gh-reconciler Cloud Run service.
resource "google_service_account" "reconciler" {
  count = local.enabled ? 1 : 0

  account_id   = "${var.name}-reconciler"
  display_name = "ci-substrate GitHub event reconciler"
  project      = var.project_id
}

# Grant gh-reconciler read access to the cas tenant token secret.
resource "google_secret_manager_secret_iam_member" "reconciler_cas_token" {
  count = local.enabled && local.cas_token_secret_id != "" ? 1 : 0

  project   = var.project_id
  secret_id = local.cas_token_secret_id
  role      = "roles/secretmanager.secretAccessor"
  member    = "serviceAccount:${google_service_account.reconciler[0].email}"
}

# Driftless regional Go reconciler + GCS-backed workqueue running cmd/gh-reconciler.
module "reconciler" {
  count  = local.enabled ? 1 : 0
  source = "github.com/driftlessaf/terraform-infra-reconcilers//modules/regional-go-reconciler?ref=1a2b717f1d3ab9d0d466b5f548f98b5645da21e1" # v0.6.63

  name                  = "${var.name}-reconciler"
  project_id            = var.project_id
  regions               = module.networking[0].regional-networks
  service_account       = google_service_account.reconciler[0].email
  notification_channels = var.notification_channels
  team                  = var.team
  deletion_protection   = var.deletion_protection

  containers = {
    reconciler = {
      source = {
        working_dir = "${path.module}/.."
        importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/gh-reconciler"
      }
      ports = [{ container_port = 8080 }]
      env = concat(
        [
          { name = "CAS_HTTP_ADDR", value = local.cas_http_addr },
          { name = "INSTANCE", value = var.cas_instance },
          { name = "CHECK_NAME", value = var.check_name },
          { name = "TARGETS", value = var.targets },
          { name = "FLAGS", value = var.flags },
          { name = "BAZEL_VERSION", value = var.bazel_version },
          { name = "FALLBACK_ENV", value = var.fallback_env },
          { name = "FALLBACK_CMD", value = var.fallback_cmd },
        ],
        local.cas_token_secret_id != "" ? [
          {
            name = "CAS_TOKEN"
            value_source = {
              secret_key_ref = {
                secret  = local.cas_token_secret_id
                version = "latest"
              }
            }
          }
        ] : []
      )
    }
  }

  depends_on = [google_artifact_registry_repository.images]
}

# Route GitHub pull_request and check_run CloudEvents into the reconciler workqueue.
module "github_events_to_workqueue" {
  count  = local.enabled ? 1 : 0
  source = "github.com/driftlessaf/terraform-infra-reconcilers//modules/cloudevents-workqueue?ref=1a2b717f1d3ab9d0d466b5f548f98b5645da21e1" # v0.6.63

  name                  = "${var.name}-gh-wq"
  project_id            = var.project_id
  regions               = module.networking[0].regional-networks
  broker                = module.cloudevent_broker[0].broker
  workqueue             = module.reconciler[0].receiver
  extension_key         = "pullrequesturl"
  notification_channels = var.notification_channels
  team                  = var.team
  deletion_protection   = var.deletion_protection

  filters = [
    { type = "dev.chainguard.github.pull_request" },
    { type = "dev.chainguard.github.check_run" },
  ]
}

# Route ci-substrate completion CloudEvents (emitted with ce-workqueuekey by cas)
# straight into the same reconciler workqueue.
module "substrate_events_to_workqueue" {
  count  = local.enabled ? 1 : 0
  source = "github.com/driftlessaf/terraform-infra-reconcilers//modules/cloudevents-workqueue?ref=1a2b717f1d3ab9d0d466b5f548f98b5645da21e1" # v0.6.63

  name                  = "${var.name}-cas-wq"
  project_id            = var.project_id
  regions               = module.networking[0].regional-networks
  broker                = module.cloudevent_broker[0].broker
  workqueue             = module.reconciler[0].receiver
  extension_key         = "workqueuekey"
  notification_channels = var.notification_channels
  team                  = var.team
  deletion_protection   = var.deletion_protection

  filters = [
    { type = "dev.ci-substrate.graph.finished" },
    { type = "dev.ci-substrate.bes.invocation.finished" },
  ]
}
