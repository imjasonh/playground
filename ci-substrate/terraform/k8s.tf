# In-cluster ci-substrate control plane (cas, cascache, casfs-csi, pool) and
# Agent Substrate bootstrap installed into the GKE Standard cluster.
#
# In-cluster Kubernetes resources and Agent Substrate are applied by
# scripts/install-substrate-gke.sh via terraform_data so a greenfield
# `tofu plan` / `tofu apply` converges in a single pass without waiting on
# a pre-existing cluster endpoint for the kubernetes provider.

locals {
  cas_webhook_url = (
    local.enabled && local.cas_sa_email != "" ?
    module.cas_publishes_events[var.regions[0]].uri : ""
  )
}

# Static internal IP on the shared VPC subnet for cas's Internal LoadBalancer
# Service, so Cloud Run gh-reconciler knows CAS_HTTP_ADDR at plan/apply time.
resource "google_compute_address" "cas_internal" {
  count        = local.cluster_enabled ? 1 : 0
  name         = "${var.name}-cas-internal"
  project      = var.project_id
  region       = var.regions[0]
  address_type = "INTERNAL"
  subnetwork   = module.networking[0].regional-networks[var.regions[0]].subnet
  purpose      = "GCE_ENDPOINT"

  depends_on = [google_project_service.services]
}

# Build ci-substrate container images with ko into the project's Artifact Registry.
resource "ko_build" "cas" {
  count       = local.cluster_enabled ? 1 : 0
  importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/cas"
  working_dir = abspath("${path.module}/..")
  platforms   = ["linux/amd64"]
  sbom        = "none"
  env         = ["CGO_ENABLED=0", "GOFLAGS=-buildvcs=false"]

  depends_on = [google_artifact_registry_repository.images]
}

resource "ko_build" "cascache" {
  count       = local.cluster_enabled ? 1 : 0
  importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/cascache"
  working_dir = abspath("${path.module}/..")
  platforms   = ["linux/amd64"]
  sbom        = "none"
  env         = ["CGO_ENABLED=0", "GOFLAGS=-buildvcs=false"]

  depends_on = [google_artifact_registry_repository.images]
}

resource "ko_build" "casfs_csi" {
  count       = local.cluster_enabled ? 1 : 0
  importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/casfs-csi"
  working_dir = abspath("${path.module}/..")
  platforms   = ["linux/amd64"]
  sbom        = "none"
  env         = ["CGO_ENABLED=0", "GOFLAGS=-buildvcs=false"]

  depends_on = [google_artifact_registry_repository.images]
}

resource "ko_build" "pool" {
  count       = local.cluster_enabled ? 1 : 0
  importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/pool"
  working_dir = abspath("${path.module}/..")
  platforms   = ["linux/amd64"]
  sbom        = "none"
  env         = ["CGO_ENABLED=0", "GOFLAGS=-buildvcs=false"]

  depends_on = [google_artifact_registry_repository.images]
}

resource "ko_build" "runner" {
  count       = local.cluster_enabled ? 1 : 0
  importpath  = "github.com/imjasonh/playground/ci-substrate/cmd/runner"
  working_dir = abspath("${path.module}/..")
  base_image  = "cgr.dev/chainguard/bash:latest"
  platforms   = ["linux/amd64"]
  sbom        = "none"
  env         = ["CGO_ENABLED=0", "GOFLAGS=-buildvcs=false"]

  depends_on = [google_artifact_registry_repository.images]
}

# Generated tenant token shared between cas (in-cluster Kubernetes Secret) and
# gh-reconciler (Secret Manager) when var.cas_token_secret is not supplied.
resource "random_password" "cas_tenant_token" {
  count   = local.cluster_enabled && var.cas_token_secret == "" ? 1 : 0
  length  = 40
  special = false
}

resource "google_secret_manager_secret" "cas_token" {
  count     = local.cluster_enabled && var.cas_token_secret == "" ? 1 : 0
  project   = var.project_id
  secret_id = "${var.name}-cas-token"

  replication {
    auto {}
  }

  depends_on = [google_project_service.services]
}

resource "google_secret_manager_secret_version" "cas_token" {
  count       = local.cluster_enabled && var.cas_token_secret == "" ? 1 : 0
  secret      = google_secret_manager_secret.cas_token[0].id
  secret_data = random_password.cas_tenant_token[0].result
}

# Install ci-substrate control plane (cas, cascache, casfs-csi, pool) and
# Agent Substrate (ate-system, WorkerPools, AccessPolicy, CSIDriverConfig,
# StorageClass, and ActorTemplates including ci-bazel-driver) into GKE.
resource "terraform_data" "install_cluster_components" {
  count = local.cluster_enabled && var.install_agent_substrate ? 1 : 0

  triggers_replace = [
    var.substrate_version,
    ko_build.cas[0].image_ref,
    ko_build.cascache[0].image_ref,
    ko_build.casfs_csi[0].image_ref,
    ko_build.pool[0].image_ref,
    ko_build.runner[0].image_ref,
    local.cas_webhook_url,
    google_compute_address.cas_internal[0].address,
    filesha256("${path.module}/../scripts/install-substrate-gke.sh"),
    filesha256("${path.module}/../deploy/00-namespace-and-config.yaml"),
    filesha256("${path.module}/../deploy/10-cas.yaml"),
    filesha256("${path.module}/../deploy/20-cascache.yaml"),
    filesha256("${path.module}/../deploy/substrate/workerpool.yaml"),
    filesha256("${path.module}/../deploy/substrate/casfs-csi.yaml"),
    filesha256("${path.module}/../deploy/substrate/pool.yaml"),
    filesha256("${path.module}/../deploy/substrate/runner-template.yaml"),
    filesha256("${path.module}/../deploy/substrate/runner-env-template.yaml"),
    filesha256("${path.module}/../deploy/substrate/bazel-driver-template.yaml"),
  ]

  provisioner "local-exec" {
    command = "${path.module}/../scripts/install-substrate-gke.sh"
    environment = {
      PROJECT_ID        = var.project_id
      REGION            = var.regions[0]
      CLUSTER_NAME      = var.name
      SUBSTRATE_VERSION = var.substrate_version
      CAS_IMAGE         = ko_build.cas[0].image_ref
      CASCACHE_IMAGE    = ko_build.cascache[0].image_ref
      CASFS_CSI_IMAGE   = ko_build.casfs_csi[0].image_ref
      POOL_IMAGE        = ko_build.pool[0].image_ref
      RUNNER_IMAGE      = ko_build.runner[0].image_ref
      CAS_SA_EMAIL      = local.cas_sa_email
      CAS_INTERNAL_IP   = google_compute_address.cas_internal[0].address
      CAS_WEBHOOK_URL   = local.cas_webhook_url
      CAS_TENANT_TOKEN  = var.cas_token_secret == "" ? random_password.cas_tenant_token[0].result : ""
      TENANT            = var.cas_instance
    }
  }

  depends_on = [
    module.gke,
    google_service_account_iam_member.cas_wi,
    google_secret_manager_secret_version.cas_token,
  ]
}
