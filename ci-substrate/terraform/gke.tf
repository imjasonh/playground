# GKE Standard cluster for ci-substrate + Agent Substrate, using
# chainguard-dev/terraform-infra-common//modules/gke with the two-pool layout
# (always-on + autoscaled spot burst) required by Agent Substrate.

resource "google_project_service" "services" {
  for_each = toset(local.enabled || local.cluster_enabled ? [
    "artifactregistry.googleapis.com",
    "cloudscheduler.googleapis.com",
    "cloudtrace.googleapis.com",
    "compute.googleapis.com",
    "container.googleapis.com",
    "logging.googleapis.com",
    "monitoring.googleapis.com",
    "pubsub.googleapis.com",
    "run.googleapis.com",
    "secretmanager.googleapis.com",
    "storage.googleapis.com",
  ] : [])

  service            = each.key
  disable_on_destroy = false
}

resource "google_artifact_registry_repository" "images" {
  count = local.enabled || local.cluster_enabled ? 1 : 0

  repository_id = var.name
  location      = var.regions[0]
  format        = "DOCKER"

  depends_on = [google_project_service.services]
}

module "gke" {
  count  = local.cluster_enabled ? 1 : 0
  source = "github.com/chainguard-dev/terraform-infra-common//modules/gke?ref=5d5a3da2d1aa0fb0f2218ccfb1c90efaf524e4c8" # v1.115.0

  name       = var.name
  project    = var.project_id
  region     = var.regions[0]
  network    = module.networking[0].network_id
  subnetwork = module.networking[0].regional-networks[var.regions[0]].subnet
  team       = var.team

  # Expose the IAM-authenticated *.gke.goog DNS control-plane endpoint so
  # GitHub Actions runners can apply Kubernetes manifests without static IPs.
  dns_endpoint_allow_external_traffic = true

  pools = {
    always-on = {
      min_node_count = 1
      max_node_count = 1
      machine_type   = var.gke_always_on_machine_type
      labels = {
        "ci-substrate.imjasonh.com/always-on" = "true"
      }
      taints = [
        {
          key    = "ci-substrate.imjasonh.com/always-on"
          value  = "true"
          effect = "NO_SCHEDULE"
        }
      ]
    }
    burst = {
      min_node_count = 0
      max_node_count = var.gke_burst_max_nodes
      machine_type   = var.gke_burst_machine_type
      spot           = true
      labels = {
        "ci-substrate.imjasonh.com/burst" = "true"
      }
    }
  }

  depends_on = [google_project_service.services]
}

# Workload Identity Google Service Account for the in-cluster cas StatefulSet.
resource "google_service_account" "cas" {
  count = local.cluster_enabled && var.cas_service_account == "" ? 1 : 0

  account_id   = "${var.name}-cas"
  display_name = "ci-substrate cas control plane"
  project      = var.project_id
}

resource "google_service_account_iam_member" "cas_wi" {
  count = local.cluster_enabled && var.cas_service_account == "" ? 1 : 0

  service_account_id = google_service_account.cas[0].name
  role               = "roles/iam.workloadIdentityUser"
  member             = "serviceAccount:${var.project_id}.svc.id.goog[ci-substrate/cas]"

  depends_on = [module.gke]
}

resource "google_project_iam_member" "cas_telemetry" {
  for_each = toset(local.cluster_enabled && var.cas_service_account == "" ? [
    "roles/cloudtrace.agent",
    "roles/logging.logWriter",
    "roles/monitoring.metricWriter",
  ] : [])

  project = var.project_id
  role    = each.value
  member  = "serviceAccount:${google_service_account.cas[0].email}"
}
