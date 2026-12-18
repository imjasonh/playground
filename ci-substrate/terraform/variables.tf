variable "enable_reconciler" {
  description = "Deploy the GitHub event reconciler, CloudEvents broker, workqueue, and VPC networking to GCP."
  type        = bool
  default     = true
}

variable "enable_cluster" {
  description = "Deploy the GKE Standard cluster with always-on/burst node pools, ci-substrate control plane (cas, cascache, casfs-csi, pool), and Agent Substrate."
  type        = bool
  default     = true
}

variable "install_agent_substrate" {
  description = "Run scripts/install-substrate-gke.sh after GKE creation to install agent-substrate/substrate, WorkerPools, AccessPolicy, and ActorTemplates (including ci-bazel-driver)."
  type        = bool
  default     = true
}

variable "project_id" {
  description = "GCP project ID."
  type        = string
}

variable "regions" {
  description = "GCP regions to deploy the CloudEvents broker, GitHub webhook ingress, and reconciler into. The GKE cluster is created in regions[0]."
  type        = list(string)
  default     = ["us-central1"]
}

variable "name" {
  description = "Base name prefix for GCP resources."
  type        = string
  default     = "ci-substrate"
}

variable "team" {
  description = "Team label applied to terraform-infra-common and driftlessaf resources."
  type        = string
  default     = "ci-substrate"
}

variable "ko_repo" {
  description = "Optional Artifact Registry repository path for ko image builds. Defaults to <regions[0]>-docker.pkg.dev/<project_id>/<name>."
  type        = string
  default     = ""
}

variable "notification_channels" {
  description = "Cloud Monitoring notification channel IDs for alerts."
  type        = list(string)
  default     = []
}

variable "deletion_protection" {
  description = "Whether to enable deletion protection on Cloud Run services and workqueue resources."
  type        = bool
  default     = true
}

variable "gke_always_on_machine_type" {
  description = "Machine type for the 1-node always-on GKE pool hosting Substrate control plane, cas, pool, and ci-runner-base."
  type        = string
  default     = "e2-standard-8"
}

variable "gke_burst_machine_type" {
  description = "Machine type for the autoscaled spot burst GKE pool hosting ci-runner and bazel-driver workers."
  type        = string
  default     = "e2-standard-4"
}

variable "gke_burst_max_nodes" {
  description = "Maximum node count for the autoscaled burst GKE pool (scales down to 0 when idle)."
  type        = number
  default     = 4
}

variable "substrate_version" {
  description = "Agent Substrate release tag to install in the GKE cluster (must match go.ate.dev/substrate in go.mod)."
  type        = string
  default     = "v1.0.1"
}

variable "cas_http_addr" {
  description = "Optional override for cas's HTTP(S) URL. When empty and enable_cluster=true, defaults to the cluster's internal LoadBalancer Service for cas."
  type        = string
  default     = ""
}

variable "cas_instance" {
  description = "REAPI / cas tenant instance name."
  type        = string
  default     = "tenant-a"
}

variable "cas_token_secret" {
  description = "Optional existing Secret Manager secret ID holding the x-ci-substrate-tenant token. When empty and enable_cluster=true, Terraform generates a secret and wires it to both cas and gh-reconciler."
  type        = string
  default     = ""
}

variable "cas_service_account" {
  description = "Optional GKE Workload Identity Google Service Account email for cas. When empty and enable_cluster=true, uses the service account created by this stack."
  type        = string
  default     = ""
}

variable "github_organizations" {
  description = "Comma-separated list of GitHub organizations allowed by github-events."
  type        = string
  default     = "imjasonh"
}

variable "github_webhook_secret_adder" {
  description = "IAM member allowed to populate GitHub webhook secret versions. Defaults to the reconciler service account when empty."
  type        = string
  default     = ""
}

variable "check_name" {
  description = "GitHub Check Run name."
  type        = string
  default     = "ci-substrate"
}

variable "targets" {
  description = "Comma-separated Bazel target patterns to analyze and build."
  type        = string
  default     = "//..."
}

variable "flags" {
  description = "Comma-separated Bazel build flags included in the cross-commit analysis cache key."
  type        = string
  default     = ""
}

variable "bazel_version" {
  description = "Bazel version included in the cross-commit analysis cache key."
  type        = string
  default     = ""
}

variable "fallback_env" {
  description = "Substrate environment tag (ci-substrate/env) for cache misses and Option 2 fallbacks."
  type        = string
  default     = "bazel-driver"
}

variable "fallback_cmd" {
  description = "Command executed inside the bazel-driver actor on cache misses / Option 2 fallbacks."
  type        = string
  default     = "bazel-driver-run"
}
