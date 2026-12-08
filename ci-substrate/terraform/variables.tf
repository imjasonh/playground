variable "enable_reconciler" {
  description = "Master toggle for deploying the GitHub event reconciler, CloudEvents broker, workqueue, and networking to GCP. Defaults to false (no-op plan/apply)."
  type        = bool
  default     = false
}

variable "project_id" {
  description = "GCP project ID."
  type        = string
}

variable "regions" {
  description = "GCP regions to deploy the CloudEvents broker, GitHub webhook ingress, and reconciler into."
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

variable "cas_http_addr" {
  description = "Base HTTP(S) URL of ci-substrate's cas control plane (/graphs and /graphs/cache/{key})."
  type        = string
  default     = ""
}

variable "cas_instance" {
  description = "REAPI / cas tenant instance name."
  type        = string
  default     = "tenant-a"
}

variable "cas_token_secret" {
  description = "Secret Manager secret ID (in project_id) holding the x-ci-substrate-tenant token used by gh-reconciler."
  type        = string
  default     = ""
}

variable "cas_service_account" {
  description = "Optional GKE Workload Identity Google Service Account email for cas. When set, grants roles/run.invoker on the CloudEvents broker ingress so cas emits dev.ci-substrate.graph.finished and dev.ci-substrate.bes.invocation.finished with BES_WEBHOOK_AUTH=gcp."
  type        = string
  default     = ""
}

variable "github_organizations" {
  description = "Comma-separated list of GitHub organizations allowed by github-events."
  type        = string
  default     = ""
}

variable "github_webhook_secret_adder" {
  description = "IAM member (e.g. user:you@example.com or group:...) allowed to populate GitHub webhook secret versions."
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
