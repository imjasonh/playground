output "enabled" {
  description = "Whether the GCP reconciler stack is enabled."
  value       = var.enable_reconciler
}

output "reconciler_uris" {
  description = "Regional Cloud Run URIs for gh-reconciler (empty when enable_reconciler = false)."
  value       = var.enable_reconciler ? module.reconciler[0].reconciler-uris : {}
}

output "workqueue_bucket" {
  description = "GCS bucket backing the driftless workqueue (null when enable_reconciler = false)."
  value       = var.enable_reconciler ? module.reconciler[0].bucket : null
}

output "cloudevent_broker_ingress" {
  description = "CloudEvents broker ingress service name (null when enable_reconciler = false)."
  value       = var.enable_reconciler ? module.cloudevent_broker[0].ingress.name : null
}

output "reconciler_service_account" {
  description = "Service account email used by gh-reconciler (null when enable_reconciler = false)."
  value       = var.enable_reconciler ? google_service_account.reconciler[0].email : null
}
