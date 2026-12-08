output "url" {
  description = "Primary HTTPS URL for gh-reconciler (required by .github/scripts/deploy-gcp.sh)."
  value       = var.enable_reconciler ? module.reconciler[0].reconciler-uris[var.regions[0]] : ""
}

output "enabled" {
  description = "Whether the GCP reconciler stack is enabled."
  value       = var.enable_reconciler
}

output "cluster_name" {
  description = "Name of the GKE Standard cluster hosting ci-substrate and Agent Substrate."
  value       = var.enable_cluster ? var.name : null
}

output "cluster_dns_endpoint" {
  description = "IAM-authenticated GKE control-plane DNS endpoint (*.gke.goog)."
  value       = var.enable_cluster ? module.gke[0].cluster_dns_endpoint : null
}

output "cas_internal_ip" {
  description = "Internal LoadBalancer IP for cas inside the shared VPC."
  value       = var.enable_cluster ? try(kubernetes_service.cas_internal[0].status[0].load_balancer[0].ingress[0].ip, null) : null
}

output "reconciler_uris" {
  description = "Regional Cloud Run URIs for gh-reconciler."
  value       = var.enable_reconciler ? module.reconciler[0].reconciler-uris : {}
}

output "workqueue_bucket" {
  description = "GCS bucket backing the driftless workqueue."
  value       = var.enable_reconciler ? module.reconciler[0].bucket : null
}

output "cloudevent_broker_ingress" {
  description = "CloudEvents broker ingress service name."
  value       = var.enable_reconciler ? module.cloudevent_broker[0].ingress.name : null
}

output "cas_service_account" {
  description = "Workload Identity service account email used by cas."
  value       = local.cas_sa_email != "" ? local.cas_sa_email : null
}

output "reconciler_service_account" {
  description = "Service account email used by gh-reconciler."
  value       = var.enable_reconciler ? google_service_account.reconciler[0].email : null
}
