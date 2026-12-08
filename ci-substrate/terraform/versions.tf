terraform {
  required_version = ">= 1.6.0"

  # Share remote state in the project's Terraform state bucket:
  #   tofu init -backend-config="bucket=BUCKET"
  backend "gcs" {
    prefix = "ci-substrate"
  }

  required_providers {
    google = {
      source  = "hashicorp/google"
      version = ">= 6.0.0, < 8.0.0"
    }
    google-beta = {
      source  = "hashicorp/google-beta"
      version = ">= 6.0.0, < 8.0.0"
    }
    ko = {
      source  = "ko-build/ko"
      version = ">= 0.0.12"
    }
    kubernetes = {
      source  = "hashicorp/kubernetes"
      version = ">= 2.30.0, < 3.0.0"
    }
    random = {
      source  = "hashicorp/random"
      version = ">= 3.6.0, < 4.0.0"
    }
  }
}

provider "google" {
  project = var.project_id
  region  = var.regions[0]
}

provider "google-beta" {
  project = var.project_id
  region  = var.regions[0]
}

data "google_client_config" "default" {}

provider "ko" {
  repo = var.ko_repo != "" ? var.ko_repo : "${var.regions[0]}-docker.pkg.dev/${var.project_id}/${var.name}"
}

provider "kubernetes" {
  host                   = var.enable_cluster ? "https://${coalesce(module.gke[0].cluster_dns_endpoint, module.gke[0].cluster_endpoint)}" : "https://127.0.0.1"
  token                  = data.google_client_config.default.access_token
  cluster_ca_certificate = var.enable_cluster && module.gke[0].cluster_dns_endpoint == null ? base64decode(module.gke[0].cluster_ca_certificate) : null
}
