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
      version = ">= 8.7.0, < 9.0.0"
    }
    google-beta = {
      source  = "hashicorp/google-beta"
      version = ">= 8.7.0, < 9.0.0"
    }
    ko = {
      source  = "ko-build/ko"
      version = ">= 0.0.21"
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

provider "ko" {
  repo = var.ko_repo != "" ? var.ko_repo : "${var.regions[0]}-docker.pkg.dev/${var.project_id}/${var.name}"
}
