# In-cluster ci-substrate control plane (cas, cascache, casfs-csi, pool) and
# Agent Substrate bootstrap installed into the GKE Standard cluster.

locals {
  cas_webhook_url = (
    local.enabled && local.cas_sa_email != "" ?
    module.cas_publishes_events[var.regions[0]].uri : ""
  )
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

# Generated tenant token shared between cas (Kubernetes Secret) and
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

# Namespace labeled for Agent Substrate API access (ate.dev/api-access=true).
resource "kubernetes_namespace" "ci_substrate" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name = "ci-substrate"
    labels = {
      "ate.dev/api-access"        = "true"
      "app.kubernetes.io/part-of" = var.name
    }
  }

  depends_on = [module.gke]
}

resource "kubernetes_service_account" "cas" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cas"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    annotations = local.cas_sa_email != "" ? {
      "iam.gke.io/gcp-service-account" = local.cas_sa_email
    } : {}
  }
}

resource "kubernetes_secret" "tenants" {
  count = local.cluster_enabled && var.cas_token_secret == "" ? 1 : 0

  metadata {
    name      = "tenants"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  data = {
    TENANTS = jsonencode({
      (random_password.cas_tenant_token[0].result) = [var.cas_instance]
    })
  }
}

# cas StatefulSet: REAPI CAS/AC/Execution/BES + /graphs DAG engine + CloudEvents.
resource "kubernetes_stateful_set" "cas" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cas"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    labels    = { app = "cas" }
  }

  spec {
    service_name = "cas"
    replicas     = 1

    selector {
      match_labels = { app = "cas" }
    }

    template {
      metadata {
        labels = { app = "cas" }
      }

      spec {
        service_account_name = kubernetes_service_account.cas[0].metadata[0].name

        toleration {
          key      = "ci-substrate.imjasonh.com/always-on"
          operator = "Exists"
          effect   = "NoSchedule"
        }

        affinity {
          node_affinity {
            preferred_during_scheduling_ignored_during_execution {
              weight = 100
              preference {
                match_expressions {
                  key      = "ci-substrate.imjasonh.com/always-on"
                  operator = "In"
                  values   = ["true"]
                }
              }
            }
          }
        }

        security_context {
          fs_group = 65532
        }

        container {
          name  = "cas"
          image = ko_build.cas[0].image_ref

          port {
            name           = "grpc"
            container_port = 8980
          }
          port {
            name           = "http"
            container_port = 8080
          }

          env {
            name  = "ADDR"
            value = ":8980"
          }
          env {
            name  = "HTTP_ADDR"
            value = ":8080"
          }
          env {
            name  = "LEASE_DURATION"
            value = "10s"
          }
          env {
            name  = "STORE_DIR"
            value = "/data"
          }
          env {
            name  = "CAS_MAX_BYTES"
            value = "16106127360"
          }
          env {
            name  = "MAX_CAS_BLOB_SIZE_BYTES"
            value = "1073741824"
          }
          env {
            name  = "ACTOR_JWT_ISSUER"
            value = "https://idp.ate-system.svc"
          }
          env {
            name  = "ACTOR_JWT_AUDIENCE"
            value = "cas.ci-substrate.svc.cluster.local"
          }
          env {
            name = "TENANTS"
            value_from {
              secret_key_ref {
                name = "tenants"
                key  = "TENANTS"
              }
            }
          }

          dynamic "env" {
            for_each = local.cas_webhook_url != "" ? [1] : []
            content {
              name  = "BES_WEBHOOK_URL"
              value = local.cas_webhook_url
            }
          }
          dynamic "env" {
            for_each = local.cas_webhook_url != "" ? [1] : []
            content {
              name  = "BES_WEBHOOK_AUTH"
              value = "gcp"
            }
          }
          dynamic "env" {
            for_each = local.cas_webhook_url != "" ? [1] : []
            content {
              name  = "BES_WEBHOOK_AUDIENCE"
              value = local.cas_webhook_url
            }
          }

          security_context {
            run_as_non_root            = true
            run_as_user                = 65532
            allow_privilege_escalation = false
            read_only_root_filesystem  = true
            capabilities {
              drop = ["ALL"]
            }
            seccomp_profile {
              type = "RuntimeDefault"
            }
          }

          resources {
            requests = {
              cpu    = "250m"
              memory = "512Mi"
            }
            limits = {
              memory = "2Gi"
            }
          }

          volume_mount {
            name       = "data"
            mount_path = "/data"
          }
        }
      }
    }

    volume_claim_template {
      metadata {
        name = "data"
      }
      spec {
        access_modes = ["ReadWriteOnce"]
        resources {
          requests = {
            storage = "50Gi"
          }
        }
      }
    }
  }

  depends_on = [kubernetes_secret.tenants]
}

# ClusterIP Service for in-cluster runners, cascache, and Substrate egress.
resource "kubernetes_service" "cas" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cas"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  spec {
    selector = { app = "cas" }
    port {
      name        = "grpc"
      port        = 8980
      target_port = 8980
    }
    port {
      name        = "http"
      port        = 8080
      target_port = 8080
    }
  }
}

# Internal LoadBalancer Service so Cloud Run gh-reconciler reaches cas over
# Direct VPC egress without exposing cas to the public internet.
resource "kubernetes_service" "cas_internal" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cas-internal"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    annotations = {
      "networking.gke.io/load-balancer-type" = "Internal"
    }
  }

  spec {
    type     = "LoadBalancer"
    selector = { app = "cas" }
    port {
      name        = "http"
      port        = 8080
      target_port = 8080
    }
    port {
      name        = "grpc"
      port        = 8980
      target_port = 8980
    }
  }
}

# Node-local verified CAS cache DaemonSet.
resource "kubernetes_daemon_set" "cascache" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cascache"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    labels    = { app = "cascache" }
  }

  spec {
    selector {
      match_labels = { app = "cascache" }
    }

    template {
      metadata {
        labels = { app = "cascache" }
      }

      spec {
        toleration {
          key      = "ci-substrate.imjasonh.com/always-on"
          operator = "Exists"
          effect   = "NoSchedule"
        }

        container {
          name  = "cascache"
          image = ko_build.cascache[0].image_ref

          port {
            name           = "grpc"
            container_port = 8980
          }
          port {
            name           = "metrics"
            container_port = 9090
          }

          env {
            name  = "ADDR"
            value = ":8980"
          }
          env {
            name  = "METRICS_ADDR"
            value = ":9090"
          }
          env {
            name  = "ORIGIN_ADDR"
            value = "cas.ci-substrate.svc.cluster.local:8980"
          }
          env {
            name  = "CACHE_DIR"
            value = "/cache"
          }
          env {
            name  = "CACHE_MAX_BYTES"
            value = "10737418240"
          }

          security_context {
            run_as_non_root            = true
            run_as_user                = 65532
            allow_privilege_escalation = false
            read_only_root_filesystem  = true
            capabilities {
              drop = ["ALL"]
            }
          }

          volume_mount {
            name       = "cache"
            mount_path = "/cache"
          }
        }

        volume {
          name = "cache"
          empty_dir {}
        }
      }
    }
  }
}

resource "kubernetes_service" "cascache" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "cascache"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  spec {
    selector                = { app = "cascache" }
    internal_traffic_policy = "Local"
    port {
      name        = "grpc"
      port        = 8980
      target_port = 8980
    }
  }
}

# casfs-csi DaemonSet + controller Service for Agent Substrate actor input mounts.
resource "kubernetes_service_account" "casfs_csi" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "casfs-csi"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }
}

resource "kubernetes_daemon_set" "casfs_csi" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "casfs-csi"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    labels    = { app = "casfs-csi" }
  }

  spec {
    selector {
      match_labels = { app = "casfs-csi" }
    }

    template {
      metadata {
        labels = { app = "casfs-csi" }
      }

      spec {
        service_account_name = kubernetes_service_account.casfs_csi[0].metadata[0].name

        toleration {
          key      = "ci-substrate.imjasonh.com/always-on"
          operator = "Exists"
          effect   = "NoSchedule"
        }

        container {
          name  = "casfs-csi"
          image = ko_build.casfs_csi[0].image_ref

          port {
            name           = "controller"
            container_port = 9095
          }

          env {
            name  = "CACHE_ADDR"
            value = "cascache.ci-substrate.svc.cluster.local:8980"
          }
          env {
            name  = "CONTROLLER_ADDR"
            value = ":9095"
          }
          env {
            name  = "SOCKET_PATH"
            value = "/var/lib/kubelet/plugins/casfs.ci-substrate.imjasonh.com/csi.sock"
          }
          env {
            name = "TENANTS"
            value_from {
              secret_key_ref {
                name = "tenants"
                key  = "TENANTS"
              }
            }
          }

          security_context {
            privileged = true
          }

          volume_mount {
            name       = "plugin-dir"
            mount_path = "/var/lib/kubelet/plugins/casfs.ci-substrate.imjasonh.com"
          }
          volume_mount {
            name              = "ate-dir"
            mount_path        = "/var/lib/ate"
            mount_propagation = "Bidirectional"
          }
        }

        volume {
          name = "plugin-dir"
          host_path {
            path = "/var/lib/kubelet/plugins/casfs.ci-substrate.imjasonh.com"
            type = "DirectoryOrCreate"
          }
        }
        volume {
          name = "ate-dir"
          host_path {
            path = "/var/lib/ate"
            type = "DirectoryOrCreate"
          }
        }
      }
    }
  }

  depends_on = [kubernetes_secret.tenants]
}

resource "kubernetes_service" "casfs_csi" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "casfs-csi"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  spec {
    selector = { app = "casfs-csi" }
    port {
      name        = "controller"
      port        = 9095
      target_port = 9095
    }
  }
}

# Tenant actor pool autoscaler (sizes Substrate actors + burst WorkerPool).
resource "kubernetes_service_account" "pool" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "ci-substrate-pool-${var.cas_instance}"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }
}

resource "kubernetes_role" "pool" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "ci-substrate-pool"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  rule {
    api_groups     = ["ate.dev"]
    resources      = ["workerpools/scale"]
    resource_names = ["ci-runner"]
    verbs          = ["get", "patch"]
  }
}

resource "kubernetes_role_binding" "pool" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "ci-substrate-pool-${var.cas_instance}"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  role_ref {
    api_group = "rbac.authorization.k8s.io"
    kind      = "Role"
    name      = kubernetes_role.pool[0].metadata[0].name
  }

  subject {
    kind      = "ServiceAccount"
    name      = kubernetes_service_account.pool[0].metadata[0].name
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }
}

resource "kubernetes_config_map" "pool_egress" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "ci-substrate-pool-${var.cas_instance}"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
  }

  data = {
    "egress-policy.yaml"       = file("${path.module}/../deploy/substrate/egress-cas.yaml")
    "egress-bazel-driver.yaml" = file("${path.module}/../deploy/substrate/egress-bazel-driver.yaml")
  }
}

resource "kubernetes_deployment" "pool" {
  count = local.cluster_enabled ? 1 : 0

  metadata {
    name      = "ci-substrate-pool-${var.cas_instance}"
    namespace = kubernetes_namespace.ci_substrate[0].metadata[0].name
    labels    = { app = "ci-substrate-pool" }
  }

  spec {
    replicas = 1

    selector {
      match_labels = {
        app    = "ci-substrate-pool"
        tenant = var.cas_instance
      }
    }

    template {
      metadata {
        labels = {
          app    = "ci-substrate-pool"
          tenant = var.cas_instance
        }
      }

      spec {
        service_account_name = kubernetes_service_account.pool[0].metadata[0].name

        toleration {
          key      = "ci-substrate.imjasonh.com/always-on"
          operator = "Exists"
          effect   = "NoSchedule"
        }

        container {
          name  = "pool"
          image = ko_build.pool[0].image_ref

          env {
            name  = "CAS_ADDR"
            value = "cas.ci-substrate.svc.cluster.local:8980"
          }
          env {
            name  = "INSTANCE"
            value = var.cas_instance
          }
          env {
            name  = "ATESPACE"
            value = var.cas_instance
          }
          env {
            name  = "TEMPLATE"
            value = "ci-runner"
          }
          env {
            name  = "ENV_TEMPLATE"
            value = "ci-runner-env"
          }
          env {
            name  = "WORKER_POOL"
            value = "ci-substrate/ci-runner"
          }
          env {
            name  = "EGRESS_POLICY_FILE"
            value = "/etc/pool/egress-policy.yaml"
          }
          env {
            name  = "WARM"
            value = "1"
          }
          env {
            name  = "MAX"
            value = "4"
          }

          volume_mount {
            name       = "egress"
            mount_path = "/etc/pool"
            read_only  = true
          }
        }

        volume {
          name = "egress"
          config_map {
            name = kubernetes_config_map.pool_egress[0].metadata[0].name
          }
        }
      }
    }
  }
}

# Install Agent Substrate (ate-system, WorkerPools, AccessPolicy, CSIDriverConfig,
# StorageClass, and ActorTemplates including ci-bazel-driver) into GKE.
resource "terraform_data" "install_agent_substrate" {
  count = local.cluster_enabled && var.install_agent_substrate ? 1 : 0

  triggers_replace = [
    var.substrate_version,
    ko_build.runner[0].image_ref,
    filesha256("${path.module}/../scripts/install-substrate-gke.sh"),
    filesha256("${path.module}/../deploy/substrate/workerpool.yaml"),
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
      RUNNER_IMAGE      = ko_build.runner[0].image_ref
      TENANT            = var.cas_instance
    }
  }

  depends_on = [
    module.gke,
    kubernetes_namespace.ci_substrate,
    kubernetes_stateful_set.cas,
    kubernetes_daemon_set.cascache,
    kubernetes_daemon_set.casfs_csi,
  ]
}
