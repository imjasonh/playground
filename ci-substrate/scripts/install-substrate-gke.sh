#!/usr/bin/env bash
# Idempotently installs ci-substrate's in-cluster control plane (cas, cascache,
# casfs-csi, pool) and Agent Substrate (agent-substrate/substrate, WorkerPools,
# AccessPolicy, CSIDriverConfig, StorageClass, and ActorTemplates including
# ci-bazel-driver) into a GKE Standard cluster provisioned by
# ci-substrate/terraform/gke.tf.
#
# Required env:
#   PROJECT_ID        GCP project ID
#   REGION            GKE cluster region
#   CLUSTER_NAME      GKE cluster name
#   SUBSTRATE_VERSION Agent Substrate release tag (e.g. v1.0.1)
#   CAS_IMAGE         Resolved Artifact Registry image ref for cmd/cas
#   CASCACHE_IMAGE    Resolved Artifact Registry image ref for cmd/cascache
#   CASFS_CSI_IMAGE   Resolved Artifact Registry image ref for cmd/casfs-csi
#   POOL_IMAGE        Resolved Artifact Registry image ref for cmd/pool
#   RUNNER_IMAGE      Resolved Artifact Registry image ref for cmd/runner
# Optional env:
#   CAS_SA_EMAIL      GKE Workload Identity Google Service Account for cas
#   CAS_INTERNAL_IP   Static internal IP for cas-internal LoadBalancer Service
#   CAS_WEBHOOK_URL   CloudEvents broker ingress URL for BES_WEBHOOK_URL
#   CAS_TENANT_TOKEN  Tenant token to seed in the ci-substrate/tenants Secret
#   TENANT            Tenant/atespace name (default: tenant-a)
set -euo pipefail

: "${PROJECT_ID:?PROJECT_ID is required}"
: "${REGION:?REGION is required}"
: "${CLUSTER_NAME:?CLUSTER_NAME is required}"
: "${SUBSTRATE_VERSION:?SUBSTRATE_VERSION is required}"
: "${CAS_IMAGE:?CAS_IMAGE is required}"
: "${CASCACHE_IMAGE:?CASCACHE_IMAGE is required}"
: "${CASFS_CSI_IMAGE:?CASFS_CSI_IMAGE is required}"
: "${POOL_IMAGE:?POOL_IMAGE is required}"
: "${RUNNER_IMAGE:?RUNNER_IMAGE is required}"

TENANT="${TENANT:-tenant-a}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORKDIR="$(mktemp -d)"
trap 'rm -rf "${WORKDIR}"' EXIT

ALWAYS_ON="ci-substrate.imjasonh.com/always-on"
SUBSTRATE_NAMESPACES=(ate-system otel-system podcertificate-controller-system)

echo "==> Fetching GKE credentials for ${CLUSTER_NAME} (${REGION}, ${PROJECT_ID})"
export KUBECONFIG="${WORKDIR}/kubeconfig"
gcloud container clusters get-credentials "${CLUSTER_NAME}" \
  --region "${REGION}" \
  --project "${PROJECT_ID}" \
  --dns-endpoint

echo "==> Cloning agent-substrate/substrate ${SUBSTRATE_VERSION}"
SUBSTRATE_SRC="${WORKDIR}/substrate"
git clone -q --depth 1 --branch "${SUBSTRATE_VERSION}" \
  https://github.com/agent-substrate/substrate "${SUBSTRATE_SRC}"

mkdir -p "${WORKDIR}/bin"
(cd "${SUBSTRATE_SRC}" && GOBIN="${WORKDIR}/bin" go install ./cmd/kubectl-ate)
export PATH="${WORKDIR}/bin:${PATH}"

echo "==> Installing Agent Substrate ${SUBSTRATE_VERSION} into ate-system"
if ! kubectl -n ate-system get deployment ate-api-server >/dev/null 2>&1; then
  (
    cd "${SUBSTRATE_SRC}"
    KUBECONFIG="${KUBECONFIG}" go run ./cmd/ate-setup deploy ate-system \
      --credential-provider='{"name":"k8s.io"}' \
      --ingress-allowed-spiffe-ids=spiffe://cluster.local/ns/ate-system/sa/atenet-client \
      --image-repo ghcr.io/agent-substrate/substrate \
      --image-tag "${SUBSTRATE_VERSION}" \
      --sandbox-classes=gvisor \
      --rollout-timeout=10m
  )
fi

echo "==> Pinning Substrate control plane to always-on node pool and enabling ExternalVolumes"
pin_always_on() {
  python3 -c '
import json, sys
key = sys.argv[1]
obj = json.load(sys.stdin)
spec = obj["spec"]["template"]["spec"]
tolerations = spec.setdefault("tolerations", [])
if not any(t.get("key") == key for t in tolerations):
    tolerations.append({"key": key, "operator": "Exists", "effect": "NoSchedule"})
if obj["kind"] != "DaemonSet":
    spec.setdefault("nodeSelector", {})[key] = "true"
if obj["metadata"].get("name") == "ate-api-server":
    for c in spec.get("containers", []):
        args = c.get("args", [])
        if not any("ExternalVolumes" in a for a in args):
            args.append("--preview=ExternalVolumes")
            c["args"] = args
obj.pop("status", None)
for field in ("resourceVersion", "uid", "creationTimestamp", "generation", "managedFields"):
    obj["metadata"].pop(field, None)
print(json.dumps(obj))
' "${ALWAYS_ON}"
}

for ns in "${SUBSTRATE_NAMESPACES[@]}"; do
  if ! kubectl get namespace "${ns}" >/dev/null 2>&1; then
    continue
  fi
  for workload in deployment statefulset daemonset; do
    for name in $(kubectl -n "${ns}" get "${workload}" -o name 2>/dev/null); do
      kubectl -n "${ns}" get "${name}" -o json | pin_always_on | kubectl replace -f - >/dev/null
    done
  done
done

for ns in "${SUBSTRATE_NAMESPACES[@]}"; do
  if ! kubectl get namespace "${ns}" >/dev/null 2>&1; then
    continue
  fi
  for workload in deployment statefulset daemonset; do
    for name in $(kubectl -n "${ns}" get "${workload}" -o name 2>/dev/null); do
      kubectl -n "${ns}" rollout status "${name}" --timeout=300s
    done
  done
done

echo "==> Deploying ci-substrate control plane (cas, cascache, casfs-csi, pool)"
kubectl apply -f "${ROOT}/deploy/00-namespace-and-config.yaml"

if [[ -n "${CAS_TENANT_TOKEN:-}" ]]; then
  kubectl -n ci-substrate create secret generic tenants \
    --from-literal="TENANTS={\"${CAS_TENANT_TOKEN}\":[\"${TENANT}\"]}" \
    --dry-run=client -o yaml | kubectl apply -f -
fi

kubectl -n ci-substrate apply -f - <<EOF
apiVersion: v1
kind: ServiceAccount
metadata:
  name: cas
  namespace: ci-substrate
  annotations:
    iam.gke.io/gcp-service-account: "${CAS_SA_EMAIL:-}"
EOF

sed "s|ko://github.com/imjasonh/playground/ci-substrate/cmd/cas.*|${CAS_IMAGE}|g" \
  "${ROOT}/deploy/10-cas.yaml" | kubectl apply -f -
kubectl -n ci-substrate patch statefulset cas --type=strategic -p '{"spec":{"template":{"spec":{"serviceAccountName":"cas"}}}}'
kubectl -n ci-substrate set env statefulset/cas \
  ACTOR_JWT_ISSUER=https://idp.ate-system.svc \
  ACTOR_JWT_AUDIENCE=cas.ci-substrate.svc.cluster.local \
  ${CAS_WEBHOOK_URL:+BES_WEBHOOK_URL="${CAS_WEBHOOK_URL}" BES_WEBHOOK_AUTH=gcp BES_WEBHOOK_AUDIENCE="${CAS_WEBHOOK_URL}"}

if [[ -n "${CAS_INTERNAL_IP:-}" ]]; then
  kubectl -n ci-substrate apply -f - <<EOF
apiVersion: v1
kind: Service
metadata:
  name: cas-internal
  namespace: ci-substrate
  annotations:
    networking.gke.io/load-balancer-type: "Internal"
spec:
  type: LoadBalancer
  loadBalancerIP: "${CAS_INTERNAL_IP}"
  selector:
    app: cas
  ports:
    - {name: http, port: 8080, targetPort: 8080}
    - {name: grpc, port: 8980, targetPort: 8980}
EOF
fi

sed "s|ko://github.com/imjasonh/playground/ci-substrate/cmd/cascache.*|${CASCACHE_IMAGE}|g" \
  "${ROOT}/deploy/20-cascache.yaml" | kubectl apply -f -

sed "s|ko://github.com/imjasonh/playground/ci-substrate/cmd/casfs-csi.*|${CASFS_CSI_IMAGE}|g" \
  "${ROOT}/deploy/substrate/casfs-csi.yaml" | kubectl apply -f -

kubectl -n ci-substrate rollout status statefulset/cas --timeout=300s
kubectl -n ci-substrate rollout status daemonset/cascache --timeout=300s
kubectl -n ci-substrate rollout status daemonset/casfs-csi --timeout=300s

echo "==> Applying Substrate WorkerPools, atespace ${TENANT}, AccessPolicy, and ActorTemplates"
kubectl apply -f "${ROOT}/deploy/substrate/workerpool.yaml"
kubectl ate create atespace "${TENANT}" 2>/dev/null || true

cat >"${WORKDIR}/access-policy.yaml" <<EOF
bindings:
- role: viewer
  members:
  - user:system:serviceaccount:ci-substrate:casfs-csi
- role: editor
  members:
  - user:system:serviceaccount:ci-substrate:ci-substrate-pool-${TENANT}
EOF
kubectl ate create access-policy -a "${TENANT}" -f "${WORKDIR}/access-policy.yaml" 2>/dev/null ||
  kubectl ate update access-policy -a "${TENANT}" -f "${WORKDIR}/access-policy.yaml"

render_template() {
  local src="$1" dst="$2"
  sed "s|ko://github.com/imjasonh/playground/ci-substrate/cmd/runner.*|${RUNNER_IMAGE}|g" "${src}" >"${dst}"
}

render_template "${ROOT}/deploy/substrate/runner-template.yaml" "${WORKDIR}/runner-template.yaml"
render_template "${ROOT}/deploy/substrate/runner-env-template.yaml" "${WORKDIR}/runner-env-template.yaml"
render_template "${ROOT}/deploy/substrate/bazel-driver-template.yaml" "${WORKDIR}/bazel-driver-template.yaml"

kubectl ate --preview create actor-template -f "${WORKDIR}/runner-template.yaml" 2>/dev/null || true
kubectl ate create actor-template -f "${WORKDIR}/runner-env-template.yaml" 2>/dev/null || true
kubectl ate create actor-template -f "${WORKDIR}/bazel-driver-template.yaml" 2>/dev/null || true

kubectl -n ci-substrate create configmap "ci-substrate-pool-${TENANT}" \
  --from-file=egress-policy.yaml="${ROOT}/deploy/substrate/egress-cas.yaml" \
  --from-file=egress-bazel-driver.yaml="${ROOT}/deploy/substrate/egress-bazel-driver.yaml" \
  --dry-run=client -o yaml | kubectl apply -f -

sed "s|ko://github.com/imjasonh/playground/ci-substrate/cmd/pool.*|${POOL_IMAGE}|g" \
  "${ROOT}/deploy/substrate/pool.yaml" | kubectl apply -f -
kubectl -n ci-substrate rollout status "deployment/ci-substrate-pool-${TENANT}" --timeout=300s

echo "==> ci-substrate control plane and Agent Substrate ${SUBSTRATE_VERSION} ready for ${TENANT}"
