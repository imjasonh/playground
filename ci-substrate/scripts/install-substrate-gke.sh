#!/usr/bin/env bash
# Idempotently installs Agent Substrate (agent-substrate/substrate) and
# ci-substrate's Substrate actor resources (WorkerPools, AccessPolicy,
# CSIDriverConfig, StorageClass, and ActorTemplates including ci-bazel-driver)
# into a GKE Standard cluster provisioned by ci-substrate/terraform/gke.tf.
#
# Required env:
#   PROJECT_ID        GCP project ID
#   REGION            GKE cluster region
#   CLUSTER_NAME      GKE cluster name
#   SUBSTRATE_VERSION Agent Substrate release tag (e.g. v1.0.1)
#   RUNNER_IMAGE      Resolved Artifact Registry image ref for cmd/runner
# Optional env:
#   TENANT            Tenant/atespace name (default: tenant-a)
set -euo pipefail

: "${PROJECT_ID:?PROJECT_ID is required}"
: "${REGION:?REGION is required}"
: "${CLUSTER_NAME:?CLUSTER_NAME is required}"
: "${SUBSTRATE_VERSION:?SUBSTRATE_VERSION is required}"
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

echo "==> Applying Substrate WorkerPools and CSI StorageClass"
kubectl apply -f "${ROOT}/deploy/substrate/workerpool.yaml"
kubectl apply -f - <<EOF
apiVersion: ate.dev/v1
kind: CSIDriverConfig
metadata:
  name: casfs.ci-substrate.imjasonh.com
spec:
  endpoint: casfs-csi.ci-substrate.svc.cluster.local:9095
---
apiVersion: storage.k8s.io/v1
kind: StorageClass
metadata:
  name: casfs-${TENANT}
provisioner: casfs.ci-substrate.imjasonh.com
parameters:
  instance: ${TENANT}
  atespace: ${TENANT}
EOF

echo "==> Configuring atespace ${TENANT}, access policy, and ActorTemplates"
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

echo "==> Agent Substrate ${SUBSTRATE_VERSION} installed and configured for ${TENANT}"
