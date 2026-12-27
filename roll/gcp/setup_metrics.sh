#!/usr/bin/env bash
set -euo pipefail

# Setup script for Antigravity custom Cloud Monitoring metrics & IAM check.
# Usage:
#   ./gcp/setup_metrics.sh <GCP_PROJECT_ID>

PROJECT_ID="${1:-${GOOGLE_CLOUD_PROJECT:-}}"
if [[ -z "${PROJECT_ID}" ]]; then
  echo "Usage: $0 <GCP_PROJECT_ID>" >&2
  echo "Or set GOOGLE_CLOUD_PROJECT in your environment." >&2
  exit 1
fi

echo "==> Checking gcloud and Application Default Credentials..."
command -v gcloud >/dev/null 2>&1 || { echo "Error: gcloud CLI not found." >&2; exit 1; }
command -v curl >/dev/null 2>&1 || { echo "Error: curl not found." >&2; exit 1; }

ACCESS_TOKEN="$(gcloud auth application-default print-access-token)"
if [[ -z "${ACCESS_TOKEN}" ]]; then
  echo "Error: Could not obtain ADC access token. Run:" >&2
  echo "  gcloud auth application-default login" >&2
  exit 1
fi

API_BASE="https://monitoring.googleapis.com/v3/projects/${PROJECT_ID}"

create_descriptor() {
  local name="$1"
  local payload="$2"
  echo "==> Creating/verifying metric descriptor: ${name}"
  local http_code
  http_code="$(curl -sS -o /tmp/agy_metric_resp.json -w "%{http_code}" \
    -X POST \
    -H "Authorization: Bearer ${ACCESS_TOKEN}" \
    -H "Content-Type: application/json" \
    -H "x-goog-user-project: ${PROJECT_ID}" \
    "${API_BASE}/metricDescriptors" \
    -d "${payload}")"

  if [[ "${http_code}" == "200" ]]; then
    echo "    OK (created)"
  elif [[ "${http_code}" == "409" ]]; then
    echo "    OK (already exists)"
  else
    echo "    ERROR (HTTP ${http_code}):" >&2
    cat /tmp/agy_metric_resp.json >&2
    echo "" >&2
    rm -f /tmp/agy_metric_resp.json
    exit 1
  fi
  rm -f /tmp/agy_metric_resp.json
}

create_descriptor "custom.googleapis.com/antigravity/remaining_ratio" '{
  "type": "custom.googleapis.com/antigravity/remaining_ratio",
  "displayName": "Antigravity Quota Remaining Ratio",
  "description": "Remaining quota ratio (0.0 to 1.0) reported by agy usage --json.",
  "metricKind": "GAUGE",
  "valueType": "DOUBLE",
  "unit": "1",
  "labels": [
    {
      "key": "model_group",
      "valueType": "STRING",
      "description": "Model family group (e.g., gemini, claude_gpt)."
    },
    {
      "key": "window",
      "valueType": "STRING",
      "description": "Quota window (e.g., 5h, weekly)."
    }
  ]
}'

create_descriptor "custom.googleapis.com/antigravity/reset_events" '{
  "type": "custom.googleapis.com/antigravity/reset_events",
  "displayName": "Antigravity Quota Reset Events",
  "description": "Cumulative count of edge-triggered quota reset events.",
  "metricKind": "CUMULATIVE",
  "valueType": "INT64",
  "unit": "1",
  "labels": [
    {
      "key": "model_group",
      "valueType": "STRING",
      "description": "Model family group (e.g., gemini, claude_gpt)."
    },
    {
      "key": "window",
      "valueType": "STRING",
      "description": "Quota window (e.g., 5h, weekly)."
    },
    {
      "key": "kind",
      "valueType": "STRING",
      "description": "Transition kind: exhausted_to_available or early_reset."
    }
  ]
}'

echo "==> Verifying roles/monitoring.metricWriter (or equivalent write permission)..."
TEST_PERM="$(curl -sS -o /tmp/agy_iam_resp.json -w "%{http_code}" \
  -X POST \
  -H "Authorization: Bearer ${ACCESS_TOKEN}" \
  -H "Content-Type: application/json" \
  "https://cloudresourcemanager.googleapis.com/v1/projects/${PROJECT_ID}:testIamPermissions" \
  -d '{"permissions":["monitoring.timeSeries.create","monitoring.metricDescriptors.create"]}')"

if [[ "${TEST_PERM}" == "200" ]]; then
  echo "    Granted permissions response:"
  cat /tmp/agy_iam_resp.json
  echo ""
else
  echo "    Note: testIamPermissions returned HTTP ${TEST_PERM}. Ensure your account/principal has roles/monitoring.metricWriter." >&2
  cat /tmp/agy_iam_resp.json >&2 || true
  echo "" >&2
fi
rm -f /tmp/agy_iam_resp.json

echo "==> Optional: import the dashboard with:"
echo "    gcloud monitoring dashboards create --project=\"${PROJECT_ID}\" --config-from-file=gcp/dashboard.json"
echo "==> Done."
