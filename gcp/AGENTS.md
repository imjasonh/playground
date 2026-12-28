# Agent guide: GCP and Cloud Run deploys

`deploy-gcp.yml` plans Terraform changes on pull requests and applies them from `main`. An app opts in by placing `gcp-deploy.json` at its root (for example, `cloudrun-sqlite/`).

## App stack contract

- Put the OpenTofu/Terraform module in `<app>/terraform/` with a GCS backend, a `project_id` variable, and an `https://` `url` output.
- Match the app directory name and the Terraform `name`.
- `deploy-gcp.yml` installs Go only when the app has a `go.mod`, so Terraform-only stacks (such as `wehadababyitsaboy/`) work without Go.
- A push to `main` touching any path in the manifest's `watch` list runs `tofu apply`. A PR touching a watched path runs `tofu plan` as the plan service account and comments the plan.

## Shared GitHub Workload Identity (`gcp/terraform`)

GitHub identity lives in one stack, `gcp/terraform`, for the whole project. Individual apps must not create their own Workload Identity pool or GitHub deploy account.

- `gcp/terraform` creates the Workload Identity pool, one deploy service account, and one plan service account.
- The pool trusts `.github/workflows/deploy-gcp.yml` on `main` for apply and on pull requests for plan when the job selects the GitHub `gcp` environment.
- State bucket prefixes: `github` for `gcp/terraform` and `<app-dir>` for each app stack.
- Required GitHub `gcp` environment variables from `gcp/terraform` outputs: `GCP_PROJECT_ID`, `GCP_WORKLOAD_IDENTITY_PROVIDER`, `GCP_DEPLOY_SERVICE_ACCOUNT`, `GCP_PLAN_WORKLOAD_IDENTITY_PROVIDER`, `GCP_PLAN_SERVICE_ACCOUNT`, and `GCP_TF_STATE_BUCKET`.

## Service account and IAM boundaries

- **Plan account:** can push images built during `tofu plan` and read billing account costs, but cannot apply changes or read replica objects.
- **Deploy account:** can manage Compute Engine VMs and networks, create Secret Manager secrets and set reader bindings (for `stream-boids`), and create billing budgets (for `wehadababyitsaboy` `$1` monthly budget). Neither account holds a role that reads secret values.
- **Runtime service accounts:** apps do not create runtime service accounts. Add the account to `app_service_accounts` in `gcp/terraform`, apply `gcp/terraform`, and look it up in the app module with a `google_service_account` data source.
- **Role grants:** the deploy account can act only as accounts in `app_service_accounts` and can grant or revoke only roles listed in `app_project_roles`. It cannot create service accounts, modify IAM on a service account, or change custom roles. Add new project roles to `app_project_roles` and re-apply `gcp/terraform`.
- **Chrome Web Store OIDC:** `gcp/terraform` also provisions a separate Workload Identity provider and zero-project-role service account for `chrome-extension.yml`. See [`gcp/README.md`](README.md) and [`chrome-extension/README.md`](../chrome-extension/README.md#authentication).
