//! Antithesis-style `always` / `sometimes` property engine and deep
//! `git-server` invariant checker.

use crate::services::SimBackend;
use crate::workload::{GitClientModel, REPO_NAME};
use git_server::object::{parse_commit, parse_tree, ObjType, Oid};
use git_server::odb::{index_key, pack_key, Odb};
use git_server::storage::{MemStore, Store};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

/// A recorded property failure (an `always` invariant returned `false`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Violation {
    pub property: String,
    pub step: u64,
    pub detail: String,
}

/// Tracks `always` and `sometimes` assertion outcomes across a timeline or
/// merged across an entire multiverse exploration campaign.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PropertyLedger {
    /// `always` property name -> (passes, failures).
    pub always: BTreeMap<String, (u64, u64)>,
    /// `sometimes` property name -> hit count.
    pub sometimes: BTreeMap<String, u64>,
    /// Detailed violation records (capped to keep snapshots small).
    pub violations: Vec<Violation>,
}

impl PropertyLedger {
    pub fn always(&mut self, name: &str, ok: bool, step: u64, detail: impl FnOnce() -> String) {
        let entry = self.always.entry(name.to_string()).or_insert((0, 0));
        if ok {
            entry.0 += 1;
        } else {
            entry.1 += 1;
            if self.violations.len() < 16 {
                self.violations.push(Violation {
                    property: name.to_string(),
                    step,
                    detail: detail(),
                });
            }
        }
    }

    pub fn sometimes(&mut self, name: &str, cond: bool) {
        let entry = self.sometimes.entry(name.to_string()).or_insert(0);
        if cond {
            *entry += 1;
        }
    }

    pub fn merge_from(&mut self, other: &PropertyLedger) {
        for (k, (p, f)) in &other.always {
            let e = self.always.entry(k.clone()).or_insert((0, 0));
            e.0 += p;
            e.1 += f;
        }
        for (k, c) in &other.sometimes {
            *self.sometimes.entry(k.clone()).or_insert(0) += c;
        }
        for v in &other.violations {
            if self.violations.len() < 32 {
                self.violations.push(v.clone());
            }
        }
    }

    pub fn has_violations(&self) -> bool {
        !self.violations.is_empty()
    }
}

/// Poll an immediately-ready future (used with `MemStore` during invariant checks).
fn block_on_ready<F: Future>(fut: F) -> F::Output {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    let waker = unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) };
    let mut cx = Context::from_waker(&waker);
    let mut fut = Pin::from(Box::new(fut));
    match fut.as_mut().poll(&mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => panic!("MemStore future unexpectedly returned Pending"),
    }
}

fn filelog_key(repo: &str, id: &str) -> String {
    format!("{repo}/filelog/{id}")
}

/// Run all global `git-server` storage & graph invariants against the current
/// simulated R2 + Durable Object state.
pub fn check_global_invariants(
    backend: &SimBackend,
    client: &GitClientModel,
    step: u64,
    ledger: &mut PropertyLedger,
) {
    let Some(entry) = backend.durable.repos.get(REPO_NAME) else {
        return;
    };
    let state = &entry.state;

    // 1. No duplicate pack IDs in manifest.
    let mut seen_packs = BTreeSet::new();
    let mut dup_pack = None;
    for p in &state.packs {
        if !seen_packs.insert(p.id.as_str()) {
            dup_pack = Some(p.id.clone());
            break;
        }
    }
    ledger.always("no_duplicate_pack_ids", dup_pack.is_none(), step, || {
        format!("duplicate pack id in RepoState.packs: {dup_pack:?}")
    });

    // 2. No duplicate filelog segment IDs in manifest.
    let mut seen_fl = BTreeSet::new();
    let mut dup_fl = None;
    for f in &state.filelog {
        if !seen_fl.insert(f.as_str()) {
            dup_fl = Some(f.clone());
            break;
        }
    }
    ledger.always("no_duplicate_filelog_ids", dup_fl.is_none(), step, || {
        format!("duplicate filelog id in RepoState.filelog: {dup_fl:?}")
    });

    // 3. Every pack in manifest has both .pack and .idx present in R2.
    let mut missing_pack_key = None;
    for p in &state.packs {
        let pk = pack_key(REPO_NAME, &p.id);
        let ik = index_key(REPO_NAME, &p.id);
        if !backend.r2.objects.contains_key(&pk) {
            missing_pack_key = Some(pk);
            break;
        }
        if !backend.r2.objects.contains_key(&ik) {
            missing_pack_key = Some(ik);
            break;
        }
    }
    ledger.always(
        "pack_manifest_backed_by_r2",
        missing_pack_key.is_none(),
        step,
        || {
            format!(
                "active pack missing in R2: {missing_pack_key:?} (packs={:?}, retired={:?})",
                state.packs.iter().map(|p| &p.id).collect::<Vec<_>>(),
                state.retired
            )
        },
    );

    // 4. Every filelog segment in manifest exists in R2.
    let mut missing_fl_key = None;
    for f in &state.filelog {
        let fk = filelog_key(REPO_NAME, f);
        if !backend.r2.objects.contains_key(&fk) {
            missing_fl_key = Some(fk);
            break;
        }
    }
    ledger.always(
        "filelog_manifest_backed_by_r2",
        missing_fl_key.is_none(),
        step,
        || format!("active filelog segment missing in R2: {missing_fl_key:?}"),
    );

    // 5. No active pack is also listed in `retired` (would get deleted out from under readers!).
    let mut active_in_retired = None;
    for r in &state.retired {
        if seen_packs.contains(r.id.as_str()) || seen_fl.contains(r.id.as_str()) {
            active_in_retired = Some(r.id.clone());
            break;
        }
    }
    ledger.always(
        "active_pack_never_retired",
        active_in_retired.is_none(),
        step,
        || format!("active pack/filelog id also in retired list: {active_in_retired:?}"),
    );

    // 6. Every ref resolves to a complete, valid commit -> tree -> blob graph
    //    using git-server's own Odb over the current R2 snapshot.
    if missing_pack_key.is_none() && !state.refs.is_empty() {
        let mem = MemStore::default();
        for (k, v) in &backend.r2.objects {
            let _ = block_on_ready(mem.put(k, v.clone()));
        }
        let pack_ids: Vec<String> = state.packs.iter().map(|p| p.id.clone()).collect();
        git_server::odb::clear_index_cache_for_test();
        let odb = match block_on_ready(Odb::open(&mem, REPO_NAME, &pack_ids)) {
            Ok(o) => o,
            Err(e) => {
                ledger.always("refs_resolve_complete_graph", false, step, || {
                    format!("Odb::open failed: {e}")
                });
                return;
            }
        };

        let mut graph_err: Option<String> = None;
        'refs: for (refname, hex_oid) in &state.refs {
            let Some(oid) = Oid::from_hex(hex_oid) else {
                graph_err = Some(format!("ref {refname} has invalid hex oid {hex_oid}"));
                break 'refs;
            };
            // Walk commit and verify its tree + blobs match ground truth.
            let (commit_ty, commit_content) = match block_on_ready(odb.read(oid)) {
                Ok(Some(o)) => o,
                Ok(None) => {
                    graph_err = Some(format!(
                        "ref {refname} target commit {hex_oid} missing in Odb"
                    ));
                    break 'refs;
                }
                Err(e) => {
                    graph_err = Some(format!("ref {refname} commit {hex_oid} read error: {e}"));
                    break 'refs;
                }
            };
            if commit_ty != ObjType::Commit {
                graph_err = Some(format!(
                    "ref {refname} target {hex_oid} is {:?}, expected Commit",
                    commit_ty
                ));
                break 'refs;
            }
            if let Some((exp_ty, exp_data)) = client.known_objects.get(&oid) {
                if *exp_ty != commit_ty || *exp_data != *commit_content {
                    graph_err = Some(format!("commit {hex_oid} content mismatch vs oracle"));
                    break 'refs;
                }
            }
            let parsed = match parse_commit(&commit_content) {
                Ok(c) => c,
                Err(e) => {
                    graph_err = Some(format!("commit {hex_oid} parse error: {e}"));
                    break 'refs;
                }
            };
            let (_tree_ty, tree_content) = match block_on_ready(odb.read(parsed.tree)) {
                Ok(Some(o)) => o,
                Ok(None) => {
                    graph_err = Some(format!(
                        "tree {} for commit {hex_oid} missing in Odb",
                        parsed.tree.to_hex()
                    ));
                    break 'refs;
                }
                Err(e) => {
                    graph_err = Some(format!("tree read error for commit {hex_oid}: {e}"));
                    break 'refs;
                }
            };
            let entries = match parse_tree(&tree_content) {
                Ok(e) => e,
                Err(e) => {
                    graph_err = Some(format!("tree parse error for commit {hex_oid}: {e}"));
                    break 'refs;
                }
            };
            for te in entries {
                let (blob_ty, blob_content) = match block_on_ready(odb.read(te.oid)) {
                    Ok(Some(o)) => o,
                    Ok(None) => {
                        graph_err = Some(format!(
                            "blob {} ({}) for commit {hex_oid} missing in Odb",
                            te.oid.to_hex(),
                            te.name
                        ));
                        break 'refs;
                    }
                    Err(e) => {
                        graph_err = Some(format!("blob read error for {}: {e}", te.name));
                        break 'refs;
                    }
                };
                if let Some((exp_ty, exp_data)) = client.known_objects.get(&te.oid) {
                    if *exp_ty != blob_ty || *exp_data != *blob_content {
                        graph_err = Some(format!(
                            "blob {} ({}) content corrupted vs oracle",
                            te.oid.to_hex(),
                            te.name
                        ));
                        break 'refs;
                    }
                }
            }
        }

        ledger.always(
            "refs_resolve_complete_graph",
            graph_err.is_none(),
            step,
            || graph_err.unwrap_or_default(),
        );
    }

    // 7. Acknowledged-push durability: if a branch was acknowledged with a
    //    non-delete push and has no in-flight/ambiguous delete, the ref must
    //    still exist in RepoState.
    for (branch, model) in &client.branches {
        if client.maybe_deleted.contains(branch) {
            continue;
        }
        let present = state.refs.contains_key(branch);
        ledger.always("acked_branch_not_lost", present, step, || {
            format!(
                "acknowledged branch {branch} (tip {}) vanished from RepoState.refs",
                model.tip_oid
            )
        });
    }

    // 8. When any refs exist, HEAD must point to a ref that exists in state.refs
    //    (verifies HEAD fallback when the default branch is deleted).
    if !state.refs.is_empty() {
        let head_valid = state.refs.contains_key(&state.head);
        ledger.always("head_valid_when_refs_nonempty", head_valid, step, || {
            format!(
                "HEAD {:?} does not exist in non-empty refs {:?}",
                state.head,
                state.refs.keys().collect::<Vec<_>>()
            )
        });
    }
}
