//! Deterministic Git workload generator and client shadow model.
//!
//! Generates valid Git blobs, trees, commits, packfiles, `git-receive-pack`
//! pushes (disjoint branches, racing same-branch pushes, branch deletes),
//! protocol v2 `git-upload-pack` fetches, file/blame API reads, and bounded
//! maintenance repacks.

use crate::protocol::GuestOp;
use git_server::object::{encode_tree, hash_object, ObjType, Oid, TreeEntry};
use git_server::pack::write::{deflate, PackWriter};
use git_server::pktline::{delim_pkt, flush_pkt, parse_all, text_pkt, Pkt};
use omniscience::rng::DetRng;
use std::collections::BTreeMap;

pub const ZERO_OID: &str = "0000000000000000000000000000000000000000";
pub const REPO_NAME: &str = "demo";
pub const BRANCHES: &[&str] = &["refs/heads/main", "refs/heads/dev", "refs/heads/feat"];
pub const FILES: &[&str] = &[
    "README.md",
    "src.rs",
    "notes.txt",
    "dir/sub.rs",
    "docs/guide.md",
];

/// One ref update inside a [`OpMeta::MultiPush`].
#[derive(Debug, Clone)]
pub struct MultiRefUpdate {
    pub refname: String,
    pub old_oid: String,
    pub new_oid: String,
    pub files: BTreeMap<String, Vec<u8>>,
}

/// Metadata attached to a spawned operation so the property checker can verify
/// its outcome when it finishes.
#[derive(Debug, Clone)]
pub enum OpMeta {
    Push {
        refname: String,
        old_oid: String,
        new_oid: String,
        /// Ground-truth files at `new_oid`.
        files: BTreeMap<String, Vec<u8>>,
        /// Objects created for this push (for shadow oracle).
        objects: Vec<(Oid, ObjType, Vec<u8>)>,
        /// True if this push included a thin `REF_DELTA` referencing a prior pack's blob.
        used_thin_delta: bool,
        /// True if this push deleted a file from the tree.
        deleted_file: bool,
    },
    /// Multi-ref push updating 2 refs in a single `git-receive-pack` request.
    MultiPush {
        updates: Vec<MultiRefUpdate>,
        objects: Vec<(Oid, ObjType, Vec<u8>)>,
    },
    /// Intentionally malformed/corrupt push (truncated pack, bad checksum, or
    /// missing target OID) that the server MUST reject cleanly without panicking.
    BadPush {
        kind: &'static str,
    },
    DeleteRef {
        refname: String,
        old_oid: String,
    },
    Fetch {
        want_oid: String,
        has_have: bool,
        filtered: bool,
        shallow: bool,
    },
    BlobRead {
        refname: String,
        path: String,
    },
    BlameRead {
        refname: String,
        path: String,
    },
    TreeRead {
        refname: String,
        subdir: Option<String>,
    },
    Status,
    Repack {
        nonce: String,
    },
}

/// Client-side shadow knowledge of a branch tip (may lag behind the server when
/// concurrent Workers race, just like real Git clients!).
#[derive(Debug, Clone)]
pub struct BranchModel {
    pub tip_oid: String,
    pub prev_oid: Option<String>,
    pub files: BTreeMap<String, Vec<u8>>,
}

/// Record of a push whose `report-status` explicitly reported `ok <refname>`.
#[derive(Debug, Clone)]
pub struct AckedPush {
    pub step: u64,
    pub refname: String,
    pub old_oid: String,
    pub new_oid: String,
    pub files: BTreeMap<String, Vec<u8>>,
}

/// Deterministic shadow model of all Git objects and acknowledged client state.
#[derive(Debug, Clone, Default)]
pub struct GitClientModel {
    /// Latest acknowledged tip per branch (updated when a push receives `ok`).
    pub branches: BTreeMap<String, BranchModel>,
    /// Branches with a DeleteRef that was spawned (and might have committed in
    /// the DO even if the Worker crashed before replying). Cleared when a
    /// subsequent non-delete push to the branch is acknowledged.
    pub maybe_deleted: std::collections::BTreeSet<String>,
    /// Ground-truth content of every Git object ever constructed in this timeline.
    pub known_objects: BTreeMap<Oid, (ObjType, Vec<u8>)>,
    /// Ground-truth file contents per commit OID (for verifying blob/blame API reads).
    pub commit_files: BTreeMap<String, BTreeMap<String, Vec<u8>>>,
    /// History of all acknowledged pushes.
    pub acked_pushes: Vec<AckedPush>,
    /// Monotonic counter for unique commit messages / nonces.
    pub seq: u64,
}

impl GitClientModel {
    /// Generate the next deterministic [`GuestOp`] and its [`OpMeta`].
    pub fn next_op(&mut self, rng: &mut DetRng, now_ms: i64) -> (GuestOp, OpMeta) {
        self.seq += 1;
        let seq = self.seq;
        let nonce = format!("n{seq:06}");

        // If no branches exist yet, always start with a push to main.
        if self.branches.is_empty() {
            return self.make_push(rng, "refs/heads/main", now_ms, &nonce, false, false, false);
        }

        // Weighted mix of operations to maximize interesting interleavings:
        // 34% single-ref push (incl. thin REF_DELTA, file deletes, nested subdirs, stale CAS, force-push)
        // 10% multi-ref push (2 branches in one receive-pack, partial CAS races)
        // 20% maintenance repack (small budget so repacks & sweeps happen often)
        // 14% protocol v2 fetch (full, incremental `have`, shallow `deepen 1`, partial `filter blob:none`)
        // 12% API reads (file, blame, tree incl. subdirs)
        // 4%  branch delete (including occasional main delete to test HEAD fallback)
        // 4%  adversarial / malformed push (must be cleanly rejected!)
        // 2%  status
        let roll = rng.gen_range(100);
        if roll < 34 {
            let branch = BRANCHES[rng.gen_range(BRANCHES.len())];
            let force_stale = rng.chance(15, 100);
            let force_rewrite = rng.chance(15, 100);
            let try_thin = rng.chance(40, 100);
            self.make_push(
                rng,
                branch,
                now_ms,
                &nonce,
                force_stale,
                force_rewrite,
                try_thin,
            )
        } else if roll < 44 {
            self.make_multi_push(rng, now_ms, &nonce)
        } else if roll < 64 {
            let max_packs = 2 + rng.gen_range(3); // 2..=4
            let op = GuestOp::Repack {
                repo: REPO_NAME.to_string(),
                nonce: nonce.clone(),
                max_packs,
                max_bytes: 4 * 1024 * 1024,
                max_objects: 500,
                grace_ms: 5_000,
            };
            (op, OpMeta::Repack { nonce })
        } else if roll < 78 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = &keys[rng.gen_range(keys.len())];
            let bm = &self.branches[branch];
            let want_oid = bm.tip_oid.clone();
            let filtered = rng.chance(25, 100);
            let shallow = rng.chance(25, 100);
            let have_oid = if rng.chance(35, 100) {
                bm.prev_oid.clone()
            } else {
                None
            };
            let has_have = have_oid.is_some();
            let mut body = Vec::new();
            body.extend_from_slice(&text_pkt("command=fetch"));
            body.extend_from_slice(&text_pkt("agent=omniscience/0.1"));
            body.extend_from_slice(delim_pkt());
            if filtered {
                body.extend_from_slice(&text_pkt("filter blob:none"));
            }
            if shallow {
                body.extend_from_slice(&text_pkt("deepen 1"));
            }
            body.extend_from_slice(&text_pkt(&format!("want {want_oid}")));
            if let Some(h) = have_oid {
                body.extend_from_slice(&text_pkt(&format!("have {h}")));
            }
            body.extend_from_slice(&text_pkt("done"));
            body.extend_from_slice(flush_pkt());
            let op = GuestOp::Http {
                method: "POST".to_string(),
                path: format!("/{REPO_NAME}/git-upload-pack"),
                headers: vec![("git-protocol".to_string(), "version=2".to_string())],
                body,
                nonce,
            };
            (
                op,
                OpMeta::Fetch {
                    want_oid,
                    has_have,
                    filtered,
                    shallow,
                },
            )
        } else if roll < 90 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = keys[rng.gen_range(keys.len())].clone();
            let short_ref = branch.strip_prefix("refs/heads/").unwrap_or(&branch);
            let files: Vec<String> = self.branches[&branch].files.keys().cloned().collect();
            let path = if files.is_empty() {
                FILES[0].to_string()
            } else {
                files[rng.gen_range(files.len())].clone()
            };
            let api_roll = rng.gen_range(100);
            if api_roll < 42 {
                let op = GuestOp::Http {
                    method: "GET".to_string(),
                    path: format!("/api/{REPO_NAME}/file/{short_ref}/{path}"),
                    headers: vec![],
                    body: vec![],
                    nonce,
                };
                (
                    op,
                    OpMeta::BlobRead {
                        refname: branch,
                        path,
                    },
                )
            } else if api_roll < 78 {
                let op = GuestOp::Http {
                    method: "GET".to_string(),
                    path: format!("/api/{REPO_NAME}/blame/{short_ref}/{path}"),
                    headers: vec![],
                    body: vec![],
                    nonce,
                };
                (
                    op,
                    OpMeta::BlameRead {
                        refname: branch,
                        path,
                    },
                )
            } else {
                let subdir = if rng.chance(50, 100) {
                    Some(if rng.chance(50, 100) {
                        "dir".to_string()
                    } else {
                        "docs".to_string()
                    })
                } else {
                    None
                };
                let url = match &subdir {
                    Some(s) => format!("/api/{REPO_NAME}/tree/{short_ref}/{s}"),
                    None => format!("/api/{REPO_NAME}/tree/{short_ref}"),
                };
                let op = GuestOp::Http {
                    method: "GET".to_string(),
                    path: url,
                    headers: vec![],
                    body: vec![],
                    nonce,
                };
                (
                    op,
                    OpMeta::TreeRead {
                        refname: branch,
                        subdir,
                    },
                )
            }
        } else if roll < 94 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = keys[rng.gen_range(keys.len())].clone();
            let old_oid = self.branches[&branch].tip_oid.clone();
            let mut body = Vec::new();
            body.extend_from_slice(&text_pkt(&format!(
                "{old_oid} {ZERO_OID} {branch}\0report-status"
            )));
            body.extend_from_slice(flush_pkt());
            let op = GuestOp::Http {
                method: "POST".to_string(),
                path: format!("/{REPO_NAME}/git-receive-pack"),
                headers: vec![],
                body,
                nonce,
            };
            self.maybe_deleted.insert(branch.clone());
            (
                op,
                OpMeta::DeleteRef {
                    refname: branch,
                    old_oid,
                },
            )
        } else if roll < 98 {
            self.make_bad_push(rng, &nonce)
        } else {
            let op = GuestOp::Http {
                method: "GET".to_string(),
                path: format!("/api/{REPO_NAME}"),
                headers: vec![],
                body: vec![],
                nonce,
            };
            (op, OpMeta::Status)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn make_push(
        &mut self,
        rng: &mut DetRng,
        branch: &str,
        now_ms: i64,
        nonce: &str,
        force_stale: bool,
        force_rewrite: bool,
        try_thin: bool,
    ) -> (GuestOp, OpMeta) {
        let existing = self.branches.get(branch).cloned();
        let (old_oid, parent_oid, mut files) = match existing {
            Some(b) => {
                let old = if force_stale {
                    ZERO_OID.to_string()
                } else {
                    b.tip_oid.clone()
                };
                // Force-rewrite creates a commit with no parent (history rewrite).
                let parent = if force_rewrite { None } else { Some(b.tip_oid) };
                (old, parent, b.files)
            }
            None => (ZERO_OID.to_string(), None, BTreeMap::new()),
        };

        let mut objects: Vec<(Oid, ObjType, Vec<u8>)> = Vec::new();
        let mut thin_deltas: Vec<(Oid, Vec<u8>)> = Vec::new();

        let num_edits = 1 + rng.gen_range(2);
        for _ in 0..num_edits {
            let fname = FILES[rng.gen_range(FILES.len())].to_string();
            let line = format!("commit={} branch={} t={}\n", self.seq, branch, now_ms);
            let prev_opt = files.get(&fname).cloned();
            let content = match &prev_opt {
                Some(prev) if prev.len() < 512 && !force_rewrite => {
                    let mut next = prev.clone();
                    next.extend_from_slice(line.as_bytes());
                    next
                }
                _ => line.clone().into_bytes(),
            };
            // If we appended to a known base blob that's already on the server,
            // optionally emit it as a thin REF_DELTA!
            if try_thin {
                if let Some(prev) = &prev_opt {
                    let base_oid = hash_object(ObjType::Blob, prev);
                    if self.known_objects.contains_key(&base_oid) {
                        if content.starts_with(prev) && content.len() > prev.len() {
                            let delta = build_append_delta(prev.len(), &content[prev.len()..]);
                            thin_deltas.push((base_oid, delta));
                        } else if rng.chance(25, 100) {
                            // Valid Git thin pack: re-send existing blob as a copy REF_DELTA
                            // of its existing server-side copy (tests repack cycle handling!).
                            let delta = build_append_delta(prev.len(), &[]);
                            thin_deltas.push((base_oid, delta));
                        }
                    }
                }
            }
            files.insert(fname, content);
        }

        let mut deleted_file = false;
        if files.len() >= 2 && rng.chance(22, 100) {
            let keys: Vec<String> = files.keys().cloned().collect();
            let drop_path = &keys[rng.gen_range(keys.len())];
            files.remove(drop_path);
            deleted_file = true;
        }

        let mut full_objects_for_pack: Vec<(ObjType, Vec<u8>)> = Vec::new();
        let mut thin_blob_oids = std::collections::BTreeSet::new();
        for (base_oid, delta) in &thin_deltas {
            if let Some((_, base_bytes)) = self.known_objects.get(base_oid) {
                if let Ok(reconstructed) = git_server::pack::delta::apply_delta(base_bytes, delta) {
                    let oid = hash_object(ObjType::Blob, &reconstructed);
                    thin_blob_oids.insert(oid);
                    objects.push((oid, ObjType::Blob, reconstructed));
                }
            }
        }

        let mut blob_oids: BTreeMap<String, Oid> = BTreeMap::new();
        for (name, content) in &files {
            let oid = hash_object(ObjType::Blob, content);
            if !thin_blob_oids.contains(&oid) {
                if try_thin && self.known_objects.contains_key(&oid) && rng.chance(30, 100) {
                    let delta = build_append_delta(content.len(), &[]);
                    thin_deltas.push((oid, delta));
                    thin_blob_oids.insert(oid);
                } else {
                    objects.push((oid, ObjType::Blob, content.clone()));
                    full_objects_for_pack.push((ObjType::Blob, content.clone()));
                }
            }
            blob_oids.insert(name.clone(), oid);
        }
        let (tree_oid, tree_objs) = build_nested_trees(&blob_oids);
        for (toid, tbytes) in tree_objs {
            objects.push((toid, ObjType::Tree, tbytes.clone()));
            full_objects_for_pack.push((ObjType::Tree, tbytes));
        }

        let ts = (now_ms / 1000).max(1_700_000_000);
        let mut commit = format!("tree {}\n", tree_oid.to_hex());
        if let Some(p) = &parent_oid {
            commit.push_str(&format!("parent {p}\n"));
        }
        commit.push_str(&format!(
            "author Omni <omni@example.com> {ts} +0000\n\
             committer Omni <omni@example.com> {ts} +0000\n\n\
             change #{}\n",
            self.seq
        ));
        let commit_bytes = commit.into_bytes();
        let commit_oid = hash_object(ObjType::Commit, &commit_bytes);
        let new_oid = commit_oid.to_hex();
        objects.push((commit_oid, ObjType::Commit, commit_bytes.clone()));
        full_objects_for_pack.push((ObjType::Commit, commit_bytes));

        self.commit_files.insert(new_oid.clone(), files.clone());

        let used_thin_delta = !thin_deltas.is_empty();
        let total_entries = (full_objects_for_pack.len() + thin_deltas.len()) as u32;
        let mut pw = PackWriter::new(total_entries);
        for (ty, data) in &full_objects_for_pack {
            pw.add_full(*ty, data);
        }
        for (base_oid, delta) in &thin_deltas {
            let compressed = deflate(delta);
            pw.add_ref_delta_precompressed(*base_oid, delta.len() as u64, &compressed);
        }
        let (pack_bytes, _) = pw.finish();

        let mut body = Vec::new();
        body.extend_from_slice(&text_pkt(&format!(
            "{old_oid} {new_oid} {branch}\0report-status"
        )));
        body.extend_from_slice(flush_pkt());
        body.extend_from_slice(&pack_bytes);

        let op = GuestOp::Http {
            method: "POST".to_string(),
            path: format!("/{REPO_NAME}/git-receive-pack"),
            headers: vec![],
            body,
            nonce: nonce.to_string(),
        };
        let meta = OpMeta::Push {
            refname: branch.to_string(),
            old_oid,
            new_oid,
            files,
            objects,
            used_thin_delta,
            deleted_file,
        };
        (op, meta)
    }

    fn make_multi_push(&mut self, rng: &mut DetRng, now_ms: i64, nonce: &str) -> (GuestOp, OpMeta) {
        let i1 = rng.gen_range(BRANCHES.len());
        let i2 = (i1 + 1 + rng.gen_range(BRANCHES.len() - 1)) % BRANCHES.len();
        let targets = [BRANCHES[i1], BRANCHES[i2]];

        let mut all_objects: Vec<(Oid, ObjType, Vec<u8>)> = Vec::new();
        let mut updates = Vec::new();
        let mut cmd_lines = Vec::new();

        for (idx, &branch) in targets.iter().enumerate() {
            let existing = self.branches.get(branch).cloned();
            let (old_oid, parent_oid, mut files) = match existing {
                Some(b) => (b.tip_oid.clone(), Some(b.tip_oid), b.files),
                None => (ZERO_OID.to_string(), None, BTreeMap::new()),
            };
            let fname = FILES[rng.gen_range(FILES.len())].to_string();
            let line = format!(
                "multi={} idx={} branch={} t={}\n",
                self.seq, idx, branch, now_ms
            );
            let content = match files.get(&fname) {
                Some(prev) if prev.len() < 512 => {
                    let mut next = prev.clone();
                    next.extend_from_slice(line.as_bytes());
                    next
                }
                _ => line.into_bytes(),
            };
            files.insert(fname, content);

            let mut blob_oids: BTreeMap<String, Oid> = BTreeMap::new();
            for (name, content) in &files {
                let oid = hash_object(ObjType::Blob, content);
                all_objects.push((oid, ObjType::Blob, content.clone()));
                blob_oids.insert(name.clone(), oid);
            }
            let (tree_oid, tree_objs) = build_nested_trees(&blob_oids);
            for (toid, tbytes) in tree_objs {
                all_objects.push((toid, ObjType::Tree, tbytes));
            }

            let ts = (now_ms / 1000).max(1_700_000_000);
            let mut commit = format!("tree {}\n", tree_oid.to_hex());
            if let Some(p) = &parent_oid {
                commit.push_str(&format!("parent {p}\n"));
            }
            commit.push_str(&format!(
                "author Omni <omni@example.com> {ts} +0000\n\
                 committer Omni <omni@example.com> {ts} +0000\n\n\
                 multi-change #{}-{idx}\n",
                self.seq
            ));
            let commit_bytes = commit.into_bytes();
            let commit_oid = hash_object(ObjType::Commit, &commit_bytes);
            let new_oid = commit_oid.to_hex();
            all_objects.push((commit_oid, ObjType::Commit, commit_bytes));

            self.commit_files.insert(new_oid.clone(), files.clone());

            if idx == 0 {
                cmd_lines.push(format!("{old_oid} {new_oid} {branch}\0report-status"));
            } else {
                cmd_lines.push(format!("{old_oid} {new_oid} {branch}"));
            }
            updates.push(MultiRefUpdate {
                refname: branch.to_string(),
                old_oid,
                new_oid,
                files,
            });
        }

        let mut pw = PackWriter::new(all_objects.len() as u32);
        for (_, ty, data) in &all_objects {
            pw.add_full(*ty, data);
        }
        let (pack_bytes, _) = pw.finish();

        let mut body = Vec::new();
        for line in cmd_lines {
            body.extend_from_slice(&text_pkt(&line));
        }
        body.extend_from_slice(flush_pkt());
        body.extend_from_slice(&pack_bytes);

        let op = GuestOp::Http {
            method: "POST".to_string(),
            path: format!("/{REPO_NAME}/git-receive-pack"),
            headers: vec![],
            body,
            nonce: nonce.to_string(),
        };
        let meta = OpMeta::MultiPush {
            updates,
            objects: all_objects,
        };
        (op, meta)
    }

    fn make_bad_push(&mut self, rng: &mut DetRng, nonce: &str) -> (GuestOp, OpMeta) {
        let branch = "refs/heads/main";
        let old_oid = self
            .branches
            .get(branch)
            .map(|b| b.tip_oid.clone())
            .unwrap_or_else(|| ZERO_OID.to_string());

        let kind_roll = rng.gen_range(3);
        let (kind, body) = match kind_roll {
            0 => {
                // Truncated packfile: valid ref command + truncated pack bytes.
                let blob = format!("bad-trunc-{}\n", self.seq).into_bytes();
                let blob_oid = hash_object(ObjType::Blob, &blob);
                let mut blob_oids = BTreeMap::new();
                blob_oids.insert("README.md".to_string(), blob_oid);
                let (tree_oid, tree_objs) = build_nested_trees(&blob_oids);
                let commit_bytes = format!(
                    "tree {}\nauthor Bad <b@x> 1700000000 +0000\ncommitter Bad <b@x> 1700000000 +0000\n\nbad\n",
                    tree_oid.to_hex()
                )
                .into_bytes();
                let commit_oid = hash_object(ObjType::Commit, &commit_bytes);
                let mut pw = PackWriter::new((2 + tree_objs.len()) as u32);
                pw.add_full(ObjType::Blob, &blob);
                for (_, tb) in &tree_objs {
                    pw.add_full(ObjType::Tree, tb);
                }
                pw.add_full(ObjType::Commit, &commit_bytes);
                let (mut pack_bytes, _) = pw.finish();
                let cut = pack_bytes.len().saturating_sub(10);
                pack_bytes.truncate(cut);

                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    commit_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("truncated_pack", body)
            }
            1 => {
                // Corrupt pack SHA-1 trailer.
                let blob = format!("bad-sha-{}\n", self.seq).into_bytes();
                let blob_oid = hash_object(ObjType::Blob, &blob);
                let mut blob_oids = BTreeMap::new();
                blob_oids.insert("README.md".to_string(), blob_oid);
                let (tree_oid, tree_objs) = build_nested_trees(&blob_oids);
                let commit_bytes = format!(
                    "tree {}\nauthor Bad <b@x> 1700000000 +0000\ncommitter Bad <b@x> 1700000000 +0000\n\nbad\n",
                    tree_oid.to_hex()
                )
                .into_bytes();
                let commit_oid = hash_object(ObjType::Commit, &commit_bytes);
                let mut pw = PackWriter::new((2 + tree_objs.len()) as u32);
                pw.add_full(ObjType::Blob, &blob);
                for (_, tb) in &tree_objs {
                    pw.add_full(ObjType::Tree, tb);
                }
                pw.add_full(ObjType::Commit, &commit_bytes);
                let (mut pack_bytes, _) = pw.finish();
                if let Some(last) = pack_bytes.last_mut() {
                    *last ^= 0xff;
                }

                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    commit_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("corrupt_checksum", body)
            }
            _ => {
                // Ref pointing to a non-existent commit OID with a valid empty pack.
                let ghost_oid =
                    hash_object(ObjType::Commit, format!("ghost-{}", self.seq).as_bytes());
                let pw = PackWriter::new(0);
                let (pack_bytes, _) = pw.finish();
                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    ghost_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("missing_target_oid", body)
            }
        };

        let op = GuestOp::Http {
            method: "POST".to_string(),
            path: format!("/{REPO_NAME}/git-receive-pack"),
            headers: vec![],
            body,
            nonce: nonce.to_string(),
        };
        (op, OpMeta::BadPush { kind })
    }

    /// Record the outcome of a completed push/delete operation into the shadow model.
    pub fn observe_push_response(
        &mut self,
        step: u64,
        meta: &OpMeta,
        status: u16,
        body: &[u8],
    ) -> PushStatus {
        if status != 200 {
            return PushStatus::HttpError(status);
        }
        let pkts = match parse_all(body) {
            Ok(p) => p,
            Err(_) => return PushStatus::MalformedReport,
        };
        let mut unpack_ok = false;
        let mut ok_refs = std::collections::BTreeSet::new();
        let mut ng_refs: Vec<String> = Vec::new();

        for pkt in pkts {
            if let Pkt::Data(bytes) = pkt {
                let line = String::from_utf8_lossy(&bytes);
                let line = line.trim_end_matches('\n');
                if line == "unpack ok" {
                    unpack_ok = true;
                } else if let Some(rest) = line.strip_prefix("ok ") {
                    ok_refs.insert(rest.to_string());
                } else if let Some(rest) = line.strip_prefix("ng ") {
                    ng_refs.push(rest.to_string());
                }
            }
        }

        if !unpack_ok {
            return PushStatus::UnpackFailed;
        }
        if ok_refs.is_empty() && ng_refs.is_empty() {
            return PushStatus::MalformedReport;
        }
        if ok_refs.is_empty() {
            return PushStatus::Rejected(ng_refs.join("; "));
        }

        match meta {
            OpMeta::Push {
                refname,
                old_oid,
                new_oid,
                files,
                objects,
                ..
            } => {
                for (oid, ty, data) in objects {
                    self.known_objects.insert(*oid, (*ty, data.clone()));
                }
                self.commit_files.insert(new_oid.clone(), files.clone());
                self.maybe_deleted.remove(refname);
                self.branches.insert(
                    refname.clone(),
                    BranchModel {
                        tip_oid: new_oid.clone(),
                        prev_oid: (old_oid != ZERO_OID).then(|| old_oid.clone()),
                        files: files.clone(),
                    },
                );
                self.acked_pushes.push(AckedPush {
                    step,
                    refname: refname.clone(),
                    old_oid: old_oid.clone(),
                    new_oid: new_oid.clone(),
                    files: files.clone(),
                });
                PushStatus::Accepted
            }
            OpMeta::MultiPush { updates, objects } => {
                for (oid, ty, data) in objects {
                    self.known_objects.insert(*oid, (*ty, data.clone()));
                }
                for u in updates {
                    if ok_refs.contains(&u.refname) {
                        self.commit_files.insert(u.new_oid.clone(), u.files.clone());
                        self.maybe_deleted.remove(&u.refname);
                        self.branches.insert(
                            u.refname.clone(),
                            BranchModel {
                                tip_oid: u.new_oid.clone(),
                                prev_oid: (u.old_oid != ZERO_OID).then(|| u.old_oid.clone()),
                                files: u.files.clone(),
                            },
                        );
                        self.acked_pushes.push(AckedPush {
                            step,
                            refname: u.refname.clone(),
                            old_oid: u.old_oid.clone(),
                            new_oid: u.new_oid.clone(),
                            files: u.files.clone(),
                        });
                    }
                }
                if !ng_refs.is_empty() {
                    PushStatus::PartialAccept
                } else {
                    PushStatus::Accepted
                }
            }
            OpMeta::DeleteRef { refname, .. } => {
                self.branches.remove(refname);
                PushStatus::Accepted
            }
            _ => PushStatus::Accepted,
        }
    }
}

/// Recursively build Git tree objects from a flat map of `path -> blob Oid`
/// (supporting nested directories like `dir/sub.rs` and `docs/guide.md`).
/// Returns `(root_tree_oid, all_tree_objects)`.
fn build_nested_trees(blob_oids: &BTreeMap<String, Oid>) -> (Oid, Vec<(Oid, Vec<u8>)>) {
    let mut direct_blobs: Vec<TreeEntry> = Vec::new();
    let mut subdirs: BTreeMap<String, BTreeMap<String, Oid>> = BTreeMap::new();

    for (path, &oid) in blob_oids {
        if let Some((dir, rest)) = path.split_once('/') {
            subdirs
                .entry(dir.to_string())
                .or_default()
                .insert(rest.to_string(), oid);
        } else {
            direct_blobs.push(TreeEntry {
                mode: "100644".into(),
                name: path.clone(),
                oid,
            });
        }
    }

    let mut all_trees: Vec<(Oid, Vec<u8>)> = Vec::new();
    let mut entries = direct_blobs;
    for (dir_name, sub_blobs) in subdirs {
        let (sub_oid, mut sub_trees) = build_nested_trees(&sub_blobs);
        all_trees.append(&mut sub_trees);
        entries.push(TreeEntry {
            mode: "40000".into(),
            name: dir_name,
            oid: sub_oid,
        });
    }

    // Git canonical tree sort order: directories sort as if suffixed with '/'.
    entries.sort_by(|a, b| {
        let ka = if a.is_tree() {
            format!("{}/", a.name)
        } else {
            a.name.clone()
        };
        let kb = if b.is_tree() {
            format!("{}/", b.name)
        } else {
            b.name.clone()
        };
        ka.cmp(&kb)
    });

    let tree_bytes = encode_tree(&entries);
    let tree_oid = hash_object(ObjType::Tree, &tree_bytes);
    all_trees.push((tree_oid, tree_bytes));
    (tree_oid, all_trees)
}

/// Build a valid Git delta stream that copies `base_len` bytes from offset 0
/// of the base object and appends `suffix` as literal insert instructions.
fn build_append_delta(base_len: usize, suffix: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_delta_varint(base_len, &mut out);
    encode_delta_varint(base_len + suffix.len(), &mut out);

    // Copy base_len bytes from offset 0.
    if base_len > 0 {
        let mut cmd: u8 = 0x80;
        let mut size_bytes = Vec::new();
        let sz = base_len;
        if (sz & 0xff) != 0 {
            cmd |= 0x10;
            size_bytes.push((sz & 0xff) as u8);
        }
        if ((sz >> 8) & 0xff) != 0 {
            cmd |= 0x20;
            size_bytes.push(((sz >> 8) & 0xff) as u8);
        }
        if ((sz >> 16) & 0xff) != 0 {
            cmd |= 0x40;
            size_bytes.push(((sz >> 16) & 0xff) as u8);
        }
        out.push(cmd);
        out.extend_from_slice(&size_bytes);
    }

    // Insert suffix in chunks of at most 127 bytes.
    for chunk in suffix.chunks(127) {
        out.push(chunk.len() as u8);
        out.extend_from_slice(chunk);
    }
    out
}

fn encode_delta_varint(mut n: usize, out: &mut Vec<u8>) {
    loop {
        let mut b = (n & 0x7f) as u8;
        n >>= 7;
        if n != 0 {
            b |= 0x80;
        }
        out.push(b);
        if n == 0 {
            break;
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PushStatus {
    Accepted,
    PartialAccept,
    Rejected(String),
    UnpackFailed,
    HttpError(u16),
    MalformedReport,
}
