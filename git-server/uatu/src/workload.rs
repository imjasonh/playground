//! Deterministic Git workload generator and client shadow model.
//!
//! Generates valid Git blobs, trees, commits, packfiles, `git-receive-pack`
//! pushes (disjoint branches, racing same-branch pushes, branch deletes),
//! protocol v2 `git-upload-pack` fetches, file/blame API reads, and bounded
//! maintenance repacks.

use crate::protocol::GuestOp;
use flate2::write::GzEncoder;
use flate2::Compression;
use git_server::object::{encode_tree, hash_object, ObjType, Oid, TreeEntry};
use git_server::pack::delta::encode_entry_header;
use git_server::pack::write::{deflate, PackWriter};
use git_server::pack::TYPE_OFS_DELTA;
use git_server::pktline::{delim_pkt, flush_pkt, parse_all, text_pkt, Pkt};
use sha1::{Digest, Sha1};
use std::collections::BTreeMap;
use std::io::Write;
use uatu::choices::Choices;

pub const ZERO_OID: &str = "0000000000000000000000000000000000000000";
pub const REPO_NAME: &str = "demo";
pub const BRANCHES: &[&str] = &["refs/heads/main", "refs/heads/dev", "refs/heads/feat"];
pub const TAGS: &[&str] = &["refs/tags/v1", "refs/tags/v2"];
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
        /// True if this push included an `OFS_DELTA` entry.
        used_ofs_delta: bool,
        /// True if this push deleted a file from the tree.
        deleted_file: bool,
        /// True if the request body was gzip-compressed.
        used_gzip: bool,
    },
    /// Multi-ref push updating 2 refs in a single `git-receive-pack` request.
    MultiPush {
        updates: Vec<MultiRefUpdate>,
        objects: Vec<(Oid, ObjType, Vec<u8>)>,
    },
    /// Annotated tag push (`refs/tags/*` pointing at an `ObjType::Tag` object).
    TagPush {
        refname: String,
        tag_oid: String,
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
        have_oid: Option<String>,
        filter_spec: Option<&'static str>,
        shallow: bool,
        used_gzip: bool,
    },
    InfoRefs {
        service: &'static str,
    },
    LsRefs {
        /// [`GitClientModel::ref_updates`] when the request was sent.
        ref_updates: u64,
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
    RefsApi,
    HttpRepack,
    ErrorProbe {
        kind: &'static str,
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
    /// Latest acknowledged annotated tag OIDs (`refs/tags/* -> tag_oid`).
    pub tags: BTreeMap<String, String>,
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
    /// Every commit this client sent in a push, acknowledged or not, by OID.
    pub sent_commits: BTreeMap<String, SentCommit>,
    /// Every object this client sent in a push, acknowledged or not. A push
    /// whose reply was lost may still have landed, so the server can hold
    /// any of these.
    pub sent_objects: BTreeMap<Oid, (ObjType, Vec<u8>)>,
    /// Set when a push came back "fetch first". The next operation is an
    /// ls-refs, the fetch `git push` asks for before a retry.
    pub needs_fetch: bool,
    /// Set when faults stop. Until a push is accepted, every operation is a
    /// plain push, the way a user retries `git push` until it lands.
    pub retry_push: bool,
    /// How many times an acknowledged push or a fetch changed `branches`.
    pub ref_updates: u64,
}

/// A commit this client sent, with what it needs to build on it.
#[derive(Debug, Clone)]
pub struct SentCommit {
    pub files: BTreeMap<String, Vec<u8>>,
    pub objects: Vec<(Oid, ObjType, Vec<u8>)>,
}

impl GitClientModel {
    /// Generate the next deterministic [`GuestOp`] and its [`OpMeta`].
    pub fn next_op(&mut self, choices: &mut Choices, now_ms: i64) -> (GuestOp, OpMeta) {
        self.seq += 1;
        let seq = self.seq;
        let nonce = format!("n{seq:06}");

        if std::mem::take(&mut self.needs_fetch) {
            return self.make_ls_refs(choices, nonce);
        }
        if self.retry_push {
            let branch = BRANCHES[choices.gen_range(BRANCHES.len())];
            return self.make_push(choices, branch, now_ms, &nonce, false, false, false, false);
        }
        // If no branches exist yet, always start with a push to main.
        if self.branches.is_empty() {
            return self.make_push(
                choices,
                "refs/heads/main",
                now_ms,
                &nonce,
                false,
                false,
                false,
                false,
            );
        }

        // Weighted mix of operations to maximize interesting interleavings and
        // cover all git-server HTTP routes, pack encodings, and protocol v2 paths:
        // 30% single-ref push (thin REF_DELTA, OFS_DELTA, gzip, file deletes, nested subdirs, stale CAS, force-push)
        //  8% multi-ref push (2 branches in one receive-pack, partial CAS races)
        //  4% annotated tag push (`refs/tags/*` with ObjType::Tag)
        // 16% maintenance repack (14% GuestOp::Repack + 2% POST /api/<repo>/repack)
        // 14% protocol v2 fetch (full, incremental `have` + `thin-pack`, shallow `deepen 1`, `blob:none`/`blob:limit`/`tree:depth`, gzip)
        //  4% protocol discovery (`info/refs` upload/receive-pack, `command=ls-refs` with peel/symrefs)
        // 12% API reads (file, blame, tree incl. subdirs & tag peeling, `/api/<repo>/refs`, `/api/<repo>`)
        //  4% branch delete (including occasional main delete to test HEAD fallback)
        //  4% adversarial / malformed push (must be cleanly rejected!)
        //  4% HTTP / protocol error probes (404, 405, invalid repo, bad service, invalid filter)
        let roll = choices.gen_range(100);
        if roll < 30 {
            let branch = BRANCHES[choices.gen_range(BRANCHES.len())];
            let force_stale = choices.chance(15, 100);
            let force_rewrite = choices.chance(15, 100);
            let try_ofs = choices.chance(25, 100);
            let try_thin = !try_ofs && choices.chance(40, 100);
            self.make_push(
                choices,
                branch,
                now_ms,
                &nonce,
                force_stale,
                force_rewrite,
                try_thin,
                try_ofs,
            )
        } else if roll < 38 {
            self.make_multi_push(choices, now_ms, &nonce)
        } else if roll < 42 {
            self.make_tag_push(choices, now_ms, &nonce)
        } else if roll < 56 {
            let max_packs = 2 + choices.gen_range(3); // 2..=4
            let op = GuestOp::Repack {
                repo: REPO_NAME.to_string(),
                nonce: nonce.clone(),
                max_packs,
                max_bytes: 4 * 1024 * 1024,
                max_objects: 500,
                grace_ms: 5_000,
            };
            (op, OpMeta::Repack { nonce })
        } else if roll < 58 {
            let op = GuestOp::Http {
                method: "POST".to_string(),
                path: format!("/api/{REPO_NAME}/repack"),
                headers: vec![("cf-ray".to_string(), format!("omni-{nonce}"))],
                body: vec![],
                nonce,
            };
            (op, OpMeta::HttpRepack)
        } else if roll < 72 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = &keys[choices.gen_range(keys.len())];
            let bm = &self.branches[branch];
            let want_oid = bm.tip_oid.clone();
            let filter_spec: Option<&'static str> = match choices.gen_range(12) {
                0 => Some("blob:none"),
                1 => Some("blob:limit=128"),
                2 => Some("blob:limit=1k"),
                3 => Some("tree:0"),
                4 => Some("tree:1"),
                _ => None,
            };
            let shallow = choices.chance(22, 100);
            let have_oid = if choices.chance(35, 100) {
                bm.prev_oid.clone()
            } else {
                None
            };
            let mut body = Vec::new();
            body.extend_from_slice(&text_pkt("command=fetch"));
            body.extend_from_slice(&text_pkt("agent=uatu/0.1"));
            body.extend_from_slice(delim_pkt());
            if have_oid.is_some() && choices.chance(60, 100) {
                body.extend_from_slice(&text_pkt("thin-pack"));
            }
            if let Some(spec) = filter_spec {
                body.extend_from_slice(&text_pkt(&format!("filter {spec}")));
            }
            if shallow {
                body.extend_from_slice(&text_pkt("deepen 1"));
            }
            body.extend_from_slice(&text_pkt(&format!("want {want_oid}")));
            if let Some(h) = &have_oid {
                body.extend_from_slice(&text_pkt(&format!("have {h}")));
            }
            body.extend_from_slice(&text_pkt("done"));
            body.extend_from_slice(flush_pkt());

            let used_gzip = choices.chance(25, 100);
            let mut headers = vec![
                ("git-protocol".to_string(), "version=2".to_string()),
                ("cf-ray".to_string(), format!("omni-{nonce}")),
            ];
            let body = if used_gzip {
                headers.push(("content-encoding".to_string(), "gzip".to_string()));
                gzip_bytes(&body)
            } else {
                body
            };

            let op = GuestOp::Http {
                method: "POST".to_string(),
                path: format!("/{REPO_NAME}/git-upload-pack"),
                headers,
                body,
                nonce,
            };
            (
                op,
                OpMeta::Fetch {
                    want_oid,
                    have_oid,
                    filter_spec,
                    shallow,
                    used_gzip,
                },
            )
        } else if roll < 76 {
            match choices.gen_range(3) {
                0 => {
                    let op = GuestOp::Http {
                        method: "GET".to_string(),
                        path: format!("/{REPO_NAME}/info/refs?service=git-upload-pack"),
                        headers: vec![("git-protocol".to_string(), "version=2".to_string())],
                        body: vec![],
                        nonce,
                    };
                    (
                        op,
                        OpMeta::InfoRefs {
                            service: "git-upload-pack",
                        },
                    )
                }
                1 => {
                    let op = GuestOp::Http {
                        method: "GET".to_string(),
                        path: format!("/{REPO_NAME}/info/refs?service=git-receive-pack"),
                        headers: vec![],
                        body: vec![],
                        nonce,
                    };
                    (
                        op,
                        OpMeta::InfoRefs {
                            service: "git-receive-pack",
                        },
                    )
                }
                _ => self.make_ls_refs(choices, nonce),
            }
        } else if roll < 88 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = keys[choices.gen_range(keys.len())].clone();
            let short_ref = if !self.tags.is_empty() && choices.chance(20, 100) {
                let tag_keys: Vec<String> = self.tags.keys().cloned().collect();
                let t = &tag_keys[choices.gen_range(tag_keys.len())];
                t.strip_prefix("refs/tags/").unwrap_or(t).to_string()
            } else {
                branch
                    .strip_prefix("refs/heads/")
                    .unwrap_or(&branch)
                    .to_string()
            };
            let files: Vec<String> = self.branches[&branch].files.keys().cloned().collect();
            let path = if files.is_empty() {
                FILES[0].to_string()
            } else {
                files[choices.gen_range(files.len())].clone()
            };
            let api_roll = choices.gen_range(100);
            if api_roll < 34 {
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
                        refname: short_ref,
                        path,
                    },
                )
            } else if api_roll < 64 {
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
                        refname: short_ref,
                        path,
                    },
                )
            } else if api_roll < 82 {
                let subdir = if choices.chance(50, 100) {
                    Some(if choices.chance(50, 100) {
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
                        refname: short_ref,
                        subdir,
                    },
                )
            } else if api_roll < 92 {
                let op = GuestOp::Http {
                    method: "GET".to_string(),
                    path: format!("/api/{REPO_NAME}/refs"),
                    headers: vec![],
                    body: vec![],
                    nonce,
                };
                (op, OpMeta::RefsApi)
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
        } else if roll < 92 {
            let keys: Vec<String> = self.branches.keys().cloned().collect();
            let branch = keys[choices.gen_range(keys.len())].clone();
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
        } else if roll < 96 {
            self.make_bad_push(choices, &nonce)
        } else {
            self.make_error_probe(choices, &nonce)
        }
    }

    fn make_ls_refs(&self, choices: &mut Choices, nonce: String) -> (GuestOp, OpMeta) {
        let mut body = Vec::new();
        body.extend_from_slice(&text_pkt("command=ls-refs"));
        body.extend_from_slice(delim_pkt());
        body.extend_from_slice(&text_pkt("peel"));
        body.extend_from_slice(&text_pkt("symrefs"));
        body.extend_from_slice(&text_pkt("unborn"));
        if choices.chance(40, 100) {
            body.extend_from_slice(&text_pkt("ref-prefix refs/"));
        }
        body.extend_from_slice(flush_pkt());
        let op = GuestOp::Http {
            method: "POST".to_string(),
            path: format!("/{REPO_NAME}/git-upload-pack"),
            headers: vec![("git-protocol".to_string(), "version=2".to_string())],
            body,
            nonce,
        };
        let ref_updates = self.ref_updates;
        (op, OpMeta::LsRefs { ref_updates })
    }

    #[allow(clippy::too_many_arguments)]
    fn make_push(
        &mut self,
        choices: &mut Choices,
        branch: &str,
        now_ms: i64,
        nonce: &str,
        force_stale: bool,
        force_rewrite: bool,
        try_thin: bool,
        try_ofs: bool,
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

        let num_edits = 1 + choices.gen_range(2);
        for _ in 0..num_edits {
            let fname = FILES[choices.gen_range(FILES.len())].to_string();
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
                        } else if choices.chance(25, 100) {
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
        if files.len() >= 2 && choices.chance(22, 100) {
            let keys: Vec<String> = files.keys().cloned().collect();
            let drop_path = &keys[choices.gen_range(keys.len())];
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
                if try_thin && self.known_objects.contains_key(&oid) && choices.chance(30, 100) {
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
            // Occasionally create a 2-parent merge commit referencing another
            // existing branch's tip.
            if choices.chance(15, 100) {
                let other_tips: Vec<&String> = self
                    .branches
                    .iter()
                    .filter(|(b, bm)| b.as_str() != branch && bm.tip_oid != *p)
                    .map(|(_, bm)| &bm.tip_oid)
                    .collect();
                if !other_tips.is_empty() {
                    let p2 = other_tips[choices.gen_range(other_tips.len())];
                    commit.push_str(&format!("parent {p2}\n"));
                }
            }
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
        let mut used_ofs_delta = false;
        let pack_bytes = if try_ofs
            && !used_thin_delta
            && full_objects_for_pack
                .first()
                .is_some_and(|(ty, b)| *ty == ObjType::Blob && b.len() >= 8)
        {
            used_ofs_delta = true;
            let (_, target_blob) = full_objects_for_pack.remove(0);
            let split = target_blob.len() / 2;
            let base_blob = target_blob[..split].to_vec();
            let delta = build_append_delta(base_blob.len(), &target_blob[split..]);
            build_ofs_delta_pack(ObjType::Blob, &base_blob, &delta, &full_objects_for_pack)
        } else {
            let total_entries = (full_objects_for_pack.len() + thin_deltas.len()) as u32;
            let mut pw = PackWriter::new(total_entries);
            for (ty, data) in &full_objects_for_pack {
                pw.add_full(*ty, data);
            }
            for (base_oid, delta) in &thin_deltas {
                let compressed = deflate(delta);
                pw.add_ref_delta_precompressed(*base_oid, delta.len() as u64, &compressed);
            }
            pw.finish().0
        };

        let mut body = Vec::new();
        body.extend_from_slice(&text_pkt(&format!(
            "{old_oid} {new_oid} {branch}\0report-status"
        )));
        body.extend_from_slice(flush_pkt());
        body.extend_from_slice(&pack_bytes);

        // git never gzips a receive-pack body, so a retry, which acts like
        // git, sends it plain.
        let used_gzip = !self.retry_push && choices.chance(25, 100);
        let mut headers = vec![("cf-ray".to_string(), format!("omni-{nonce}"))];
        let body = if used_gzip {
            headers.push(("content-encoding".to_string(), "gzip".to_string()));
            gzip_bytes(&body)
        } else {
            body
        };

        let op = GuestOp::Http {
            method: "POST".to_string(),
            path: format!("/{REPO_NAME}/git-receive-pack"),
            headers,
            body,
            nonce: nonce.to_string(),
        };
        self.record_sent(&objects);
        self.sent_commits.insert(
            new_oid.clone(),
            SentCommit {
                files: files.clone(),
                objects: objects.clone(),
            },
        );
        let meta = OpMeta::Push {
            refname: branch.to_string(),
            old_oid,
            new_oid,
            files,
            objects,
            used_thin_delta,
            used_ofs_delta,
            deleted_file,
            used_gzip,
        };
        (op, meta)
    }

    fn make_multi_push(
        &mut self,
        choices: &mut Choices,
        now_ms: i64,
        nonce: &str,
    ) -> (GuestOp, OpMeta) {
        let i1 = choices.gen_range(BRANCHES.len());
        let i2 = (i1 + 1 + choices.gen_range(BRANCHES.len() - 1)) % BRANCHES.len();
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
            let fname = FILES[choices.gen_range(FILES.len())].to_string();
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
        self.record_sent(&all_objects);
        for u in &updates {
            self.sent_commits.insert(
                u.new_oid.clone(),
                SentCommit {
                    files: u.files.clone(),
                    objects: all_objects.clone(),
                },
            );
        }
        let meta = OpMeta::MultiPush {
            updates,
            objects: all_objects,
        };
        (op, meta)
    }

    fn make_bad_push(&mut self, choices: &mut Choices, nonce: &str) -> (GuestOp, OpMeta) {
        let branch = "refs/heads/main";
        let old_oid = self
            .branches
            .get(branch)
            .map(|b| b.tip_oid.clone())
            .unwrap_or_else(|| ZERO_OID.to_string());

        let kind_roll = choices.gen_range(7);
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
            2 => {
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
            3 => {
                // Mutated pack body with RECOMPUTED valid SHA-1 trailer.
                let blob = format!("bad-flip-{}\n", self.seq).into_bytes();
                let blob_oid = hash_object(ObjType::Blob, &blob);
                let mut pw = PackWriter::new(1);
                pw.add_full(ObjType::Blob, &blob);
                let (mut pack_bytes, _) = pw.finish();
                let body_len = pack_bytes.len().saturating_sub(20);
                if body_len > 12 {
                    let pos = 12 + choices.gen_range(body_len - 12);
                    pack_bytes[pos] ^= 0x5a;
                    let sum: [u8; 20] = Sha1::digest(&pack_bytes[..body_len]).into();
                    pack_bytes[body_len..].copy_from_slice(&sum);
                }
                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    blob_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("bitflip_valid_sha", body)
            }
            4 => {
                // Two-node cyclic REF_DELTA pack (A -> B, B -> A) with valid SHA-1.
                let a_oid = hash_object(ObjType::Blob, b"cycle-a");
                let b_oid = hash_object(ObjType::Blob, b"cycle-b");
                let d_a = build_append_delta(7, &[]);
                let d_b = build_append_delta(7, &[]);
                let mut pw = PackWriter::new(2);
                pw.add_ref_delta_precompressed(b_oid, d_a.len() as u64, &deflate(&d_a));
                pw.add_ref_delta_precompressed(a_oid, d_b.len() as u64, &deflate(&d_b));
                let (pack_bytes, _) = pw.finish();
                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    a_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("cyclic_ref_delta", body)
            }
            5 => {
                // OFS_DELTA with invalid out-of-bounds offset and valid SHA-1.
                let base = b"bad-ofs-base";
                let delta = build_append_delta(base.len(), b"-tail");
                let mut raw = Vec::new();
                raw.extend_from_slice(b"PACK");
                raw.extend_from_slice(&2u32.to_be_bytes());
                raw.extend_from_slice(&2u32.to_be_bytes());
                raw.extend_from_slice(&encode_entry_header(
                    ObjType::Blob.pack_type(),
                    base.len() as u64,
                ));
                raw.extend_from_slice(&deflate(base));
                raw.extend_from_slice(&encode_entry_header(TYPE_OFS_DELTA, delta.len() as u64));
                raw.extend_from_slice(&encode_ofs_delta_offset(9999));
                raw.extend_from_slice(&deflate(&delta));
                let sum: [u8; 20] = Sha1::digest(&raw).into();
                raw.extend_from_slice(&sum);

                let ghost_oid = hash_object(ObjType::Blob, b"bad-ofs-base-tail");
                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    ghost_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&raw);
                ("bad_ofs_delta", body)
            }
            _ => {
                // Adversarial delta claiming a 3 TB result_size (tests OOM DoS guard!).
                let base = b"hello";
                let base_oid = hash_object(ObjType::Blob, base);
                let mut delta = Vec::new();
                encode_delta_varint(base.len(), &mut delta);
                // Claim 3_000_000_000_000 bytes (encoded as 7-bit varint).
                let mut n: u64 = 3_000_000_000_000;
                loop {
                    let mut b = (n & 0x7f) as u8;
                    n >>= 7;
                    if n != 0 {
                        b |= 0x80;
                    }
                    delta.push(b);
                    if n == 0 {
                        break;
                    }
                }
                delta.push(1);
                delta.push(b'x');

                let mut pw = PackWriter::new(2);
                pw.add_full(ObjType::Blob, base);
                pw.add_ref_delta_precompressed(base_oid, delta.len() as u64, &deflate(&delta));
                let (pack_bytes, _) = pw.finish();
                let mut body = Vec::new();
                body.extend_from_slice(&text_pkt(&format!(
                    "{old_oid} {} {branch}\0report-status",
                    base_oid.to_hex()
                )));
                body.extend_from_slice(flush_pkt());
                body.extend_from_slice(&pack_bytes);
                ("delta_size_lie", body)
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

    fn make_tag_push(
        &mut self,
        choices: &mut Choices,
        now_ms: i64,
        nonce: &str,
    ) -> (GuestOp, OpMeta) {
        let keys: Vec<String> = self.branches.keys().cloned().collect();
        let branch = &keys[choices.gen_range(keys.len())];
        let target_oid = self.branches[branch].tip_oid.clone();
        let tag_ref = TAGS[choices.gen_range(TAGS.len())].to_string();
        let tag_name = tag_ref.strip_prefix("refs/tags/").unwrap_or(&tag_ref);
        let old_oid = self
            .tags
            .get(&tag_ref)
            .cloned()
            .unwrap_or_else(|| ZERO_OID.to_string());

        let ts = (now_ms / 1000).max(1_700_000_000);
        let tag_bytes = format!(
            "object {target_oid}\n\
             type commit\n\
             tag {tag_name}\n\
             tagger Omni <omni@example.com> {ts} +0000\n\n\
             release #{}\n",
            self.seq
        )
        .into_bytes();
        let tag_oid = hash_object(ObjType::Tag, &tag_bytes);
        let tag_hex = tag_oid.to_hex();

        let mut pw = PackWriter::new(1);
        pw.add_full(ObjType::Tag, &tag_bytes);
        let (pack_bytes, _) = pw.finish();

        let mut body = Vec::new();
        body.extend_from_slice(&text_pkt(&format!(
            "{old_oid} {tag_hex} {tag_ref}\0report-status"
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
        let objects = vec![(tag_oid, ObjType::Tag, tag_bytes)];
        self.record_sent(&objects);
        let meta = OpMeta::TagPush {
            refname: tag_ref,
            tag_oid: tag_hex,
            objects,
        };
        (op, meta)
    }

    fn record_sent(&mut self, objects: &[(Oid, ObjType, Vec<u8>)]) {
        for (oid, ty, data) in objects {
            self.sent_objects.insert(*oid, (*ty, data.clone()));
        }
    }

    /// The parents of a commit this client sent, first parent first.
    pub fn parents(&self, commit: &str) -> Option<Vec<String>> {
        let text = self.sent_text(commit, ObjType::Commit)?;
        Some(
            text.lines()
                .take_while(|l| !l.is_empty())
                .filter_map(|l| l.strip_prefix("parent "))
                .map(str::to_string)
                .collect(),
        )
    }

    /// The committer time, in seconds, of a commit this client sent.
    pub fn commit_time(&self, commit: &str) -> Option<i64> {
        let text = self.sent_text(commit, ObjType::Commit)?;
        let line = text.lines().find(|l| l.starts_with("committer "))?;
        line.rsplit(' ').nth(1)?.parse().ok()
    }

    /// Peels an oid this client sent to a commit: a tag becomes the commit
    /// it names.
    pub fn peel(&self, oid: &str) -> Option<String> {
        let (ty, _) = self.sent_objects.get(&Oid::from_hex(oid)?)?;
        match ty {
            ObjType::Commit => Some(oid.to_string()),
            ObjType::Tag => {
                let text = self.sent_text(oid, ObjType::Tag)?;
                let target = text.lines().next()?.strip_prefix("object ")?;
                self.peel(target)
            }
            _ => None,
        }
    }

    fn sent_text(&self, oid: &str, want: ObjType) -> Option<String> {
        match self.sent_objects.get(&Oid::from_hex(oid)?)? {
            (ty, data) if *ty == want => Some(String::from_utf8_lossy(data).into_owned()),
            _ => None,
        }
    }

    fn make_error_probe(&mut self, choices: &mut Choices, nonce: &str) -> (GuestOp, OpMeta) {
        let (kind, method, path, headers, body) = match choices.gen_range(5) {
            0 => (
                "not_found",
                "GET",
                format!("/api/{REPO_NAME}/does-not-exist"),
                vec![],
                vec![],
            ),
            1 => (
                "bad_repo_name",
                "GET",
                "/.hidden/info/refs?service=git-upload-pack".to_string(),
                vec![],
                vec![],
            ),
            2 => (
                "bad_service",
                "GET",
                format!("/{REPO_NAME}/info/refs?service=bogus-service"),
                vec![],
                vec![],
            ),
            3 => {
                let mut b = Vec::new();
                b.extend_from_slice(&text_pkt("command=fetch"));
                b.extend_from_slice(delim_pkt());
                b.extend_from_slice(&text_pkt("filter invalid:spec"));
                b.extend_from_slice(&text_pkt("done"));
                b.extend_from_slice(flush_pkt());
                (
                    "bad_filter",
                    "POST",
                    format!("/{REPO_NAME}/git-upload-pack"),
                    vec![("git-protocol".to_string(), "version=2".to_string())],
                    b,
                )
            }
            _ => (
                "bad_gzip",
                "POST",
                format!("/{REPO_NAME}/git-upload-pack"),
                vec![
                    ("git-protocol".to_string(), "version=2".to_string()),
                    ("content-encoding".to_string(), "gzip".to_string()),
                ],
                b"not-valid-gzip".to_vec(),
            ),
        };
        let op = GuestOp::Http {
            method: method.to_string(),
            path,
            headers,
            body,
            nonce: nonce.to_string(),
        };
        (op, OpMeta::ErrorProbe { kind })
    }

    /// Updates branch tips from an ls-refs response, as `git fetch` would.
    /// A push or delete whose reply was lost may have committed, so this
    /// adopts an advertised tip that this client sent and drops a branch
    /// that a possible delete removed. A response is ignored when an
    /// acknowledged push changed `branches` after the request was sent, since
    /// the server may have read its refs before that push.
    pub fn observe_ls_refs(&mut self, body: &[u8], sent_at: u64) {
        if self.ref_updates != sent_at {
            return;
        }
        let Ok(pkts) = parse_all(body) else {
            return;
        };
        let mut advertised: BTreeMap<String, String> = BTreeMap::new();
        for pkt in pkts {
            let Pkt::Data(bytes) = pkt else {
                continue;
            };
            let line = String::from_utf8_lossy(&bytes);
            let mut fields = line.trim_end_matches('\n').split(' ');
            if let (Some(oid), Some(refname)) = (fields.next(), fields.next()) {
                if refname.starts_with("refs/heads/") {
                    advertised.insert(refname.to_string(), oid.to_string());
                }
            }
        }
        let known = self.branches.len();
        self.branches
            .retain(|name, _| advertised.contains_key(name) || !self.maybe_deleted.contains(name));
        let mut changed = self.branches.len() != known;
        for (refname, oid) in advertised {
            if self
                .branches
                .get(&refname)
                .is_some_and(|b| b.tip_oid == oid)
            {
                continue;
            }
            let Some(sent) = self.sent_commits.get(&oid) else {
                continue;
            };
            for (obj_oid, ty, data) in &sent.objects {
                self.known_objects.insert(*obj_oid, (*ty, data.clone()));
            }
            self.commit_files.insert(oid.clone(), sent.files.clone());
            self.maybe_deleted.remove(&refname);
            self.branches.insert(
                refname,
                BranchModel {
                    tip_oid: oid,
                    prev_oid: None,
                    files: sent.files.clone(),
                },
            );
            changed = true;
        }
        if changed {
            self.ref_updates += 1;
        }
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
        if ng_refs.iter().any(|ng| ng.ends_with(" fetch first")) {
            self.needs_fetch = true;
        }
        if ok_refs.is_empty() && ng_refs.is_empty() {
            return PushStatus::MalformedReport;
        }
        if ok_refs.is_empty() {
            return PushStatus::Rejected(ng_refs.join("; "));
        }
        self.ref_updates += 1;
        self.retry_push = false;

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
            OpMeta::TagPush {
                refname,
                tag_oid,
                objects,
            } => {
                for (oid, ty, data) in objects {
                    self.known_objects.insert(*oid, (*ty, data.clone()));
                }
                self.tags.insert(refname.clone(), tag_oid.clone());
                PushStatus::Accepted
            }
            OpMeta::DeleteRef { refname, .. } => {
                self.branches.remove(refname);
                PushStatus::Accepted
            }
            _ => PushStatus::Accepted,
        }
    }
}

/// Encode a Git `OFS_DELTA` negative relative offset (exact inverse of
/// `git_server::pack::delta::parse_ofs_delta_offset`).
fn encode_ofs_delta_offset(mut n: u64) -> Vec<u8> {
    let mut buf = vec![(n & 0x7f) as u8];
    while n >= 128 {
        n = (n >> 7) - 1;
        buf.push(0x80 | (n & 0x7f) as u8);
    }
    buf.reverse();
    buf
}

/// Build a valid Git packfile containing `base` as a full entry, a delta entry
/// encoded as `OFS_DELTA` pointing backwards to `base`, and `rest` as full entries.
fn build_ofs_delta_pack(
    base_ty: ObjType,
    base_data: &[u8],
    delta_bytes: &[u8],
    rest: &[(ObjType, Vec<u8>)],
) -> Vec<u8> {
    let total = (2 + rest.len()) as u32;
    let mut out = Vec::new();
    out.extend_from_slice(b"PACK");
    out.extend_from_slice(&2u32.to_be_bytes());
    out.extend_from_slice(&total.to_be_bytes());

    let base_offset = out.len() as u64;
    out.extend_from_slice(&encode_entry_header(
        base_ty.pack_type(),
        base_data.len() as u64,
    ));
    out.extend_from_slice(&deflate(base_data));

    let delta_offset = out.len() as u64;
    let rel = delta_offset - base_offset;
    out.extend_from_slice(&encode_entry_header(
        TYPE_OFS_DELTA,
        delta_bytes.len() as u64,
    ));
    out.extend_from_slice(&encode_ofs_delta_offset(rel));
    out.extend_from_slice(&deflate(delta_bytes));

    for (ty, data) in rest {
        out.extend_from_slice(&encode_entry_header(ty.pack_type(), data.len() as u64));
        out.extend_from_slice(&deflate(data));
    }

    let sum: [u8; 20] = Sha1::digest(&out).into();
    out.extend_from_slice(&sum);
    out
}

/// Gzip-compress `data` for `Content-Encoding: gzip` HTTP requests.
fn gzip_bytes(data: &[u8]) -> Vec<u8> {
    let mut enc = GzEncoder::new(Vec::new(), Compression::fast());
    enc.write_all(data).expect("gzip write");
    enc.finish().expect("gzip finish")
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
