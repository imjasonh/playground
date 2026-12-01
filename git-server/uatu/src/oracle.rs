//! Checks API and fetch responses against the client's model.
//!
//! Every read resolves a ref, and an operation can load the repository state
//! more than once (one load per request, and retries). Each check therefore
//! works out the commits the ref named in each state the operation loaded,
//! and accepts a response only if it is exactly right for one of them.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use git_server::object::{parse_tree, ObjType, Oid, TreeEntry};
use git_server::pack::index::{resolve_pack, ExternalBases};
use git_server::pack::PackScanner;
use git_server::pktline::{parse_all, Pkt};
use git_server::storage::MemStore;
use serde_json::Value;

use crate::target::block_on_ready;
use crate::workload::GitClientModel;

/// The refs of one repository state that an operation loaded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Snapshot {
    pub head: String,
    pub refs: BTreeMap<String, String>,
    /// The state held no packs, so the server answers "repository is empty".
    pub empty: bool,
}

/// The commits a ref named across the states an operation loaded.
pub struct Resolved {
    pub commits: BTreeSet<String>,
    /// Some state was empty or lacked the ref, so a 404 is a right answer.
    pub may_be_missing: bool,
}

/// Resolves a short ref name the way the API does: `refs/heads/`, then
/// `refs/tags/`, then the name as given, peeled to a commit.
pub fn resolve(snapshots: &[Snapshot], refname: &str, client: &GitClientModel) -> Resolved {
    let mut out = Resolved {
        commits: BTreeSet::new(),
        may_be_missing: false,
    };
    for s in snapshots {
        let target = [
            format!("refs/heads/{refname}"),
            format!("refs/tags/{refname}"),
            refname.to_string(),
        ]
        .iter()
        .find_map(|r| s.refs.get(r));
        match (s.empty, target) {
            (false, Some(t)) => {
                if let Some(c) = client.peel(t) {
                    out.commits.insert(c);
                }
            }
            _ => out.may_be_missing = true,
        }
    }
    out
}

fn file<'a>(client: &'a GitClientModel, commit: &str, path: &str) -> Option<&'a Vec<u8>> {
    client.commit_files.get(commit)?.get(path)
}

fn path_missing_somewhere(client: &GitClientModel, r: &Resolved, path: &str) -> bool {
    r.may_be_missing || r.commits.iter().any(|c| file(client, c, path).is_none())
}

/// A file read must return the file at a commit the ref named.
pub fn check_blob(
    status: u16,
    body: &[u8],
    path: &str,
    r: &Resolved,
    client: &GitClientModel,
) -> Result<(), String> {
    match status {
        200 if r
            .commits
            .iter()
            .any(|c| file(client, c, path).is_some_and(|f| f[..] == *body)) =>
        {
            Ok(())
        }
        200 => Err(format!(
            "200 body ({} bytes) is not {path} at any resolved commit {:?}",
            body.len(),
            r.commits
        )),
        404 if !path_missing_somewhere(client, r, path) => Err(format!(
            "404 but {path} exists at every resolved commit {:?}",
            r.commits
        )),
        _ => Ok(()),
    }
}

fn first_parent(client: &GitClientModel, commit: &str) -> Option<String> {
    client.parents(commit)?.into_iter().next()
}

/// The commit that introduced each line of `path` at `commit`: the oldest
/// first-parent ancestor whose copy of the file still has the line. Every
/// line the workload writes names its own commit, so this is exact.
fn blame_truth(client: &GitClientModel, commit: &str, path: &str) -> Option<Vec<String>> {
    let text = String::from_utf8_lossy(file(client, commit, path)?).into_owned();
    let has_line = |c: &str, line: &str| {
        file(client, c, path).is_some_and(|f| String::from_utf8_lossy(f).lines().any(|l| l == line))
    };
    Some(
        text.lines()
            .map(|line| {
                let mut at = commit.to_string();
                while let Some(p) = first_parent(client, &at).filter(|p| has_line(p, line)) {
                    at = p;
                }
                at
            })
            .collect(),
    )
}

/// A blame must name a resolved commit and attribute each line to the commit
/// that introduced it.
pub fn check_blame(
    status: u16,
    body: &[u8],
    path: &str,
    r: &Resolved,
    client: &GitClientModel,
) -> Result<(), String> {
    match status {
        200 => {}
        404 if !path_missing_somewhere(client, r, path) => {
            return Err(format!(
                "404 but {path} exists at every resolved commit {:?}",
                r.commits
            ))
        }
        _ => return Ok(()),
    }
    let val: Value = serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
    let commit = val["commit"].as_str().ok_or("missing `commit`")?;
    if !r.commits.contains(commit) {
        return Err(format!(
            "blamed commit {commit} is not a resolved commit {:?}",
            r.commits
        ));
    }
    let want = blame_truth(client, commit, path)
        .ok_or_else(|| format!("200 but {path} does not exist at {commit}"))?;
    let lines = val["lines"].as_array().ok_or("missing `lines`")?;
    if lines.len() != want.len() {
        return Err(format!(
            "{} blame lines for a {}-line file at {commit}",
            lines.len(),
            want.len()
        ));
    }
    for (i, (got, want)) in lines.iter().zip(&want).enumerate() {
        if got["line"].as_u64() != Some(i as u64 + 1) {
            return Err(format!("line {} is numbered {}", i + 1, got["line"]));
        }
        if got["commit"].as_str() != Some(want) {
            return Err(format!(
                "line {} of {path} at {commit} blamed on {}, introduced by {want}",
                i + 1,
                got["commit"]
            ));
        }
        if got["time"].as_i64() != client.commit_time(want) {
            return Err(format!(
                "line {} time {} is not the committer time of {want}",
                i + 1,
                got["time"]
            ));
        }
    }
    Ok(())
}

fn sent<'a>(client: &'a GitClientModel, oid: &Oid, ty: ObjType) -> Option<&'a [u8]> {
    match client.sent_objects.get(oid)? {
        (t, data) if *t == ty => Some(data),
        _ => None,
    }
}

fn commit_tree(client: &GitClientModel, commit: &str) -> Option<Oid> {
    let data = sent(client, &Oid::from_hex(commit)?, ObjType::Commit)?;
    let text = std::str::from_utf8(data).ok()?;
    Oid::from_hex(text.lines().next()?.strip_prefix("tree ")?)
}

fn tree_entries(client: &GitClientModel, tree: &Oid) -> Option<Vec<TreeEntry>> {
    parse_tree(sent(client, tree, ObjType::Tree)?).ok()
}

/// The object at `path` in `commit`'s tree; the root tree for "".
fn object_at(client: &GitClientModel, commit: &str, path: &str) -> Option<Oid> {
    let mut oid = commit_tree(client, commit)?;
    for part in path.split('/').filter(|p| !p.is_empty()) {
        oid = tree_entries(client, &oid)?
            .into_iter()
            .find(|e| e.name == part)?
            .oid;
    }
    Some(oid)
}

/// The newest first-parent ancestor of `commit`, itself included, that
/// changed `path`.
fn last_change(client: &GitClientModel, commit: &str, path: &str) -> String {
    let here = object_at(client, commit, path);
    let mut at = commit.to_string();
    while let Some(p) = first_parent(client, &at).filter(|p| object_at(client, p, path) == here) {
        at = p;
    }
    at
}

fn dir_missing_somewhere(client: &GitClientModel, r: &Resolved, dir: &str) -> bool {
    r.may_be_missing
        || r.commits.iter().any(|c| {
            object_at(client, c, dir).is_none_or(|o| sent(client, &o, ObjType::Tree).is_none())
        })
}

/// A directory listing must match the tree at a resolved commit, and name the
/// commit that last changed each entry.
pub fn check_tree(
    status: u16,
    body: &[u8],
    dir: &str,
    r: &Resolved,
    client: &GitClientModel,
) -> Result<(), String> {
    match status {
        200 => {}
        404 if !dir_missing_somewhere(client, r, dir) => {
            return Err(format!(
                "404 but /{dir} exists at every resolved commit {:?}",
                r.commits
            ))
        }
        _ => return Ok(()),
    }
    let val: Value = serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
    let commit = val["commit"].as_str().ok_or("missing `commit`")?;
    if !r.commits.contains(commit) {
        return Err(format!(
            "listed commit {commit} is not a resolved commit {:?}",
            r.commits
        ));
    }
    let want = object_at(client, commit, dir)
        .and_then(|t| tree_entries(client, &t))
        .ok_or_else(|| format!("200 but /{dir} is not a directory at {commit}"))?;
    let got = val["entries"].as_array().ok_or("missing `entries`")?;
    if got.len() != want.len() {
        return Err(format!(
            "{} entries for /{dir} at {commit}, want {}",
            got.len(),
            want.len()
        ));
    }
    for (g, w) in got.iter().zip(&want) {
        let full = if dir.is_empty() {
            w.name.clone()
        } else {
            format!("{dir}/{}", w.name)
        };
        let (kind, size) = if w.is_tree() {
            ("tree", None)
        } else {
            let blob = sent(client, &w.oid, ObjType::Blob);
            ("blob", blob.map(|b| b.len() as u64))
        };
        if g["name"].as_str() != Some(&w.name)
            || g["mode"].as_str() != Some(&w.mode)
            || g["kind"].as_str() != Some(kind)
            || g["oid"].as_str() != Some(&w.oid.to_hex())
            || g["size"].as_u64() != size
        {
            return Err(format!(
                "entry {g} at {commit} does not match {kind} {} {} {} size {size:?}",
                w.mode,
                w.oid.to_hex(),
                w.name
            ));
        }
        let last = last_change(client, commit, &full);
        if g["last_commit"].as_str() != Some(&last) {
            return Err(format!(
                "/{full} at {commit}: last_commit {}, but {last} last changed it",
                g["last_commit"]
            ));
        }
        if g["last_commit_time"].as_i64() != client.commit_time(&last) {
            return Err(format!(
                "/{full} at {commit}: last_commit_time {} is not the committer time of {last}",
                g["last_commit_time"]
            ));
        }
    }
    Ok(())
}

/// The refs API must return the head and refs of a state the operation
/// loaded, and every ref must name an object the client pushed.
pub fn check_refs(
    status: u16,
    body: &[u8],
    snapshots: &[Snapshot],
    client: &GitClientModel,
) -> Result<(), String> {
    if status != 200 {
        return Ok(());
    }
    let val: Value = serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
    let head = val["head"].as_str().ok_or("missing `head`")?;
    let refs: BTreeMap<String, String> =
        serde_json::from_value(val["refs"].clone()).map_err(|e| format!("bad `refs`: {e}"))?;
    if !snapshots.iter().any(|s| s.head == head && s.refs == refs) {
        return Err(format!(
            "head {head} and {} refs match no loaded state",
            refs.len()
        ));
    }
    for (name, oid) in &refs {
        if Oid::from_hex(oid).is_none_or(|o| !client.sent_objects.contains_key(&o)) {
            return Err(format!("{name} names {oid}, which no push sent"));
        }
    }
    Ok(())
}

/// A partial-clone filter, with git's meaning: `tree:<n>` omits trees and
/// blobs at depth `n` or deeper, where the root tree is depth 0.
#[derive(Clone, Copy)]
enum Filter {
    BlobNone,
    BlobLimit(u64),
    TreeDepth(usize),
}

impl Filter {
    fn parse(spec: &str) -> Option<Self> {
        if spec == "blob:none" {
            return Some(Filter::BlobNone);
        }
        if let Some(n) = spec.strip_prefix("blob:limit=") {
            return match n.strip_suffix('k') {
                Some(k) => k.parse::<u64>().ok().map(|k| Filter::BlobLimit(k * 1024)),
                None => n.parse().ok().map(Filter::BlobLimit),
            };
        }
        spec.strip_prefix("tree:")?
            .parse()
            .ok()
            .map(Filter::TreeDepth)
    }

    fn tree(f: Option<Self>, depth: usize) -> bool {
        !matches!(f, Some(Filter::TreeDepth(n)) if depth >= n)
    }

    fn blob(f: Option<Self>, depth: usize, size: u64) -> bool {
        match f {
            None => true,
            Some(Filter::BlobNone) => false,
            Some(Filter::BlobLimit(n)) => size < n,
            Some(Filter::TreeDepth(n)) => depth < n,
        }
    }
}

/// Adds the objects under `tree` (at `depth`) that pass the filter.
fn add_tree(
    client: &GitClientModel,
    tree: Oid,
    depth: usize,
    filter: Option<Filter>,
    out: &mut BTreeSet<Oid>,
) {
    if !Filter::tree(filter, depth) || !out.insert(tree) {
        return;
    }
    for e in tree_entries(client, &tree).unwrap_or_default() {
        if e.is_tree() {
            add_tree(client, e.oid, depth + 1, filter, out);
        } else if let Some(b) = sent(client, &e.oid, ObjType::Blob) {
            if Filter::blob(filter, depth + 1, b.len() as u64) {
                out.insert(e.oid);
            }
        }
    }
}

fn ancestry(client: &GitClientModel, tip: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![tip.to_string()];
    while let Some(c) = stack.pop() {
        if seen.insert(c.clone()) {
            stack.extend(client.parents(&c).unwrap_or_default());
        }
    }
    seen
}

/// The commits plus the filtered trees and blobs they reach.
fn closure(
    client: &GitClientModel,
    commits: &BTreeSet<String>,
    filter: Option<Filter>,
) -> BTreeSet<Oid> {
    let mut out = BTreeSet::new();
    for c in commits {
        if let Some(oid) = Oid::from_hex(c) {
            out.insert(oid);
        }
        if let Some(tree) = commit_tree(client, c) {
            add_tree(client, tree, 0, filter, &mut out);
        }
    }
    out
}

/// Supplies thin-pack bases from the objects the client said it has.
struct ClientHas<'a> {
    client: &'a GitClientModel,
    has: &'a BTreeSet<Oid>,
}

#[async_trait::async_trait(?Send)]
impl ExternalBases for ClientHas<'_> {
    async fn get_object(&self, oid: Oid) -> Result<Option<(ObjType, Rc<Vec<u8>>)>, String> {
        Ok(self
            .has
            .contains(&oid)
            .then(|| self.client.sent_objects.get(&oid))
            .flatten()
            .map(|(ty, data)| (*ty, Rc::new(data.clone()))))
    }
}

/// What the client asked a fetch for.
pub struct FetchRequest<'a> {
    pub want: &'a str,
    pub have: Option<&'a str>,
    pub filter: Option<&'a str>,
    pub shallow: bool,
}

/// How a 200 fetch ended.
pub enum FetchOutcome {
    /// The response carried a complete pack.
    Pack,
    /// The pack stream stopped with an error after a backend fault.
    ErrorAfterFault,
}

/// A 200 fetch must carry a pack with every object the request needs, and
/// nothing a filter or `deepen` excludes. It may stop with an error only if
/// the backend failed during the operation.
pub fn check_fetch(
    body: &[u8],
    req: &FetchRequest,
    saw_backend_fault: bool,
    client: &GitClientModel,
) -> Result<FetchOutcome, String> {
    let pkts = parse_all(body).map_err(|e| format!("pkt-line parse error: {e:?}"))?;
    let mut in_packfile = false;
    let mut pack_bytes = Vec::new();
    let mut shallow_lines = BTreeSet::new();
    let mut error = None;
    for pkt in pkts {
        let Pkt::Data(data) = pkt else { continue };
        if !in_packfile {
            if data == b"packfile\n" {
                in_packfile = true;
            } else if let Some(oid) = data.strip_prefix(b"shallow ") {
                shallow_lines.insert(String::from_utf8_lossy(oid).trim().to_string());
            }
            continue;
        }
        match data.split_first() {
            Some((1, payload)) => pack_bytes.extend_from_slice(payload),
            Some((3, msg)) => error = Some(String::from_utf8_lossy(msg).trim().to_string()),
            _ => {}
        }
    }
    if let Some(msg) = error {
        return if saw_backend_fault {
            Ok(FetchOutcome::ErrorAfterFault)
        } else {
            Err(format!(
                "200 fetch ended with an error and no backend fault: {msg}"
            ))
        };
    }
    if !in_packfile || pack_bytes.is_empty() {
        return Err(format!(
            "missing packfile section (body_len={})",
            body.len()
        ));
    }
    let mut scanner = PackScanner::new();
    scanner
        .feed(&pack_bytes)
        .map_err(|e| format!("PackScanner::feed error: {e}"))?;
    let scanned = scanner
        .finish()
        .map_err(|e| format!("PackScanner::finish error: {e}"))?;

    let filter = match req.filter {
        Some(spec) => Some(Filter::parse(spec).ok_or_else(|| format!("bad filter {spec}"))?),
        None => None,
    };
    let has = match req.have {
        Some(h) => closure(client, &ancestry(client, h), None),
        None => BTreeSet::new(),
    };
    let resolved = block_on_ready(resolve_pack(
        &MemStore::default(),
        "fetch.pack",
        &scanned,
        &ClientHas { client, has: &has },
        Some(&pack_bytes),
    ))
    .map_err(|e| format!("pack does not resolve against the client's objects: {e}"))?;
    let present: BTreeMap<Oid, ObjType> = resolved.iter().map(|r| (r.oid, r.final_type)).collect();

    let want = Oid::from_hex(req.want).ok_or("invalid want")?;
    if !present.contains_key(&want) {
        return Err(format!("pack is missing the wanted commit {}", req.want));
    }
    let commits = if req.shallow {
        BTreeSet::from([req.want.to_string()])
    } else {
        ancestry(client, req.want)
    };
    let reachable = closure(client, &commits, filter);
    // The server can skip what the client has only when it honored the have;
    // a shallow fetch ignores haves.
    let skip = if req.shallow { &BTreeSet::new() } else { &has };
    if let Some(missing) = reachable
        .iter()
        .find(|o| !skip.contains(o) && !present.contains_key(o))
    {
        return Err(format!(
            "pack is missing {} (want {}, have {:?}, filter {:?}, shallow {})",
            missing.to_hex(),
            req.want,
            req.have,
            req.filter,
            req.shallow
        ));
    }
    for (oid, ty) in &present {
        let excluded = match ty {
            ObjType::Commit => req.shallow && *oid != want,
            ObjType::Tree | ObjType::Blob => filter.is_some() && !reachable.contains(oid),
            ObjType::Tag => false,
        };
        if excluded {
            return Err(format!(
                "pack has {ty:?} {}, which filter {:?} / shallow {} excludes",
                oid.to_hex(),
                req.filter,
                req.shallow
            ));
        }
    }
    if req.shallow {
        let has_parents = client.parents(req.want).is_some_and(|p| !p.is_empty());
        let want_listed = BTreeSet::from([req.want.to_string()]);
        let expected = if has_parents {
            &want_listed
        } else {
            &BTreeSet::new()
        };
        if shallow_lines != *expected {
            return Err(format!(
                "shallow-info lists {shallow_lines:?}, want {expected:?}"
            ));
        }
    }
    Ok(FetchOutcome::Pack)
}
