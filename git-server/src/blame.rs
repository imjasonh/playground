//! Line-level blame, powered by the push-time file-log index.
//!
//! The classic blame algorithm walks the whole commit graph diffing trees to
//! find when a path changed — unaffordable in a Worker. Instead, every push
//! records, per changed path, a link to the *previous* (commit, blob) that
//! touched that path (see [`crate::repo::FileLogRecord`]). Blame then:
//!
//! 1. hops that chain to enumerate the file's versions, newest → oldest
//!    (one small index lookup, zero history walking);
//! 2. reads only the blob versions of *this file* from the odb;
//! 3. diffs each adjacent pair ([`crate::diff`]), attributing lines to the
//!    version where they first appear.
//!
//! Cost is proportional to the file's own change count, not repo history.
//!
//! Known approximation (documented in docs/design.md): the chain follows the
//! first-parent line as recorded at push time. Histories with concurrent
//! branches touching the same path can attribute a line to the merge-side
//! commit rather than the original author, like `git blame --first-parent`.

use crate::diff::{match_lines, split_lines};
use crate::object::{parse_commit, ObjType, Oid};
use crate::odb::Odb;
use crate::repo::{Change, FileLogSegment};
use serde::Serialize;

/// Attribution for one line of the blamed file.
#[derive(Debug, Clone, Serialize)]
pub struct BlameLine {
    /// 1-based line number in the blamed version.
    pub line: usize,
    /// Hex oid of the commit that introduced this line.
    pub commit: String,
    /// Commit time of that commit.
    pub time: i64,
}

/// A version of the file along its change chain.
struct Version {
    commit: String,
    time: i64,
    blob: Oid,
}

/// Compute blame for `path` as of `at_commit`.
///
/// Returns `None` if the path has no file-log chain (never touched) or does
/// not exist at that commit.
pub async fn blame(
    odb: &Odb<'_>,
    segments: &[FileLogSegment],
    at_commit: Oid,
    path: &str,
) -> Result<Option<Vec<BlameLine>>, String> {
    // All of the path's records, newest first, collected in ONE pass over the
    // segments (the chain is then resolved from a commit→record map instead
    // of re-scanning per hop).
    let path_records = crate::repo::records_for_path(segments, path);
    if path_records.is_empty() {
        return Ok(None);
    }
    let by_commit: std::collections::HashMap<&str, &crate::repo::FileLogRecord> = path_records
        .iter()
        .map(|r| (r.commit.as_str(), *r))
        .collect();

    // Find the starting record along `at_commit`'s first-parent ancestry:
    // exact hit if `at_commit` touched `path`, otherwise walk first parents
    // until we hit the most recent ancestor that did. Falling back to
    // `path_records[0]` would leak another branch's version of `path`.
    let start = {
        let mut found = None;
        let mut cur = Some(at_commit);
        let mut hops = 0usize;
        while let Some(cid) = cur {
            let hex = cid.to_hex();
            if let Some(&rec) = by_commit.get(hex.as_str()) {
                found = Some(rec);
                break;
            }
            hops += 1;
            if hops >= 4096 {
                break;
            }
            let bytes = match odb.read_typed(cid, ObjType::Commit).await {
                Ok(b) => b,
                Err(_) => break,
            };
            let parsed = match parse_commit(&bytes) {
                Ok(c) => c,
                Err(_) => break,
            };
            cur = parsed.parents.first().copied();
        }
        match found {
            Some(rec) => rec,
            None => return Ok(None),
        }
    };
    if start.change == Change::Delete {
        return Ok(None);
    }

    // Build the version chain, newest first, stopping at the introducing Add.
    let mut versions: Vec<Version> = Vec::new();
    let mut cursor = Some(start);
    while let Some(rec) = cursor {
        if rec.change == Change::Delete {
            // A delete inside the chain: everything newer was a re-add;
            // attribution stops at the re-add.
            break;
        }
        versions.push(Version {
            commit: rec.commit.clone(),
            time: rec.time,
            blob: Oid::from_hex(&rec.blob).ok_or("corrupt filelog blob oid")?,
        });
        if rec.change == Change::Add {
            break;
        }
        cursor = match (&rec.prev_commit, &rec.prev_blob) {
            (Some(pc), Some(_)) => by_commit.get(pc.as_str()).copied(),
            _ => None,
        };
    }
    if versions.is_empty() {
        return Ok(None);
    }

    // Read the newest version's content; every line starts unattributed.
    let newest = odb.read_typed(versions[0].blob, ObjType::Blob).await?;
    let line_count = split_lines(&newest).len();
    let mut attribution: Vec<Option<usize>> = vec![None; line_count]; // version idx

    // `carry[i]` = which line of the *current* (older) version corresponds to
    // final line i, or None once attributed/lost.
    let mut carry: Vec<Option<usize>> = (0..line_count).map(Some).collect();
    let mut newer_content = newest;

    for vi in 0..versions.len() {
        let is_last = vi + 1 == versions.len();
        if is_last {
            // Introducing version: everything still unattributed belongs here.
            for (i, slot) in carry.iter().enumerate() {
                if slot.is_some() && attribution[i].is_none() {
                    attribution[i] = Some(vi);
                }
            }
            break;
        }
        let older_content = odb.read_typed(versions[vi + 1].blob, ObjType::Blob).await?;
        // matches: (older_line, newer_line) pairs.
        let matches = match_lines(&older_content, &newer_content);
        let mut newer_to_older: std::collections::HashMap<usize, usize> =
            std::collections::HashMap::with_capacity(matches.len());
        for (o, n) in matches {
            newer_to_older.insert(n, o);
        }
        for i in 0..line_count {
            if attribution[i].is_some() {
                continue;
            }
            if let Some(cur_line) = carry[i] {
                match newer_to_older.get(&cur_line) {
                    Some(&older_line) => carry[i] = Some(older_line),
                    None => {
                        // Line does not exist in the older version: it was
                        // introduced by this (newer) version.
                        attribution[i] = Some(vi);
                        carry[i] = None;
                    }
                }
            }
        }
        newer_content = older_content;
    }

    let out = attribution
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let v = &versions[a.unwrap_or(0)];
            BlameLine {
                line: i + 1,
                commit: v.commit.clone(),
                time: v.time,
            }
        })
        .collect();
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::object::{encode_tree, hash_object, TreeEntry};
    use crate::odb::{index_key, pack_key};
    use crate::pack::index::{resolve_pack, NoExternalBases, PackIndex};
    use crate::pack::scan::PackScanner;
    use crate::pack::write::PackWriter;
    use crate::repo::FileLogRecord;
    use crate::storage::{MemStore, Store};
    use futures::executor::block_on;

    #[test]
    fn multi_branch_blame_walks_ancestry_not_other_branch() {
        block_on(async {
            let store = MemStore::new();
            let blob_a = b"line1\n".to_vec();
            let oid_blob_a = hash_object(ObjType::Blob, &blob_a);
            let blob_b = b"line1\nline2\nline3\n".to_vec();
            let oid_blob_b = hash_object(ObjType::Blob, &blob_b);
            let other = b"other\n".to_vec();
            let oid_other = hash_object(ObjType::Blob, &other);

            let tree_a = encode_tree(&[TreeEntry {
                mode: "100644".into(),
                name: "f.txt".into(),
                oid: oid_blob_a,
            }]);
            let oid_tree_a = hash_object(ObjType::Tree, &tree_a);
            let c1 = format!(
                "tree {}\nauthor A <a@e> 100 +0000\ncommitter A <a@e> 100 +0000\n\nc1\n",
                oid_tree_a.to_hex()
            )
            .into_bytes();
            let oid_c1 = hash_object(ObjType::Commit, &c1);

            // dev commit c2 does NOT touch f.txt (only adds other.txt).
            let tree_dev = encode_tree(&[
                TreeEntry {
                    mode: "100644".into(),
                    name: "f.txt".into(),
                    oid: oid_blob_a,
                },
                TreeEntry {
                    mode: "100644".into(),
                    name: "other.txt".into(),
                    oid: oid_other,
                },
            ]);
            let oid_tree_dev = hash_object(ObjType::Tree, &tree_dev);
            let c_dev = format!(
                "tree {}\nparent {}\nauthor A <a@e> 200 +0000\ncommitter A <a@e> 200 +0000\n\ndev\n",
                oid_tree_dev.to_hex(),
                oid_c1.to_hex()
            )
            .into_bytes();
            let oid_c_dev = hash_object(ObjType::Commit, &c_dev);

            // main commit c_main modifies f.txt to 3 lines (newer in file-log!).
            let tree_main = encode_tree(&[TreeEntry {
                mode: "100644".into(),
                name: "f.txt".into(),
                oid: oid_blob_b,
            }]);
            let oid_tree_main = hash_object(ObjType::Tree, &tree_main);
            let c_main = format!(
                "tree {}\nparent {}\nauthor A <a@e> 300 +0000\ncommitter A <a@e> 300 +0000\n\nmain\n",
                oid_tree_main.to_hex(),
                oid_c1.to_hex()
            )
            .into_bytes();
            let oid_c_main = hash_object(ObjType::Commit, &c_main);

            let objs = [
                (ObjType::Blob, blob_a),
                (ObjType::Blob, blob_b),
                (ObjType::Blob, other),
                (ObjType::Tree, tree_a),
                (ObjType::Tree, tree_dev),
                (ObjType::Tree, tree_main),
                (ObjType::Commit, c1),
                (ObjType::Commit, c_dev),
                (ObjType::Commit, c_main),
            ];
            let mut pw = PackWriter::new(objs.len() as u32);
            for (ty, data) in &objs {
                pw.add_full(*ty, data);
            }
            let (pack, _) = pw.finish();
            let mut sc = PackScanner::new();
            sc.feed(&pack).unwrap();
            let scanned = sc.finish().unwrap();
            let id = hex::encode(scanned.checksum);
            let pk = pack_key("r", &id);
            store.put(&pk, pack.clone()).await.unwrap();
            let recs = resolve_pack(&store, &pk, &scanned, &NoExternalBases, Some(&pack))
                .await
                .unwrap();
            let idx = PackIndex::new(recs);
            store
                .put(&index_key("r", &id), idx.to_bytes())
                .await
                .unwrap();

            let odb = Odb::open(&store, "r", &[id]).await.unwrap();
            let seg = FileLogSegment {
                records: vec![
                    FileLogRecord {
                        path: "f.txt".into(),
                        commit: oid_c1.to_hex(),
                        time: 100,
                        blob: oid_blob_a.to_hex(),
                        prev_commit: None,
                        prev_blob: None,
                        change: Change::Add,
                    },
                    FileLogRecord {
                        path: "f.txt".into(),
                        commit: oid_c_main.to_hex(),
                        time: 300,
                        blob: oid_blob_b.to_hex(),
                        prev_commit: Some(oid_c1.to_hex()),
                        prev_blob: Some(oid_blob_a.to_hex()),
                        change: Change::Modify,
                    },
                ],
            };

            // Blame at c_dev must resolve to c1 (1 line), NOT c_main (3 lines).
            let lines = blame(&odb, &[seg], oid_c_dev, "f.txt")
                .await
                .unwrap()
                .unwrap();
            assert_eq!(lines.len(), 1);
            assert_eq!(lines[0].commit, oid_c1.to_hex());
        });
    }
}
