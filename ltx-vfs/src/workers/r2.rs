//! [`AsyncObjectStore`] over a Cloudflare R2 bucket binding.
//!
//! [`R2ObjectStore`] turns each store call into calls on an [`R2Binding`],
//! which speaks R2's own terms: `onlyIf` conditional headers, `{offset,
//! length}` ranges, `null` when a condition fails, and paged listings with a
//! cursor. The binding for a `worker::Bucket` is in the `wasm32` glue. Tests
//! use an in-memory binding with the same semantics.

use crate::store::AsyncObjectStore;
use crate::store::BoxFuture;
use crate::store::CasWriteOutcome;
use crate::store::ObjectMeta;
use crate::store::PutCondition;
use crate::store::StoreError;
use crate::store::StoredObjectOpt;

/// One page of an R2 `list`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct R2ListPage {
    pub objects: Vec<ObjectMeta>,
    pub truncated: bool,
    pub cursor: Option<String>,
}

/// An HTTP conditional header that R2 evaluates before a `put`, passed as
/// `onlyIf: Headers`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Precondition {
    pub header: &'static str,
    pub value: String,
}

fn put_precondition(condition: &PutCondition) -> Option<Precondition> {
    match condition {
        PutCondition::Unconditional => None,
        PutCondition::IfNoneMatchStar => Some(Precondition {
            header: "if-none-match",
            value: "*".to_string(),
        }),
        // R2 reports ETags without quotes, and `If-Match` compares quoted ones.
        PutCondition::IfMatch(etag) => Some(Precondition {
            header: "if-match",
            value: format!("\"{etag}\""),
        }),
    }
}

/// Largest integer that a JavaScript `number` holds exactly. `worker::Range`
/// panics on a larger offset or length.
const MAX_JS_INTEGER: u64 = (1 << 53) - 1;

/// A byte range in R2's `{offset, length}` form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct R2Range {
    pub offset: u64,
    pub length: u64,
}

/// Returns the R2 range for `get_range(offset, len)`, or `None` when `len` is
/// zero.
fn r2_range(offset: u64, len: u64) -> Result<Option<R2Range>, StoreError> {
    if len == 0 {
        return Ok(None);
    }
    if offset > MAX_JS_INTEGER || len > MAX_JS_INTEGER {
        return Err(StoreError::Permanent(format!(
            "range {offset}+{len} is past what an R2 range can hold"
        )));
    }
    Ok(Some(R2Range {
        offset,
        length: len,
    }))
}

/// The calls that [`R2ObjectStore`] makes on an R2 bucket, one for each
/// `R2Bucket` method it uses. Object metadata carries R2's unquoted `etag`,
/// not `httpEtag`. A binding reports a failed call as
/// [`StoreError::Transient`] unless it knows that a retry can't succeed.
pub trait R2Binding {
    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>>;

    /// Reads the whole object, or `range` of it.
    fn get<'a>(
        &'a self,
        key: &'a str,
        range: Option<R2Range>,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>>;

    /// Writes the object and returns its metadata, or `None` when `only_if`
    /// failed.
    fn put<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        only_if: Option<Precondition>,
    ) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>>;

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>>;

    /// Lists one page of the keys that start with `prefix`, after `cursor`.
    fn list<'a>(
        &'a self,
        prefix: &'a str,
        cursor: Option<String>,
    ) -> BoxFuture<'a, Result<R2ListPage, StoreError>>;
}

/// An [`AsyncObjectStore`] over an R2 bucket.
#[derive(Debug, Clone)]
pub struct R2ObjectStore<B> {
    binding: B,
}

impl<B: R2Binding> R2ObjectStore<B> {
    pub fn new(binding: B) -> Self {
        Self { binding }
    }
}

impl<B: R2Binding> AsyncObjectStore for R2ObjectStore<B> {
    fn get_with_meta<'a>(
        &'a self,
        key: &'a str,
    ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
        self.binding.get(key, None)
    }

    fn get_range<'a>(
        &'a self,
        key: &'a str,
        offset: u64,
        len: u64,
    ) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(async move {
            let Some(range) = r2_range(offset, len)? else {
                return Ok(self.binding.head(key).await?.map(|_| Vec::new()));
            };
            match self.binding.get(key, Some(range)).await {
                Ok(found) => Ok(found.map(|(bytes, _)| bytes)),
                // R2 refuses a range that starts at or past the end, where
                // the store contract reads nothing.
                Err(e) => match self.binding.head(key).await {
                    Ok(Some(meta)) if offset >= meta.size => Ok(Some(Vec::new())),
                    _ => Err(e),
                },
            }
        })
    }

    fn head<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
        self.binding.head(key)
    }

    fn put_conditional<'a>(
        &'a self,
        key: &'a str,
        data: Vec<u8>,
        condition: PutCondition,
        _now_ms: i64,
    ) -> BoxFuture<'a, Result<CasWriteOutcome, StoreError>> {
        Box::pin(async move {
            let only_if = put_precondition(&condition);
            if let Some(meta) = self.binding.put(key, data, only_if).await? {
                return Ok(CasWriteOutcome::Committed(meta));
            }
            let current_etag = self.binding.head(key).await?.map(|m| m.etag);
            Ok(CasWriteOutcome::PreconditionFailed { current_etag })
        })
    }

    fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        self.binding.delete(key)
    }

    fn list_prefix<'a>(
        &'a self,
        prefix: &'a str,
    ) -> BoxFuture<'a, Result<Vec<ObjectMeta>, StoreError>> {
        Box::pin(async move {
            let mut out = Vec::new();
            let mut cursor = None;
            loop {
                let page = self.binding.list(prefix, cursor).await?;
                out.extend(page.objects);
                if !page.truncated {
                    break;
                }
                cursor = Some(page.cursor.ok_or_else(|| {
                    StoreError::Transient(format!(
                        "R2 list of {prefix:?} is truncated but has no cursor"
                    ))
                })?);
            }
            out.sort_by(|a, b| a.key.cmp(&b.key));
            Ok(out)
        })
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::store::poll_immediate;
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    /// An in-memory bucket with R2's semantics: unquoted ETags, `onlyIf`
    /// headers, `null` from a refused put, ranges clamped to the object, and
    /// pages of `page_size` keys.
    #[derive(Debug)]
    pub(crate) struct FakeR2 {
        objects: RefCell<BTreeMap<String, (Vec<u8>, ObjectMeta)>>,
        next_etag: RefCell<u64>,
        page_size: usize,
        pub(crate) calls: RefCell<Vec<String>>,
    }

    impl FakeR2 {
        pub(crate) fn new(page_size: usize) -> Self {
            Self {
                objects: RefCell::default(),
                next_etag: RefCell::new(0),
                page_size,
                calls: RefCell::default(),
            }
        }

        fn log(&self, call: String) {
            self.calls.borrow_mut().push(call);
        }
    }

    fn matches_etag(header: &str, etag: &str) -> bool {
        header
            .split(',')
            .map(|t| t.trim().trim_start_matches("W/").trim_matches('"'))
            .any(|t| t == "*" || t == etag)
    }

    impl R2Binding for FakeR2 {
        fn head<'a>(
            &'a self,
            key: &'a str,
        ) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
            self.log(format!("head {key}"));
            let found = self.objects.borrow().get(key).map(|(_, o)| o.clone());
            Box::pin(async move { Ok(found) })
        }

        fn get<'a>(
            &'a self,
            key: &'a str,
            range: Option<R2Range>,
        ) -> BoxFuture<'a, Result<StoredObjectOpt, StoreError>> {
            self.log(match range {
                Some(r) => format!("get {key} {}+{}", r.offset, r.length),
                None => format!("get {key}"),
            });
            let found = self.objects.borrow().get(key).cloned();
            Box::pin(async move {
                let Some((bytes, object)) = found else {
                    return Ok(None);
                };
                let bytes = match range {
                    None => bytes,
                    Some(r) if r.offset >= bytes.len() as u64 => {
                        return Err(StoreError::Transient("range not satisfiable".into()))
                    }
                    Some(r) => {
                        let start = r.offset as usize;
                        let end = (start + r.length as usize).min(bytes.len());
                        bytes[start..end].to_vec()
                    }
                };
                Ok(Some((bytes, object)))
            })
        }

        fn put<'a>(
            &'a self,
            key: &'a str,
            data: Vec<u8>,
            only_if: Option<Precondition>,
        ) -> BoxFuture<'a, Result<Option<ObjectMeta>, StoreError>> {
            self.log(match &only_if {
                Some(p) => format!("put {key} {}: {}", p.header, p.value),
                None => format!("put {key}"),
            });
            let mut objects = self.objects.borrow_mut();
            let current = objects.get(key).map(|(_, o)| o.etag.clone());
            let allowed = match (&only_if, &current) {
                (None, _) => true,
                (Some(p), cur) if p.header == "if-none-match" => {
                    cur.as_deref().is_none_or(|e| !matches_etag(&p.value, e))
                }
                (Some(p), Some(cur)) if p.header == "if-match" => matches_etag(&p.value, cur),
                (Some(_), _) => false,
            };
            let result = allowed.then(|| {
                let mut next = self.next_etag.borrow_mut();
                *next += 1;
                let object = ObjectMeta {
                    key: key.to_string(),
                    etag: format!("{:032x}", *next),
                    size: data.len() as u64,
                    last_modified_ms: 1_000 + *next as i64,
                };
                objects.insert(key.to_string(), (data, object.clone()));
                object
            });
            Box::pin(async move { Ok(result) })
        }

        fn delete<'a>(&'a self, key: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
            self.log(format!("delete {key}"));
            self.objects.borrow_mut().remove(key);
            Box::pin(async move { Ok(()) })
        }

        fn list<'a>(
            &'a self,
            prefix: &'a str,
            cursor: Option<String>,
        ) -> BoxFuture<'a, Result<R2ListPage, StoreError>> {
            self.log(format!("list {prefix} {cursor:?}"));
            let objects = self.objects.borrow();
            let mut matching = objects
                .iter()
                .filter(|(k, _)| k.starts_with(prefix))
                .filter(|(k, _)| cursor.as_ref().is_none_or(|c| k.as_str() > c.as_str()))
                .map(|(_, (_, o))| o.clone());
            let objects: Vec<ObjectMeta> = matching.by_ref().take(self.page_size).collect();
            let truncated = matching.next().is_some();
            let page = R2ListPage {
                cursor: truncated.then(|| objects.last().expect("full page").key.clone()),
                objects,
                truncated,
            };
            Box::pin(async move { Ok(page) })
        }
    }

    #[test]
    fn preconditions_map_to_onlyif_headers() {
        assert_eq!(put_precondition(&PutCondition::Unconditional), None);
        assert_eq!(
            put_precondition(&PutCondition::IfNoneMatchStar),
            Some(Precondition {
                header: "if-none-match",
                value: "*".to_string()
            })
        );
        assert_eq!(
            put_precondition(&PutCondition::IfMatch("abc".to_string())),
            Some(Precondition {
                header: "if-match",
                value: "\"abc\"".to_string()
            })
        );
    }

    #[test]
    fn ranges_fit_javascript_numbers() {
        assert_eq!(r2_range(5, 0), Ok(None));
        assert_eq!(
            r2_range(4096, 128),
            Ok(Some(R2Range {
                offset: 4096,
                length: 128
            }))
        );
        assert!(matches!(
            r2_range(MAX_JS_INTEGER + 1, 1),
            Err(StoreError::Permanent(_))
        ));
    }

    #[test]
    fn conditional_puts_commit_or_report_the_current_etag() {
        let store = R2ObjectStore::new(FakeR2::new(1000));
        let put = |cond| {
            poll_immediate(store.put_conditional("db/refs/main.json", b"v".to_vec(), cond, 0))
        };

        let CasWriteOutcome::Committed(first) = put(PutCondition::IfNoneMatchStar).unwrap() else {
            panic!("first create must commit");
        };
        assert_eq!(
            put(PutCondition::IfNoneMatchStar).unwrap(),
            CasWriteOutcome::PreconditionFailed {
                current_etag: Some(first.etag.clone())
            }
        );
        let CasWriteOutcome::Committed(second) =
            put(PutCondition::IfMatch(first.etag.clone())).unwrap()
        else {
            panic!("If-Match on the current ETag must commit");
        };
        assert_ne!(second.etag, first.etag);
        assert_eq!(
            put(PutCondition::IfMatch(first.etag)).unwrap(),
            CasWriteOutcome::PreconditionFailed {
                current_etag: Some(second.etag)
            }
        );
        assert_eq!(
            poll_immediate(store.put_conditional(
                "db/missing.json",
                vec![],
                PutCondition::IfMatch("x".into()),
                0
            ))
            .unwrap(),
            CasWriteOutcome::PreconditionFailed { current_etag: None }
        );
        assert!(store
            .binding
            .calls
            .borrow()
            .contains(&"put db/refs/main.json if-none-match: *".to_string()));
    }

    #[test]
    fn reads_heads_and_deletes() {
        let store = R2ObjectStore::new(FakeR2::new(1000));
        let key = "db/main/l0/1-1-e1-t.ltx";
        poll_immediate(store.put_conditional(
            key,
            b"0123456789".to_vec(),
            PutCondition::Unconditional,
            0,
        ))
        .unwrap();

        let (bytes, meta) = poll_immediate(store.get_with_meta(key)).unwrap().unwrap();
        assert_eq!(bytes, b"0123456789");
        assert_eq!(meta.size, 10);
        assert_eq!(poll_immediate(store.head(key)).unwrap(), Some(meta));
        assert_eq!(
            poll_immediate(store.get_range(key, 2, 3)).unwrap(),
            Some(b"234".to_vec())
        );
        assert_eq!(
            poll_immediate(store.get_range(key, 8, 100)).unwrap(),
            Some(b"89".to_vec())
        );
        assert_eq!(
            poll_immediate(store.get_range(key, 3, 0)).unwrap(),
            Some(vec![])
        );
        assert_eq!(
            poll_immediate(store.get_range(key, 10, 4)).unwrap(),
            Some(vec![])
        );
        assert_eq!(
            poll_immediate(store.get_range(key, 99, 4)).unwrap(),
            Some(vec![])
        );
        assert_eq!(
            poll_immediate(store.get_range("db/nope.ltx", 0, 0)).unwrap(),
            None
        );
        assert_eq!(
            poll_immediate(store.get_range("db/nope.ltx", 0, 4)).unwrap(),
            None
        );
        assert!(store
            .binding
            .calls
            .borrow()
            .contains(&format!("get {key} 2+3")));

        poll_immediate(store.delete(key)).unwrap();
        assert_eq!(poll_immediate(store.head(key)).unwrap(), None);
    }

    #[test]
    fn list_follows_cursors_across_pages() {
        let store = R2ObjectStore::new(FakeR2::new(2));
        for k in ["a/1", "a/2", "a/3", "a/4", "a/5", "b/1"] {
            poll_immediate(store.put_conditional(k, vec![], PutCondition::Unconditional, 0))
                .unwrap();
        }
        let keys: Vec<String> = poll_immediate(store.list_prefix("a/"))
            .unwrap()
            .into_iter()
            .map(|m| m.key)
            .collect();
        assert_eq!(keys, ["a/1", "a/2", "a/3", "a/4", "a/5"]);
        let lists = store
            .binding
            .calls
            .borrow()
            .iter()
            .filter(|c| c.starts_with("list "))
            .count();
        assert_eq!(lists, 3);
    }
}
