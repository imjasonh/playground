//! Which databases `ATTACH` may open in server mode.
//!
//! The server's connection opens with the `ltx` VFS and URI file names, so an
//! `ATTACH` could otherwise name another bucket, another database, or, with
//! `vfs=unix`, a local file, and open it with the server's credentials. The
//! check here reads the file name the way SQLite and the `ltx` VFS do, and
//! refuses anything it can't place on the allowlist.

use std::path::Path;
use std::str::FromStr;

/// The databases that `ATTACH` may open in server mode, as bucket URI and
/// database ID pairs. Temporary and in-memory databases (`''` and
/// `':memory:'`) are always allowed, because they hold nothing outside the
/// connection.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AttachAllowlist(Vec<(String, String)>);

impl AttachAllowlist {
    /// Allows the database `db` in the bucket at `bucket`, which must match
    /// the `bucket=` URI parameter of the `ATTACH` exactly.
    pub fn allow(mut self, bucket: impl Into<String>, db: impl Into<String>) -> Self {
        self.0.push((bucket.into(), db.into()));
        self
    }

    /// Returns why the server refuses to `ATTACH` `file`, which is `None` when
    /// the file name isn't a string literal.
    pub(super) fn check(&self, file: Option<&str>) -> Result<(), String> {
        self.check_with_default_bucket(file, default_bucket())
    }

    /// Like [`Self::check`], with the bucket that the `ltx` VFS opens when a
    /// file name has no `bucket=`.
    fn check_with_default_bucket(
        &self,
        file: Option<&str>,
        default_bucket: Option<String>,
    ) -> Result<(), String> {
        let file = file.ok_or("ATTACH in server mode needs a string literal file name")?;
        if file.is_empty() || file == ":memory:" {
            return Ok(());
        }
        let (path, params) = parse_file_name(file)?;
        let param = |key: &str| -> Result<Option<&str>, String> {
            let mut values = params.iter().filter(|(k, _)| k == key);
            let value = values.next().map(|(_, v)| v.as_str());
            match values.next() {
                Some(_) => Err(format!("ATTACH of {file:?}: {key}= appears more than once")),
                None => Ok(value),
            }
        };
        if params.iter().any(|(k, v)| k == "vfs" && v != "ltx") {
            return Err(format!(
                "ATTACH of {file:?}: server mode opens only ltx databases, not local files"
            ));
        }
        if param("ctx")?.is_some() {
            return Err(format!(
                "ATTACH of {file:?}: ctx= is internal to the server"
            ));
        }
        let Some(bucket) = param("bucket")?.map(str::to_string).or(default_bucket) else {
            return Err(format!("ATTACH of {file:?}: name the bucket with bucket="));
        };
        let db = match param("db")? {
            Some(db) => db.to_string(),
            None => db_from_path(&path),
        };
        if self.0.iter().any(|(b, d)| *b == bucket && *d == db) {
            return Ok(());
        }
        Err(format!(
            "ATTACH of {file:?}: server mode doesn't allow database {db:?} in {bucket}; \
             the operator can add {bucket}/{db} to LTX_ATTACH_ALLOW"
        ))
    }
}

impl FromStr for AttachAllowlist {
    type Err = String;

    /// Parses comma-separated `bucket/db` pairs, such as
    /// `gs://my-bucket/prefix/app,s3://other/reports`. The database ID is the
    /// part after the last `/`.
    fn from_str(list: &str) -> Result<Self, String> {
        let mut allowlist = Self::default();
        for entry in list.split(',').map(str::trim).filter(|e| !e.is_empty()) {
            let (bucket, db) = entry
                .rsplit_once('/')
                .filter(|(bucket, db)| !bucket.is_empty() && !db.is_empty())
                .ok_or_else(|| format!("{entry:?} isn't a bucket/db pair"))?;
            allowlist = allowlist.allow(bucket, db);
        }
        Ok(allowlist)
    }
}

/// The bucket that the `ltx` VFS opens when a file name has no `bucket=`.
fn default_bucket() -> Option<String> {
    std::env::var("LTX_BUCKET")
        .ok()
        .filter(|uri| !uri.trim().is_empty())
}

/// The database ID that the `ltx` VFS uses when a file name has no `db=`.
fn db_from_path(path: &str) -> String {
    Path::new(path)
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("default")
        .to_string()
}

/// Splits a file name into its path and URI parameters as `sqlite3ParseUri`
/// does. Only a name that starts with `file:` is a URI.
fn parse_file_name(file: &str) -> Result<(String, Vec<(String, String)>), String> {
    let Some(uri) = file.strip_prefix("file:") else {
        return Ok((file.to_string(), Vec::new()));
    };
    // SQLite drops the rest of a path or parameter after an encoded NUL.
    if uri.to_ascii_lowercase().contains("%00") {
        return Err(format!("ATTACH of {file:?}: the URI contains %00"));
    }
    let uri = uri.split('#').next().unwrap_or_default();
    let (path, query) = uri.split_once('?').unwrap_or((uri, ""));
    let path = match path.strip_prefix("//") {
        Some(rest) => {
            let (authority, path) = rest.find('/').map_or((rest, ""), |i| rest.split_at(i));
            if !authority.is_empty() && authority != "localhost" {
                return Err(format!("ATTACH of {file:?}: invalid URI authority"));
            }
            path
        }
        None => path,
    };
    let params = query
        .split('&')
        .map(|option| option.split_once('=').unwrap_or((option, "")))
        .filter(|(key, _)| !key.is_empty())
        .map(|(key, value)| (percent_decode(key), percent_decode(value)))
        .collect();
    Ok((percent_decode(path), params))
}

fn percent_decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let hex = bytes
            .get(i + 1..i + 3)
            .filter(|_| bytes[i] == b'%')
            .and_then(|h| std::str::from_utf8(h).ok())
            .and_then(|h| u8::from_str_radix(h, 16).ok());
        match hex {
            Some(byte) => {
                out.push(byte);
                i += 3;
            }
            None => {
                out.push(bytes[i]);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn allowlist() -> AttachAllowlist {
        "/srv/bucket/app,gs://other/prefix/reports".parse().unwrap()
    }

    #[test]
    fn parses_bucket_db_pairs() {
        assert_eq!(
            allowlist(),
            AttachAllowlist::default()
                .allow("/srv/bucket", "app")
                .allow("gs://other/prefix", "reports")
        );
        assert_eq!(
            "".parse::<AttachAllowlist>(),
            Ok(AttachAllowlist::default())
        );
        assert!("app".parse::<AttachAllowlist>().is_err());
        assert!("gs://b/".parse::<AttachAllowlist>().is_err());
    }

    fn check(list: &AttachAllowlist, file: Option<&str>) -> Result<(), String> {
        list.check_with_default_bucket(file, None)
    }

    #[test]
    fn a_file_name_without_bucket_uses_the_default_bucket() {
        let list = allowlist();
        let default = || Some("/srv/bucket".to_string());
        for file in [
            "app.db",
            "/elsewhere/app.db",
            "file:app.db?branch=feature",
            "file:x?db=app",
        ] {
            assert_eq!(
                list.check_with_default_bucket(Some(file), default()),
                Ok(()),
                "{file}"
            );
            assert!(check(&list, Some(file)).is_err(), "{file}");
        }
        assert!(list
            .check_with_default_bucket(Some("secret.db"), default())
            .is_err());
    }

    #[test]
    fn allows_listed_and_temporary_databases() {
        let list = allowlist();
        for file in [
            "",
            ":memory:",
            "file:app.db?bucket=/srv/bucket&branch=feature",
            "file:x.db?vfs=ltx&bucket=/srv/bucket&db=app",
            "file:reports.db?bucket=gs://other/prefix&txid=3",
            "file://localhost/x.db?bucket=%2Fsrv%2Fbucket&db=app",
        ] {
            assert_eq!(check(&list, Some(file)), Ok(()), "{file}");
        }
    }

    #[test]
    fn refuses_everything_else() {
        let list = allowlist();
        for file in [
            "file:secret.db?bucket=/srv/bucket",
            "file:app.db?bucket=/srv/other",
            "file:app.db?bucket=/srv/bucket&db=secret",
            "file:/etc/passwd?vfs=unix",
            "file:app.db?bucket=/srv/bucket&vfs=%75nix",
            "file:app.db?bucket=/srv/bucket&vfs=ltx&vfs=unix",
            "file:app.db?bucket=/srv/bucket&bucket=/srv/other",
            "file:app.db?bucket=/srv/bucket&db=app&db=secret",
            "file:app.db?bucket=/srv/bucket&ctx=1",
            "file:app.db?bucket=/srv/bucket%00&db=app",
            "file://evil/app.db?bucket=/srv/bucket",
            "file:?vfs=unix",
            "/srv/bucket/app.db",
        ] {
            assert!(check(&list, Some(file)).is_err(), "{file}");
        }
        assert!(check(&list, None).is_err());
    }
}
