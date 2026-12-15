//! Decides whether a query can run on a node that doesn't hold the writer
//! lease.
//!
//! The classifier errs toward "write": a write that runs on the lease holder
//! costs one forwarding hop, while a write that runs on a reader fails. A
//! query is a read only when every statement in it is one of:
//!
//! - `SELECT ...`
//! - `WITH ... SELECT ...`
//! - `EXPLAIN ...`, which compiles a statement without running it
//! - a `PRAGMA` from [`VALUE_PRAGMAS`] with no argument, or from
//!   [`QUERY_PRAGMAS`] with no argument or a parenthesized one
//!
//! A `SELECT` that calls an `ltx_*` function other than `ltx_deploy_diff` is
//! a write, because those functions create, delete, and promote branches.

/// Pragmas that report a value when called without an argument, and change it
/// when given one.
pub const VALUE_PRAGMAS: &[&str] = &[
    "application_id",
    "auto_vacuum",
    "collation_list",
    "compile_options",
    "data_version",
    "database_list",
    "encoding",
    "foreign_keys",
    "freelist_count",
    "function_list",
    "journal_mode",
    "ltx_branch",
    "module_list",
    "page_count",
    "page_size",
    "pragma_list",
    "schema_version",
    "user_version",
];

/// Pragmas that only read, with or without a parenthesized argument.
pub const QUERY_PRAGMAS: &[&str] = &[
    "foreign_key_check",
    "foreign_key_list",
    "index_info",
    "index_list",
    "index_xinfo",
    "integrity_check",
    "quick_check",
    "table_info",
    "table_list",
    "table_xinfo",
];

/// The `ltx_*` SQL function that only reads.
const READ_ONLY_LTX_FUNCTION: &str = "ltx_deploy_diff";

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token<'a> {
    /// A bare word, such as a keyword, a name, or a number.
    Word(&'a str),
    /// A quoted name (`"x"`, `` `x` ``, or `[x]`) without its quotes.
    Quoted(&'a str),
    /// A string or blob literal.
    Literal,
    Punct(char),
}

impl Token<'_> {
    fn is_keyword(&self, keyword: &str) -> bool {
        matches!(self, Token::Word(w) if w.eq_ignore_ascii_case(keyword))
    }

    fn name(&self) -> Option<&str> {
        match self {
            Token::Word(w) | Token::Quoted(w) => Some(w),
            _ => None,
        }
    }
}

/// Splits `sql` into statements of tokens, dropping comments and empty
/// statements. Returns `None` when a quote or comment doesn't close.
fn statements(sql: &str) -> Option<Vec<Vec<Token<'_>>>> {
    let bytes = sql.as_bytes();
    let mut out = Vec::new();
    let mut current = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            _ if b.is_ascii_whitespace() => i += 1,
            b'-' if bytes.get(i + 1) == Some(&b'-') => {
                i = sql[i..].find('\n').map_or(bytes.len(), |n| i + n + 1);
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i = i + 2 + sql[i + 2..].find("*/")? + 2;
            }
            b'\'' => {
                i = skip_quoted(bytes, i, b'\'')?;
                current.push(Token::Literal);
            }
            b'"' | b'`' | b'[' => {
                let close = if b == b'[' { b']' } else { b };
                let end = skip_quoted(bytes, i, close)?;
                current.push(Token::Quoted(&sql[i + 1..end - 1]));
                i = end;
            }
            b';' => {
                if !current.is_empty() {
                    out.push(std::mem::take(&mut current));
                }
                i += 1;
            }
            _ if b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || b >= 0x80 => {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric()
                        || bytes[i] == b'_'
                        || bytes[i] == b'$'
                        || bytes[i] >= 0x80)
                {
                    i += 1;
                }
                current.push(Token::Word(&sql[start..i]));
            }
            _ => {
                current.push(Token::Punct(char::from(b)));
                i += 1;
            }
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    Some(out)
}

/// Returns the index just past the quote that closes the one at `start`. A
/// doubled closing quote stands for itself, except in `[...]`.
fn skip_quoted(bytes: &[u8], start: usize, close: u8) -> Option<usize> {
    let mut i = start + 1;
    loop {
        if *bytes.get(i)? == close {
            if close != b']' && bytes.get(i + 1) == Some(&close) {
                i += 2;
                continue;
            }
            return Some(i + 1);
        }
        i += 1;
    }
}

/// Reports whether every statement in `sql` only reads.
pub fn is_read_only(sql: &str) -> bool {
    statements(sql).is_some_and(|stmts| stmts.iter().all(|s| statement_is_read(s)))
}

fn statement_is_read(tokens: &[Token<'_>]) -> bool {
    let Some(first) = tokens.first() else {
        return true;
    };
    if first.is_keyword("EXPLAIN") {
        return true;
    }
    if first.is_keyword("PRAGMA") {
        return pragma_is_read(&tokens[1..]);
    }
    let selects = first.is_keyword("SELECT")
        || (first.is_keyword("WITH")
            && main_keyword_after_ctes(&tokens[1..]).is_some_and(|t| t.is_keyword("SELECT")));
    selects && !calls_writing_ltx_function(tokens)
}

/// Returns the token that starts the statement after a `WITH` clause.
///
/// Each common table expression is `name [(columns)] AS [[NOT]
/// MATERIALIZED] (body)`, separated by commas. After a parenthesized group
/// closes at the top level, the next token is `AS`, a comma, or the main
/// statement.
fn main_keyword_after_ctes<'t, 'a>(tokens: &'t [Token<'a>]) -> Option<&'t Token<'a>> {
    let mut depth = 0usize;
    let mut after_group = false;
    for tok in tokens {
        match tok {
            Token::Punct('(') => {
                if depth == 0 && after_group {
                    return None;
                }
                depth += 1;
            }
            Token::Punct(')') => {
                depth = depth.checked_sub(1)?;
                after_group = depth == 0;
            }
            _ if depth > 0 => {}
            Token::Punct(',') => after_group = false,
            _ if tok.is_keyword("AS") => after_group = false,
            _ if after_group => return Some(tok),
            _ => {}
        }
    }
    None
}

fn calls_writing_ltx_function(tokens: &[Token<'_>]) -> bool {
    tokens.windows(2).any(|pair| {
        let is_call = pair[1] == Token::Punct('(');
        let writes = pair[0].name().is_some_and(|n| {
            n.as_bytes()
                .get(..4)
                .is_some_and(|p| p.eq_ignore_ascii_case(b"ltx_"))
                && !n.eq_ignore_ascii_case(READ_ONLY_LTX_FUNCTION)
        });
        is_call && writes
    })
}

fn pragma_is_read(tokens: &[Token<'_>]) -> bool {
    let (name, rest) = match tokens {
        [_, Token::Punct('.'), name, rest @ ..] => (name, rest),
        [name, rest @ ..] => (name, rest),
        [] => return false,
    };
    let Some(name) = name.name() else {
        return false;
    };
    let listed = |list: &[&str]| list.iter().any(|p| p.eq_ignore_ascii_case(name));
    match rest {
        [] => listed(VALUE_PRAGMAS) || listed(QUERY_PRAGMAS),
        [Token::Punct('('), .., Token::Punct(')')] => listed(QUERY_PRAGMAS),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads() {
        for sql in [
            "SELECT 1",
            "  select * from t where x = 'a; DELETE FROM t'",
            "-- leading comment\nSELECT 1; /* two */ SELECT 2;",
            "SELECT \"weird;name\" FROM [t;]",
            "WITH a AS (SELECT 1) SELECT * FROM a",
            "WITH RECURSIVE a(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM a WHERE n<5), b AS NOT MATERIALIZED (SELECT 2) SELECT * FROM a, b",
            "EXPLAIN QUERY PLAN SELECT 1",
            "EXPLAIN DELETE FROM t",
            "PRAGMA user_version",
            "PRAGMA main.table_info(t)",
            "pragma integrity_check",
            "PRAGMA ltx_branch",
            "SELECT * FROM ltx_deploy_diff('feature', 'main')",
            "SELECT ltx_note FROM t",
            "",
            ";;",
        ] {
            assert!(is_read_only(sql), "{sql:?} should be a read");
        }
    }

    #[test]
    fn writes() {
        for sql in [
            "INSERT INTO t VALUES (1)",
            "SELECT 1; DELETE FROM t",
            "WITH a AS (SELECT 1) INSERT INTO t SELECT * FROM a",
            "WITH a(x) AS (SELECT 1) DELETE FROM t WHERE x IN a",
            "WITH a AS (SELECT 1) UPDATE t SET x = 1",
            "VALUES (1)",
            "BEGIN",
            "CREATE TABLE t (x)",
            "ATTACH DATABASE 'file:x?branch=y' AS y",
            "PRAGMA user_version = 3",
            "PRAGMA page_size(8192)",
            "PRAGMA ltx_branch = 'feature'",
            "PRAGMA optimize",
            "PRAGMA incremental_vacuum",
            "PRAGMA",
            "SELECT ltx_create_branch('f', 'main')",
            "select LTX_DEPLOY_BRANCH('f', 'main')",
            "SELECT \"ltx_delete_branch\"('f')",
            "SELECT 'unterminated",
            "SELECT 1 /* unterminated",
            "\"SELECT\" 1",
            "ANALYZE",
            "VACUUM",
            "REPLACE INTO t VALUES (1)",
        ] {
            assert!(!is_read_only(sql), "{sql:?} should be a write");
        }
    }

    #[test]
    fn names_with_multibyte_characters_do_not_panic() {
        assert!(is_read_only("SELECT aéé(1)"));
        assert!(is_read_only("SELECT \"ltxé\"(1)"));
        assert!(!is_read_only("SELECT ltx_é(1)"));
    }
}
