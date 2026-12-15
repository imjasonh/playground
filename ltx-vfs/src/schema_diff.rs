//! Normalized `sqlite_schema` parser, 3-way schema differ (`base` vs `target`
//! vs `source`), conflict detector, and Category A / Category B DDL planner.

use serde::Deserialize;
use serde::Serialize;
use std::collections::BTreeMap;
use std::collections::BTreeSet;

/// One row from `sqlite_schema` (`table`, `index`, `view`, `trigger`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SchemaObject {
    pub object_type: String,
    pub name: String,
    pub tbl_name: String,
    pub sql: String,
}

/// Output row of `ltx_deploy_diff(source, target)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeployDiffRow {
    pub seq: usize,
    pub change_type: String,
    pub object_type: String,
    pub object_name: String,
    pub ddl_sql: String,
    pub requires_table_copy: bool,
    pub conflict_reason: Option<String>,
}

/// Shadow-table online migration specification for a Category B table change.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowTablePlan {
    pub table_name: String,
    pub shadow_name: String,
    pub create_shadow_sql: String,
    /// Shared column names present in both `target` and `source` (plus `(new_col, default_expr)`
    /// for columns added with defaults alongside a Category B rewrite).
    pub shared_columns: Vec<String>,
    /// Columns in `source` that are `NOT NULL` without a `DEFAULT` and absent from `target`.
    pub added_not_null_no_default: Vec<String>,
    /// `CHECK (...)` expressions newly added in `source` (for pre-flight validation).
    pub check_clauses: Vec<String>,
    /// Existing columns whose `NOT NULL` flag changed from `false` to `true`.
    pub newly_not_null_existing: Vec<String>,
}

/// Complete execution plan produced by [`plan_3way_schema_deploy`].
#[derive(Debug, Clone)]
pub struct DeployPlan {
    pub rows: Vec<DeployDiffRow>,
    pub direct_pre_ddl: Vec<String>,
    pub shadow_tables: Vec<ShadowTablePlan>,
    pub direct_post_ddl: Vec<String>,
    pub added_unique_indexes: Vec<UniqueIndexCheck>,
}

/// Pre-flight check descriptor for a newly added `UNIQUE` index on an existing table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniqueIndexCheck {
    pub index_name: String,
    pub table_name: String,
    pub columns: Vec<String>,
    /// The `WHERE` expression of a partial index.
    pub predicate: Option<String>,
}

impl DeployPlan {
    pub fn has_conflicts(&self) -> bool {
        self.rows.iter().any(|r| r.conflict_reason.is_some())
    }

    pub fn first_conflict(&self) -> Option<String> {
        self.rows.iter().find_map(|r| {
            r.conflict_reason
                .as_ref()
                .map(|reason| format!("{} {}: {}", r.object_type, r.object_name, reason))
        })
    }

    pub fn is_noop(&self) -> bool {
        self.rows.is_empty()
    }
}

/// Quotes an SQL identifier safely with doubled `"` escapes.
pub fn quote_ident(ident: &str) -> String {
    format!("\"{}\"", ident.replace('"', "\"\""))
}

/// Strips SQL comments and collapses whitespace outside string literals so
/// semantically identical DDL compares equal regardless of formatting.
pub fn normalize_sql(sql: &str) -> String {
    let bytes = sql.as_bytes();
    let mut out = String::with_capacity(sql.len());
    let mut i = 0usize;
    let mut prev_space = true;

    while i < bytes.len() {
        let b = bytes[i];
        // Line comment `-- ...`
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment `/* ... */`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        // Single-quoted literal `'...'`
        if b == b'\'' {
            out.push('\'');
            i += 1;
            while i < bytes.len() {
                let c = bytes[i] as char;
                out.push(c);
                i += 1;
                if c == '\'' {
                    if i < bytes.len() && bytes[i] == b'\'' {
                        out.push('\'');
                        i += 1;
                    } else {
                        break;
                    }
                }
            }
            prev_space = false;
            continue;
        }
        // Double-quoted or bracketed identifier: unquote simple ASCII identifiers for canonical comparison.
        if b == b'"' || b == b'`' || b == b'[' {
            let close = if b == b'[' { b']' } else { b };
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != close {
                end += 1;
            }
            let inner = &sql[start..end];
            if inner
                .bytes()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == b'_')
                && !inner.is_empty()
            {
                out.push_str(&inner.to_ascii_lowercase());
            } else {
                out.push('"');
                out.push_str(inner);
                out.push('"');
            }
            i = (end + 1).min(bytes.len());
            prev_space = false;
            continue;
        }
        if b.is_ascii_whitespace() {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
            i += 1;
            continue;
        }
        if matches!(b, b'(' | b')' | b',') {
            if out.ends_with(' ') {
                out.pop();
            }
            out.push(b as char);
            prev_space = true;
            i += 1;
            continue;
        }
        out.push((b as char).to_ascii_lowercase());
        prev_space = false;
        i += 1;
    }
    let trimmed = out.trim().trim_end_matches(';').trim();
    trimmed.to_string()
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedColumn {
    name: String,
    norm_name: String,
    norm_type: String,
    norm_constraints: String,
    not_null: bool,
    default_expr: Option<String>,
    constant_default: bool,
    primary_key: bool,
    unique: bool,
    has_check: bool,
    has_fk: bool,
    generated: bool,
    raw_def: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedTable {
    name: String,
    columns: Vec<ParsedColumn>,
    table_constraints_norm: Vec<String>,
    check_clauses: Vec<String>,
    raw_body: String,
    tail_options_norm: String,
}

fn split_top_level_commas(body: &str) -> Vec<String> {
    let mut items = Vec::new();
    let bytes = body.as_bytes();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' | b'"' | b'`' => {
                let quote = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == quote {
                        if i + 1 < bytes.len() && bytes[i + 1] == quote {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                continue;
            }
            b'(' => depth += 1,
            b')' => depth = (depth - 1).max(0),
            b',' if depth == 0 => {
                let piece = body[start..i].trim();
                if !piece.is_empty() {
                    items.push(piece.to_string());
                }
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let last = body[start..].trim();
    if !last.is_empty() {
        items.push(last.to_string());
    }
    items
}

fn unquote_ident_head(s: &str) -> Option<(String, &str)> {
    let s = s.trim_start();
    if s.is_empty() {
        return None;
    }
    let first = s.as_bytes()[0];
    if first == b'"' || first == b'`' || first == b'[' {
        let close = if first == b'[' { b']' } else { first };
        let bytes = s.as_bytes();
        let mut i = 1usize;
        let mut out = Vec::new();
        while i < bytes.len() {
            if bytes[i] == close {
                if i + 1 < bytes.len() && bytes[i + 1] == close && close != b']' {
                    out.push(close);
                    i += 2;
                    continue;
                }
                let name = String::from_utf8(out).expect("dropping ASCII quotes keeps UTF-8");
                return Some((name, &s[i + 1..]));
            }
            out.push(bytes[i]);
            i += 1;
        }
        None
    } else {
        let end = s
            .find(|c: char| c.is_ascii_whitespace() || matches!(c, '(' | ')' | ','))
            .unwrap_or(s.len());
        if end == 0 {
            None
        } else {
            Some((s[..end].to_string(), &s[end..]))
        }
    }
}

fn is_table_constraint_item(item: &str) -> bool {
    let Some((first_tok, rest)) = unquote_ident_head(item) else {
        return false;
    };
    let up = first_tok.to_ascii_uppercase();
    match up.as_str() {
        "CONSTRAINT" | "CHECK" | "FOREIGN" => true,
        "PRIMARY" => rest.trim_start().to_ascii_uppercase().starts_with("KEY"),
        "UNIQUE" => rest.trim_start().starts_with('('),
        _ => false,
    }
}

fn extract_check_expr(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let up = text.to_ascii_uppercase();
    let mut search_from = 0usize;
    while let Some(rel) = up[search_from..].find("CHECK") {
        let pos = search_from + rel;
        let before_ok = pos == 0 || !up.as_bytes()[pos - 1].is_ascii_alphanumeric();
        let after = &text[pos + 5..];
        if before_ok {
            let trimmed = after.trim_start();
            if trimmed.starts_with('(') {
                let bytes = trimmed.as_bytes();
                let mut depth = 0i32;
                let mut i = 0usize;
                while i < bytes.len() {
                    match bytes[i] {
                        b'\'' | b'"' => {
                            let q = bytes[i];
                            i += 1;
                            while i < bytes.len() && bytes[i] != q {
                                i += 1;
                            }
                        }
                        b'(' => depth += 1,
                        b')' => {
                            depth -= 1;
                            if depth == 0 {
                                out.push(trimmed[1..i].trim().to_string());
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
        }
        search_from = pos + 5;
    }
    out
}

fn extract_default_expr(rest: &str) -> Option<(String, bool)> {
    let up = rest.to_ascii_uppercase();
    let mut search = 0usize;
    while let Some(rel) = up[search..].find("DEFAULT") {
        let pos = search + rel;
        let before_ok = pos == 0 || up.as_bytes()[pos - 1].is_ascii_whitespace();
        let after_idx = pos + 7;
        let after_ok = after_idx < up.len()
            && (up.as_bytes()[after_idx].is_ascii_whitespace() || up.as_bytes()[after_idx] == b'(');
        if before_ok && after_ok {
            let tail = rest[after_idx..].trim_start();
            if tail.is_empty() {
                return None;
            }
            if tail.starts_with('\'') {
                let bytes = tail.as_bytes();
                let mut i = 1usize;
                while i < bytes.len() {
                    if bytes[i] == b'\'' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
                            i += 2;
                            continue;
                        }
                        let lit = tail[..=i].to_string();
                        return Some((lit, true));
                    }
                    i += 1;
                }
            } else if tail.starts_with('(') {
                let bytes = tail.as_bytes();
                let mut depth = 0i32;
                let mut i = 0usize;
                while i < bytes.len() {
                    if bytes[i] == b'(' {
                        depth += 1;
                    } else if bytes[i] == b')' {
                        depth -= 1;
                        if depth == 0 {
                            let expr = tail[..=i].to_string();
                            return Some((expr, false));
                        }
                    }
                    i += 1;
                }
            } else {
                let end = tail
                    .find(|c: char| c.is_ascii_whitespace())
                    .unwrap_or(tail.len());
                let tok = tail[..end].to_string();
                let tok_up = tok.to_ascii_uppercase();
                let is_const = tok_up == "NULL"
                    || tok_up == "TRUE"
                    || tok_up == "FALSE"
                    || tok.parse::<f64>().is_ok();
                return Some((tok, is_const));
            }
        }
        search = pos + 7;
    }
    None
}

const CONSTRAINT_KEYWORDS: &[&str] = &[
    "CONSTRAINT",
    "PRIMARY",
    "NOT",
    "NULL",
    "UNIQUE",
    "CHECK",
    "DEFAULT",
    "COLLATE",
    "REFERENCES",
    "GENERATED",
    "AS",
];

fn parse_column_def(item: &str) -> Option<ParsedColumn> {
    let (name, rest) = unquote_ident_head(item)?;
    let rest_trim = rest.trim();

    // Collect type tokens until the first column-constraint keyword.
    let mut type_end = rest_trim.len();
    let mut scan = 0usize;
    let bytes = rest_trim.as_bytes();
    while scan < bytes.len() {
        while scan < bytes.len() && bytes[scan].is_ascii_whitespace() {
            scan += 1;
        }
        if scan >= bytes.len() {
            break;
        }
        if bytes[scan] == b'(' {
            while scan < bytes.len() && bytes[scan] != b')' {
                scan += 1;
            }
            scan = (scan + 1).min(bytes.len());
            continue;
        }
        let tok_start = scan;
        while scan < bytes.len() && !bytes[scan].is_ascii_whitespace() && bytes[scan] != b'(' {
            scan += 1;
        }
        let tok_up = rest_trim[tok_start..scan].to_ascii_uppercase();
        if CONSTRAINT_KEYWORDS.contains(&tok_up.as_str()) {
            type_end = tok_start;
            break;
        }
    }

    let raw_type = rest_trim[..type_end].trim().to_string();
    let constraints_part = rest_trim[type_end..].trim();
    let norm_constraints = normalize_sql(constraints_part);
    let up_constraints = norm_constraints.to_ascii_uppercase();

    let not_null = up_constraints.contains("NOT NULL");
    let primary_key = up_constraints.contains("PRIMARY KEY");
    let unique = up_constraints.contains("UNIQUE");
    let has_check = up_constraints.contains("CHECK(") || up_constraints.contains("CHECK (");
    let has_fk = up_constraints.contains("REFERENCES ");
    let generated = up_constraints.starts_with("AS(") || up_constraints.contains(" AS(");
    let (default_expr, constant_default) = match extract_default_expr(constraints_part) {
        Some((e, c)) => (Some(e), c),
        None => (None, false),
    };

    Some(ParsedColumn {
        norm_name: name.to_ascii_lowercase(),
        name,
        norm_type: normalize_sql(&raw_type),
        norm_constraints,
        not_null,
        default_expr,
        constant_default,
        primary_key,
        unique,
        has_check,
        has_fk,
        generated,
        raw_def: item.trim().to_string(),
    })
}

fn parse_create_table(table_name: &str, sql: &str) -> Option<ParsedTable> {
    let open = sql.find('(')?;
    let close = sql.rfind(')')?;
    if close <= open {
        return None;
    }
    let raw_body = sql[open + 1..close].to_string();
    let tail_options_norm = normalize_sql(&sql[close + 1..]);
    let items = split_top_level_commas(&raw_body);

    let mut columns = Vec::new();
    let mut table_constraints_norm = Vec::new();
    let mut check_clauses = Vec::new();

    for item in items {
        for chk in extract_check_expr(&item) {
            check_clauses.push(chk);
        }
        if is_table_constraint_item(&item) {
            table_constraints_norm.push(normalize_sql(&item));
        } else if let Some(col) = parse_column_def(&item) {
            columns.push(col);
        }
    }
    table_constraints_norm.sort();

    Some(ParsedTable {
        name: table_name.to_string(),
        columns,
        table_constraints_norm,
        check_clauses,
        raw_body,
        tail_options_norm,
    })
}

/// Rewrites `CREATE TABLE <orig> (...)` into `CREATE TABLE "<new_name>" (...)`.
pub fn rewrite_create_table_name(sql: &str, new_name: &str) -> Result<String, String> {
    let open = sql
        .find('(')
        .ok_or_else(|| format!("CREATE TABLE missing '(' in: {sql}"))?;
    Ok(format!(
        "CREATE TABLE {} {}",
        quote_ident(new_name),
        &sql[open..]
    ))
}

fn parse_unique_index(index_name: &str, tbl_name: &str, sql: &str) -> Option<UniqueIndexCheck> {
    let norm = normalize_sql(sql);
    if !norm.starts_with("create unique index ") {
        return None;
    }
    let open = sql.find('(')?;
    let close = matching_paren(sql, open)?;
    let cols_body = &sql[open + 1..close];
    let tail = sql[close + 1..].trim().trim_end_matches(';');
    let predicate = tail
        .get(..5)
        .filter(|kw| kw.eq_ignore_ascii_case("WHERE"))
        .map(|_| tail[5..].trim().to_string());
    let mut cols = Vec::new();
    for part in split_top_level_commas(cols_body) {
        if let Some((col_name, _)) = unquote_ident_head(&part) {
            cols.push(col_name);
        }
    }
    if cols.is_empty() {
        return None;
    }
    Some(UniqueIndexCheck {
        index_name: index_name.to_string(),
        table_name: tbl_name.to_string(),
        columns: cols,
        predicate,
    })
}

/// Returns the index of the `)` that closes the `(` at `open`, skipping quoted text.
fn matching_paren(s: &str, open: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = open;
    while i < bytes.len() {
        match bytes[i] {
            q @ (b'\'' | b'"' | b'`' | b'[') => {
                let close = if q == b'[' { b']' } else { q };
                i += bytes[i + 1..].iter().position(|&b| b == close)? + 1;
            }
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Replaces the identifier `from` with `to` in normalized SQL, outside string literals.
fn rename_ident(norm: &str, from: &str, to: &str) -> String {
    let is_word = |c: char| c == '_' || c.is_alphanumeric();
    let mut out = String::with_capacity(norm.len());
    let mut rest = norm;
    while let Some(c) = rest.chars().next() {
        let len = match c {
            '\'' | '"' => rest[1..].find(c).map_or(rest.len(), |i| i + 2),
            c if is_word(c) => rest.find(|c| !is_word(c)).unwrap_or(rest.len()),
            c => c.len_utf8(),
        };
        let token = &rest[..len];
        out.push_str(if c != '\'' && token == from {
            to
        } else {
            token
        });
        rest = &rest[len..];
    }
    out
}

/// Returns the column that `src` renames when renaming it in `tgt` gives `src` with nothing
/// else changed. `RENAME COLUMN` also rewrites the constraints that name the column.
fn renamed_column<'a>(
    tgt: &'a ParsedTable,
    src: &'a ParsedTable,
) -> Option<(&'a ParsedColumn, &'a ParsedColumn)> {
    if tgt.columns.len() != src.columns.len() {
        return None;
    }
    let pairs = || tgt.columns.iter().zip(&src.columns);
    let mut renamed = pairs().filter(|(t, s)| t.norm_name != s.norm_name);
    let (old, new) = renamed.next()?;
    if renamed.next().is_some() {
        return None;
    }
    let from = normalize_sql(&quote_ident(&old.name));
    let to = normalize_sql(&quote_ident(&new.name));
    let rename = |norm: &str| rename_ident(norm, &from, &to);
    let mut table_constraints: Vec<String> = tgt
        .table_constraints_norm
        .iter()
        .map(|c| rename(c))
        .collect();
    table_constraints.sort();
    let unchanged = pairs().all(|(t, s)| {
        t.norm_type == s.norm_type && rename(&t.norm_constraints) == s.norm_constraints
    }) && table_constraints == src.table_constraints_norm
        && rename(&tgt.tail_options_norm) == src.tail_options_norm;
    unchanged.then_some((old, new))
}

enum TableAlterStrategy {
    DirectAlter(Vec<String>),
    ShadowCopy(ShadowTablePlan),
    /// A statement has no column list, so a copy couldn't keep the rows.
    Unparsable,
}

fn classify_table_alter(
    target_obj: &SchemaObject,
    source_obj: &SchemaObject,
) -> TableAlterStrategy {
    let (Some(tgt), Some(src)) = (
        parse_create_table(&target_obj.name, &target_obj.sql),
        parse_create_table(&source_obj.name, &source_obj.sql),
    ) else {
        return TableAlterStrategy::Unparsable;
    };

    if let Some((old, new)) = renamed_column(&tgt, &src) {
        return TableAlterStrategy::DirectAlter(vec![format!(
            "ALTER TABLE {} RENAME COLUMN {} TO {}",
            quote_ident(&target_obj.name),
            quote_ident(&old.name),
            quote_ident(&new.name)
        )]);
    }

    // Any table-level constraint change (`PRIMARY KEY`, `FOREIGN KEY`, `CHECK`, `UNIQUE`, `WITHOUT ROWID`)
    // requires a Category B shadow-table copy.
    if tgt.table_constraints_norm != src.table_constraints_norm
        || tgt.tail_options_norm != src.tail_options_norm
    {
        return build_shadow_plan(&tgt, &src, source_obj);
    }

    // Check for pure Category A `ALTER TABLE ADD COLUMN`: all target columns preserved identically
    // as a prefix of `src.columns`, and every appended column is compatible with SQLite ADD COLUMN
    // (no PRIMARY KEY, UNIQUE, CHECK, FOREIGN KEY, and either nullable or has a constant default).
    if src.columns.len() > tgt.columns.len() {
        let mut prefix_matches = true;
        for (tc, sc) in tgt.columns.iter().zip(src.columns.iter()) {
            if tc.norm_name != sc.norm_name
                || normalize_sql(&tc.raw_def) != normalize_sql(&sc.raw_def)
            {
                prefix_matches = false;
                break;
            }
        }
        if prefix_matches {
            let appended = &src.columns[tgt.columns.len()..];
            let all_direct_addable = appended.iter().all(|c| {
                !c.primary_key
                    && !c.unique
                    && !c.has_check
                    && !c.has_fk
                    && !c.generated
                    && match &c.default_expr {
                        None => !c.not_null,
                        Some(d) => {
                            c.constant_default && !(c.not_null && d.eq_ignore_ascii_case("NULL"))
                        }
                    }
            });
            if all_direct_addable {
                let stmts = appended
                    .iter()
                    .map(|c| {
                        format!(
                            "ALTER TABLE {} ADD COLUMN {}",
                            quote_ident(&target_obj.name),
                            c.raw_def
                        )
                    })
                    .collect();
                return TableAlterStrategy::DirectAlter(stmts);
            }
        }
    }

    build_shadow_plan(&tgt, &src, source_obj)
}

fn build_shadow_plan(
    tgt: &ParsedTable,
    src: &ParsedTable,
    source_obj: &SchemaObject,
) -> TableAlterStrategy {
    let tgt_by_norm: BTreeMap<&str, &ParsedColumn> = tgt
        .columns
        .iter()
        .map(|c| (c.norm_name.as_str(), c))
        .collect();

    let mut shared_columns = Vec::new();
    let mut added_not_null_no_default = Vec::new();
    let mut newly_not_null_existing = Vec::new();

    for sc in src.columns.iter().filter(|c| !c.generated) {
        if let Some(tc) = tgt_by_norm.get(sc.norm_name.as_str()) {
            shared_columns.push(sc.name.clone());
            if sc.not_null && !tc.not_null {
                newly_not_null_existing.push(tc.name.clone());
            }
        } else if sc.not_null && sc.default_expr.is_none() {
            added_not_null_no_default.push(sc.name.clone());
        }
    }

    let tgt_checks: BTreeSet<String> = tgt.check_clauses.iter().map(|c| normalize_sql(c)).collect();
    let new_checks: Vec<String> = src
        .check_clauses
        .iter()
        .filter(|c| !tgt_checks.contains(&normalize_sql(c)))
        .cloned()
        .collect();

    let shadow_name = format!("_ltx_shadow_{}", tgt.name);
    let create_shadow_sql = rewrite_create_table_name(&source_obj.sql, &shadow_name)
        .unwrap_or_else(|_| source_obj.sql.clone());

    TableAlterStrategy::ShadowCopy(ShadowTablePlan {
        table_name: tgt.name.clone(),
        shadow_name,
        create_shadow_sql,
        shared_columns,
        added_not_null_no_default,
        check_clauses: new_checks,
        newly_not_null_existing,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ObjDelta<'a> {
    Unchanged,
    Created(&'a SchemaObject),
    Altered(&'a SchemaObject),
    Dropped(&'a SchemaObject),
}

fn delta_for<'a>(base: Option<&'a SchemaObject>, branch: Option<&'a SchemaObject>) -> ObjDelta<'a> {
    match (base, branch) {
        (None, None) => ObjDelta::Unchanged,
        (None, Some(obj)) => ObjDelta::Created(obj),
        (Some(b), None) => ObjDelta::Dropped(b),
        (Some(b), Some(obj)) => {
            if b.object_type.eq_ignore_ascii_case(&obj.object_type)
                && normalize_sql(&b.sql) == normalize_sql(&obj.sql)
            {
                ObjDelta::Unchanged
            } else {
                ObjDelta::Altered(obj)
            }
        }
    }
}

fn to_object_map(list: &[SchemaObject]) -> BTreeMap<(String, String), &SchemaObject> {
    list.iter()
        .map(|o| {
            (
                (
                    o.object_type.to_ascii_lowercase(),
                    o.name.to_ascii_lowercase(),
                ),
                o,
            )
        })
        .collect()
}

/// Computes a 3-way schema diff and online Deploy Request plan across
/// `base` (`fork_txid`), `target` (`main`), and `source` (`feature-x`).
pub fn plan_3way_schema_deploy(
    base_objs: &[SchemaObject],
    target_objs: &[SchemaObject],
    source_objs: &[SchemaObject],
) -> DeployPlan {
    let base_map = to_object_map(base_objs);
    let target_map = to_object_map(target_objs);
    let source_map = to_object_map(source_objs);

    let mut all_keys: BTreeSet<(String, String)> = BTreeSet::new();
    all_keys.extend(base_map.keys().cloned());
    all_keys.extend(target_map.keys().cloned());
    all_keys.extend(source_map.keys().cloned());

    // Drop triggers, views, and indexes first, change tables next, and create indexes, views,
    // and triggers last.
    let mut sorted_keys: Vec<(String, String)> = all_keys.into_iter().collect();
    sorted_keys.sort_by_key(|(otype, name)| {
        let rank = match otype.as_str() {
            "table" => 1,
            "index" => 2,
            "view" => 3,
            "trigger" => 4,
            _ => 5,
        };
        (rank, name.clone())
    });

    let mut target_dropped_tables: BTreeSet<String> = BTreeSet::new();
    for (otype, tname) in base_map.keys() {
        if otype == "table" && !target_map.contains_key(&(otype.clone(), tname.clone())) {
            target_dropped_tables.insert(tname.clone());
        }
    }

    let mut rows = Vec::new();
    let mut direct_pre_ddl = Vec::new();
    let mut shadow_tables = Vec::new();
    let mut direct_post_ddl = Vec::new();
    let mut shadowed_table_norms: BTreeSet<String> = BTreeSet::new();
    let mut added_unique_indexes = Vec::new();

    for key in &sorted_keys {
        let b = base_map.get(key).copied();
        let t = target_map.get(key).copied();
        let s = source_map.get(key).copied();

        let d_src = delta_for(b, s);
        let d_tgt = delta_for(b, t);

        if matches!(d_src, ObjDelta::Unchanged) {
            continue;
        }

        // Check 3-way DDL conflicts when both source and target changed the same object.
        if !matches!(d_tgt, ObjDelta::Unchanged) {
            let identical = match (&d_src, &d_tgt) {
                (ObjDelta::Dropped(_), ObjDelta::Dropped(_)) => true,
                (
                    ObjDelta::Created(so) | ObjDelta::Altered(so),
                    ObjDelta::Created(to) | ObjDelta::Altered(to),
                ) => normalize_sql(&so.sql) == normalize_sql(&to.sql),
                _ => false,
            };
            if identical {
                continue;
            }
            let sample = s.or(t).or(b).expect("at least one object exists");
            rows.push(DeployDiffRow {
                seq: rows.len() + 1,
                change_type: "CONFLICT".to_string(),
                object_type: sample.object_type.clone(),
                object_name: sample.name.clone(),
                ddl_sql: s.map(|x| x.sql.clone()).unwrap_or_default(),
                requires_table_copy: false,
                conflict_reason: Some(format!(
                    "divergent DDL modification on {} '{}' between source and target",
                    sample.object_type, sample.name
                )),
            });
            continue;
        }

        // Source modified/created/dropped while target kept base definition.
        match d_src {
            ObjDelta::Unchanged => {}
            ObjDelta::Created(so) => {
                let tbl_norm = so.tbl_name.to_ascii_lowercase();
                if so.object_type != "table" && target_dropped_tables.contains(&tbl_norm) {
                    rows.push(DeployDiffRow {
                        seq: rows.len() + 1,
                        change_type: "CONFLICT".to_string(),
                        object_type: so.object_type.clone(),
                        object_name: so.name.clone(),
                        ddl_sql: so.sql.clone(),
                        requires_table_copy: false,
                        conflict_reason: Some(format!(
                            "referenced table '{}' was dropped on target",
                            so.tbl_name
                        )),
                    });
                    continue;
                }
                if so.object_type == "index" {
                    if let Some(uniq) = parse_unique_index(&so.name, &so.tbl_name, &so.sql) {
                        if target_map.contains_key(&("table".to_string(), tbl_norm)) {
                            added_unique_indexes.push(uniq);
                        }
                    }
                }
                if so.object_type == "table" {
                    direct_pre_ddl.push(so.sql.clone());
                } else {
                    direct_post_ddl.push(so.sql.clone());
                }
                rows.push(DeployDiffRow {
                    seq: rows.len() + 1,
                    change_type: "CREATE".to_string(),
                    object_type: so.object_type.clone(),
                    object_name: so.name.clone(),
                    ddl_sql: so.sql.clone(),
                    requires_table_copy: false,
                    conflict_reason: None,
                });
            }
            ObjDelta::Dropped(bo) => {
                // Target may have added an index or trigger on a table that source drops.
                if bo.object_type == "table" {
                    let dropped_norm = bo.name.to_ascii_lowercase();
                    let target_added_dep = target_objs.iter().any(|to| {
                        to.object_type != "table"
                            && to.tbl_name.to_ascii_lowercase() == dropped_norm
                            && !base_map.contains_key(&(
                                to.object_type.to_ascii_lowercase(),
                                to.name.to_ascii_lowercase(),
                            ))
                    });
                    if target_added_dep {
                        rows.push(DeployDiffRow {
                            seq: rows.len() + 1,
                            change_type: "CONFLICT".to_string(),
                            object_type: bo.object_type.clone(),
                            object_name: bo.name.clone(),
                            ddl_sql: format!("DROP TABLE {}", quote_ident(&bo.name)),
                            requires_table_copy: false,
                            conflict_reason: Some(format!(
                                "target created dependent objects on table '{}' dropped by source",
                                bo.name
                            )),
                        });
                        continue;
                    }
                }
                let drop_kw = bo.object_type.to_ascii_uppercase();
                let ddl = format!("DROP {drop_kw} IF EXISTS {}", quote_ident(&bo.name));
                direct_pre_ddl.push(ddl.clone());
                rows.push(DeployDiffRow {
                    seq: rows.len() + 1,
                    change_type: "DROP".to_string(),
                    object_type: bo.object_type.clone(),
                    object_name: bo.name.clone(),
                    ddl_sql: ddl,
                    requires_table_copy: false,
                    conflict_reason: None,
                });
            }
            ObjDelta::Altered(so) => {
                let to = t.expect("target has base object when d_tgt is Unchanged");
                if so.object_type == "table" {
                    match classify_table_alter(to, so) {
                        TableAlterStrategy::DirectAlter(stmts) => {
                            let joined = stmts.join("; ");
                            for st in stmts {
                                direct_pre_ddl.push(st);
                            }
                            rows.push(DeployDiffRow {
                                seq: rows.len() + 1,
                                change_type: "ALTER".to_string(),
                                object_type: "table".to_string(),
                                object_name: so.name.clone(),
                                ddl_sql: joined,
                                requires_table_copy: false,
                                conflict_reason: None,
                            });
                        }
                        TableAlterStrategy::ShadowCopy(plan) => {
                            shadowed_table_norms.insert(so.name.to_ascii_lowercase());
                            rows.push(DeployDiffRow {
                                seq: rows.len() + 1,
                                change_type: "ALTER_SHADOW".to_string(),
                                object_type: "table".to_string(),
                                object_name: so.name.clone(),
                                ddl_sql: so.sql.clone(),
                                requires_table_copy: true,
                                conflict_reason: None,
                            });
                            shadow_tables.push(plan);
                        }
                        TableAlterStrategy::Unparsable => rows.push(DeployDiffRow {
                            seq: rows.len() + 1,
                            change_type: "CONFLICT".to_string(),
                            object_type: "table".to_string(),
                            object_name: so.name.clone(),
                            ddl_sql: so.sql.clone(),
                            requires_table_copy: false,
                            conflict_reason: Some(format!(
                                "can't find the columns of table '{}' to copy its rows",
                                so.name
                            )),
                        }),
                    }
                } else {
                    let drop_kw = so.object_type.to_ascii_uppercase();
                    let drop_sql = format!("DROP {drop_kw} IF EXISTS {}", quote_ident(&so.name));
                    if so.object_type == "index" {
                        if let Some(uniq) = parse_unique_index(&so.name, &so.tbl_name, &so.sql) {
                            added_unique_indexes.push(uniq);
                        }
                    }
                    direct_pre_ddl.push(drop_sql.clone());
                    direct_post_ddl.push(so.sql.clone());
                    rows.push(DeployDiffRow {
                        seq: rows.len() + 1,
                        change_type: "REPLACE".to_string(),
                        object_type: so.object_type.clone(),
                        object_name: so.name.clone(),
                        ddl_sql: format!("{drop_sql}; {}", so.sql),
                        requires_table_copy: false,
                        conflict_reason: None,
                    });
                }
            }
        }
    }

    // The cutover's `DROP TABLE` removes every index and trigger on a shadowed table, changed
    // or not, so `direct_post_ddl` re-creates them.
    if !shadowed_table_norms.is_empty() {
        let already_post: BTreeSet<String> =
            direct_post_ddl.iter().map(|s| normalize_sql(s)).collect();
        for so in source_objs {
            let key = (
                so.object_type.to_ascii_lowercase(),
                so.name.to_ascii_lowercase(),
            );
            let dropped_on_target = base_map.contains_key(&key) && !target_map.contains_key(&key);
            if matches!(so.object_type.as_str(), "index" | "trigger")
                && shadowed_table_norms.contains(&so.tbl_name.to_ascii_lowercase())
                && !dropped_on_target
                && !already_post.contains(&normalize_sql(&so.sql))
            {
                direct_post_ddl.push(so.sql.clone());
            }
        }
        // Target may have added its own index or trigger since the fork.
        for to in target_objs {
            let key = (
                to.object_type.to_ascii_lowercase(),
                to.name.to_ascii_lowercase(),
            );
            if matches!(to.object_type.as_str(), "index" | "trigger")
                && shadowed_table_norms.contains(&to.tbl_name.to_ascii_lowercase())
                && !base_map.contains_key(&key)
                && !already_post.contains(&normalize_sql(&to.sql))
            {
                direct_post_ddl.push(to.sql.clone());
            }
        }
    }

    DeployPlan {
        rows,
        direct_pre_ddl,
        shadow_tables,
        direct_post_ddl,
        added_unique_indexes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tbl(name: &str, sql: &str) -> SchemaObject {
        SchemaObject {
            object_type: "table".into(),
            name: name.into(),
            tbl_name: name.into(),
            sql: sql.into(),
        }
    }

    fn idx(name: &str, tbl_name: &str, sql: &str) -> SchemaObject {
        SchemaObject {
            object_type: "index".into(),
            name: name.into(),
            tbl_name: tbl_name.into(),
            sql: sql.into(),
        }
    }

    #[test]
    fn category_a_add_column_rename_and_index_vs_category_b_shadow_copy() {
        let base = vec![tbl(
            "orders",
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER, note TEXT)",
        )];
        let mut target = base.clone();
        target.push(idx(
            "idx_target_amount",
            "orders",
            "CREATE INDEX idx_target_amount ON orders(amount)",
        ));

        // Case 1: Category A nullable/default ADD COLUMN.
        let src_add = vec![tbl(
            "orders",
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER, note TEXT, status TEXT NOT NULL DEFAULT 'open')",
        )];
        let plan_a = plan_3way_schema_deploy(&base, &target, &src_add);
        assert!(!plan_a.has_conflicts());
        assert_eq!(plan_a.rows.len(), 1);
        assert!(!plan_a.rows[0].requires_table_copy);
        assert!(plan_a.rows[0].ddl_sql.contains("ADD COLUMN"));

        // Case 2: Category A RENAME COLUMN.
        let src_rename = vec![tbl(
            "orders",
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER, memo TEXT)",
        )];
        let plan_ren = plan_3way_schema_deploy(&base, &target, &src_rename);
        assert!(!plan_ren.has_conflicts());
        assert!(!plan_ren.rows[0].requires_table_copy);
        assert!(plan_ren.rows[0].ddl_sql.contains("RENAME COLUMN"));

        // DROP COLUMN with a new CHECK needs a shadow copy, and target's own index survives it.
        let src_cat_b = vec![tbl(
            "orders",
            "CREATE TABLE orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL CHECK (amount >= 0))",
        )];
        let plan_b = plan_3way_schema_deploy(&base, &target, &src_cat_b);
        assert!(!plan_b.has_conflicts());
        assert!(plan_b.rows[0].requires_table_copy);
        assert_eq!(plan_b.shadow_tables.len(), 1);
        assert_eq!(plan_b.shadow_tables[0].shared_columns, vec!["id", "amount"]);
        assert_eq!(plan_b.shadow_tables[0].check_clauses, vec!["amount >= 0"]);
        assert!(plan_b
            .direct_post_ddl
            .iter()
            .any(|s| s.contains("idx_target_amount")));
    }

    #[test]
    fn shadow_copy_keeps_an_index_that_target_dropped() {
        let base = vec![
            tbl("t", "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER)"),
            idx("t_a", "t", "CREATE INDEX t_a ON t(a)"),
        ];
        let target = vec![base[0].clone()];
        let source = vec![
            tbl(
                "t",
                "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER CHECK (a > 0))",
            ),
            base[1].clone(),
        ];
        let plan = plan_3way_schema_deploy(&base, &target, &source);
        assert!(!plan.has_conflicts());
        assert_eq!(plan.shadow_tables.len(), 1);
        assert!(!plan.direct_post_ddl.iter().any(|s| s.contains("t_a")));
    }

    #[test]
    fn three_way_conflict_detected_on_divergent_alter() {
        let base = vec![tbl(
            "users",
            "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT)",
        )];
        let target = vec![tbl(
            "users",
            "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT, role TEXT)",
        )];
        let source = vec![tbl(
            "users",
            "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT, email TEXT)",
        )];

        let plan = plan_3way_schema_deploy(&base, &target, &source);
        assert!(plan.has_conflicts());
        assert!(plan.first_conflict().unwrap().contains("divergent DDL"));
    }

    #[test]
    fn altering_a_table_without_a_column_list_is_a_conflict() {
        let base = vec![tbl("stat", "CREATE VIRTUAL TABLE stat USING dbstat")];
        let source = vec![tbl("stat", "CREATE VIRTUAL TABLE stat USING dbstat(main)")];
        let plan = plan_3way_schema_deploy(&base, &base, &source);
        assert!(plan.shadow_tables.is_empty());
        assert!(plan.first_conflict().unwrap().contains("stat"));
    }
}
