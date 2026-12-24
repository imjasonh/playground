//! A directory of failing recipes.
//!
//! `explore --db DIR` replays every recipe in the directory before it
//! explores, so a failure found once is checked on every later run, and it
//! saves each new finding there. `uatu exec` does the same with `UATU_DB`
//! for the recipes that carry its program's name in `argv`. A recipe's file
//! name is the property it failed and a hash of the recipe, so saving the
//! same failure twice writes one file. A recipe that carries its `choices`
//! replays without its seed and forks, so the hash leaves them out, and
//! runs from different seeds that shrink to the same choices share a file.

use crate::rng::{fnv, FNV_OFFSET};
use crate::sim::ReplayRecipe;
use std::path::{Path, PathBuf};

/// Writes `recipe` to `dir`, which is created if missing, and returns the
/// file's path.
pub fn save(dir: &Path, property: &str, recipe: &ReplayRecipe) -> Result<PathBuf, String> {
    let json = serde_json::to_string_pretty(recipe).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let name: String = property
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let mut key = recipe.clone();
    if key.choices.is_some() {
        key.root_seed = 0;
        key.branch_path.clear();
    }
    let key = serde_json::to_string_pretty(&key).map_err(|e| e.to_string())?;
    let file = format!("{name}-{:016x}.json", fnv(FNV_OFFSET, key.as_bytes()));
    let path = dir.join(&file);
    // `load` fails on a recipe it can't parse, so write the whole file
    // before it gets its `.json` name.
    let tmp = dir.join(format!(".{file}.{}.tmp", std::process::id()));
    std::fs::write(&tmp, json).map_err(|e| format!("write {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, &path).map_err(|e| format!("rename to {}: {e}", path.display()))?;
    Ok(path)
}

/// Reads every `.json` recipe in `dir`, sorted by file name. A missing
/// directory holds no recipes.
pub fn load(dir: &Path) -> Result<Vec<(PathBuf, ReplayRecipe)>, String> {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("read {}: {e}", dir.display())),
    };
    let mut paths: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|p| {
            let raw =
                std::fs::read_to_string(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
            let recipe =
                serde_json::from_str(&raw).map_err(|e| format!("parse {}: {e}", p.display()))?;
            Ok((p, recipe))
        })
        .collect()
}
