//! Deterministic in-memory virtual filesystem for WASI preview1 guests.
//!
//! All state lives in [`BTreeMap`]s inside [`WasiState`], so iteration order
//! is deterministic and [`crate::vm::VmSnapshot`] captures and restores the
//! entire filesystem automatically.

use std::collections::BTreeMap;

pub(crate) const ERRNO_SUCCESS: i32 = 0;
pub(crate) const ERRNO_BADF: i32 = 8;
pub(crate) const ERRNO_EXIST: i32 = 20;
pub(crate) const ERRNO_INVAL: i32 = 28;
pub(crate) const ERRNO_ISDIR: i32 = 31;
pub(crate) const ERRNO_NOENT: i32 = 44;
pub(crate) const ERRNO_NOTDIR: i32 = 54;
pub(crate) const ERRNO_NOTEMPTY: i32 = 55;

pub(crate) const FILETYPE_DIRECTORY: u8 = 3;
pub(crate) const FILETYPE_REGULAR_FILE: u8 = 4;

pub(crate) const OFLAGS_CREAT: u32 = 1 << 0;
pub(crate) const OFLAGS_DIRECTORY: u32 = 1 << 1;
pub(crate) const OFLAGS_EXCL: u32 = 1 << 2;
pub(crate) const OFLAGS_TRUNC: u32 = 1 << 3;

pub(crate) const FDFLAGS_APPEND: u32 = 1 << 0;

pub(crate) const WHENCE_SET: u8 = 0;
pub(crate) const WHENCE_CUR: u8 = 1;
pub(crate) const WHENCE_END: u8 = 2;

/// Preopened root directory descriptor (`/`).
pub(crate) const ROOT_PREOPEN_FD: i32 = 3;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum VfsNode {
    Dir { mtime_ns: u64 },
    File { data: Vec<u8>, mtime_ns: u64 },
}

impl VfsNode {
    pub(crate) fn filetype(&self) -> u8 {
        match self {
            VfsNode::Dir { .. } => FILETYPE_DIRECTORY,
            VfsNode::File { .. } => FILETYPE_REGULAR_FILE,
        }
    }

    pub(crate) fn size(&self) -> u64 {
        match self {
            VfsNode::Dir { .. } => 0,
            VfsNode::File { data, .. } => data.len() as u64,
        }
    }

    pub(crate) fn mtime_ns(&self) -> u64 {
        match self {
            VfsNode::Dir { mtime_ns } | VfsNode::File { mtime_ns, .. } => *mtime_ns,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OpenFd {
    pub path: String,
    pub pos: u64,
    pub is_dir: bool,
    pub append: bool,
    pub preopen: bool,
}

/// Deterministic in-memory filesystem rooted at `/`.
#[derive(Debug, Clone)]
pub struct Vfs {
    nodes: BTreeMap<String, VfsNode>,
    open_fds: BTreeMap<i32, OpenFd>,
}

impl Default for Vfs {
    fn default() -> Self {
        Self::new()
    }
}

impl Vfs {
    /// Creates an empty filesystem with `/` and `/tmp`.
    pub fn new() -> Self {
        let mut nodes = BTreeMap::new();
        nodes.insert("/".to_string(), VfsNode::Dir { mtime_ns: 0 });
        nodes.insert("/tmp".to_string(), VfsNode::Dir { mtime_ns: 0 });
        let mut open_fds = BTreeMap::new();
        open_fds.insert(
            ROOT_PREOPEN_FD,
            OpenFd {
                path: "/".to_string(),
                pos: 0,
                is_dir: true,
                append: false,
                preopen: true,
            },
        );
        Self { nodes, open_fds }
    }

    /// Inserts a regular file at `path`, creating parent directories as needed.
    pub fn write_file(&mut self, path: &str, data: impl Into<Vec<u8>>) {
        let norm = normalize_path("/", path);
        self.ensure_parents(&norm, 0);
        self.nodes.insert(
            norm,
            VfsNode::File {
                data: data.into(),
                mtime_ns: 0,
            },
        );
    }

    /// Reads a regular file at `path`, if present.
    pub fn read_file(&self, path: &str) -> Option<&[u8]> {
        let norm = normalize_path("/", path);
        match self.nodes.get(&norm) {
            Some(VfsNode::File { data, .. }) => Some(data.as_slice()),
            _ => None,
        }
    }

    fn ensure_parents(&mut self, path: &str, now_ns: u64) {
        let mut cur = String::new();
        for seg in path.split('/').filter(|s| !s.is_empty()) {
            let next = format!("{cur}/{seg}");
            if next == path {
                break;
            }
            self.nodes
                .entry(next.clone())
                .or_insert(VfsNode::Dir { mtime_ns: now_ns });
            cur = next;
        }
    }

    pub(crate) fn get_fd(&self, fd: i32) -> Option<&OpenFd> {
        self.open_fds.get(&fd)
    }

    pub(crate) fn get_fd_mut(&mut self, fd: i32) -> Option<&mut OpenFd> {
        self.open_fds.get_mut(&fd)
    }

    pub(crate) fn resolve(&self, dirfd: i32, rel: &str) -> Result<String, i32> {
        let base = self.open_fds.get(&dirfd).ok_or(ERRNO_BADF)?;
        if !base.is_dir {
            return Err(ERRNO_NOTDIR);
        }
        Ok(normalize_path(&base.path, rel))
    }

    fn alloc_fd(&self) -> i32 {
        let mut fd = ROOT_PREOPEN_FD + 1;
        while self.open_fds.contains_key(&fd) {
            fd += 1;
        }
        fd
    }

    pub(crate) fn open(
        &mut self,
        dirfd: i32,
        rel: &str,
        oflags: u32,
        fdflags: u32,
        now_ns: u64,
    ) -> Result<i32, i32> {
        let path = self.resolve(dirfd, rel)?;
        let exists = self.nodes.contains_key(&path);
        if exists && (oflags & OFLAGS_CREAT != 0) && (oflags & OFLAGS_EXCL != 0) {
            return Err(ERRNO_EXIST);
        }
        if !exists {
            if oflags & OFLAGS_CREAT == 0 {
                return Err(ERRNO_NOENT);
            }
            let parent = parent_path(&path);
            match self.nodes.get(parent) {
                Some(VfsNode::Dir { .. }) => {}
                Some(VfsNode::File { .. }) => return Err(ERRNO_NOTDIR),
                None => return Err(ERRNO_NOENT),
            }
            if oflags & OFLAGS_DIRECTORY != 0 {
                return Err(ERRNO_INVAL);
            }
            self.nodes.insert(
                path.clone(),
                VfsNode::File {
                    data: Vec::new(),
                    mtime_ns: now_ns,
                },
            );
        }
        let node = self.nodes.get_mut(&path).ok_or(ERRNO_NOENT)?;
        let is_dir = matches!(node, VfsNode::Dir { .. });
        if (oflags & OFLAGS_DIRECTORY != 0) && !is_dir {
            return Err(ERRNO_NOTDIR);
        }
        if oflags & OFLAGS_TRUNC != 0 {
            if is_dir {
                return Err(ERRNO_ISDIR);
            }
            if let VfsNode::File { data, mtime_ns } = node {
                data.clear();
                *mtime_ns = now_ns;
            }
        }
        let fd = self.alloc_fd();
        self.open_fds.insert(
            fd,
            OpenFd {
                path,
                pos: 0,
                is_dir,
                append: fdflags & FDFLAGS_APPEND != 0,
                preopen: false,
            },
        );
        Ok(fd)
    }

    pub(crate) fn close(&mut self, fd: i32) -> i32 {
        if fd == ROOT_PREOPEN_FD {
            return ERRNO_SUCCESS;
        }
        if self.open_fds.remove(&fd).is_some() {
            ERRNO_SUCCESS
        } else {
            ERRNO_BADF
        }
    }

    pub(crate) fn stat_fd(&self, fd: i32) -> Result<&VfsNode, i32> {
        let open = self.open_fds.get(&fd).ok_or(ERRNO_BADF)?;
        self.nodes.get(&open.path).ok_or(ERRNO_NOENT)
    }

    pub(crate) fn stat_path(&self, dirfd: i32, rel: &str) -> Result<&VfsNode, i32> {
        let path = self.resolve(dirfd, rel)?;
        self.nodes.get(&path).ok_or(ERRNO_NOENT)
    }

    pub(crate) fn read_at(&self, fd: i32, offset: u64, dst: &mut [u8]) -> Result<usize, i32> {
        let open = self.open_fds.get(&fd).ok_or(ERRNO_BADF)?;
        if open.is_dir {
            return Err(ERRNO_ISDIR);
        }
        let Some(VfsNode::File { data, .. }) = self.nodes.get(&open.path) else {
            return Err(ERRNO_NOENT);
        };
        let off = usize::try_from(offset).unwrap_or(data.len());
        if off >= data.len() {
            return Ok(0);
        }
        let n = (data.len() - off).min(dst.len());
        dst[..n].copy_from_slice(&data[off..off + n]);
        Ok(n)
    }

    pub(crate) fn write_at(
        &mut self,
        fd: i32,
        offset: u64,
        src: &[u8],
        now_ns: u64,
    ) -> Result<usize, i32> {
        let open = self.open_fds.get(&fd).ok_or(ERRNO_BADF)?;
        if open.is_dir {
            return Err(ERRNO_ISDIR);
        }
        let path = open.path.clone();
        let Some(VfsNode::File { data, mtime_ns }) = self.nodes.get_mut(&path) else {
            return Err(ERRNO_NOENT);
        };
        let off = usize::try_from(offset).map_err(|_| ERRNO_INVAL)?;
        let end = off.checked_add(src.len()).ok_or(ERRNO_INVAL)?;
        if end > data.len() {
            data.resize(end, 0);
        }
        data[off..end].copy_from_slice(src);
        *mtime_ns = now_ns;
        Ok(src.len())
    }

    pub(crate) fn seek(&mut self, fd: i32, delta: i64, whence: u8) -> Result<u64, i32> {
        let open = self.open_fds.get(&fd).ok_or(ERRNO_BADF)?;
        if open.is_dir {
            return Err(ERRNO_ISDIR);
        }
        let size = self.nodes.get(&open.path).map(VfsNode::size).unwrap_or(0);
        let base: i128 = match whence {
            WHENCE_SET => 0,
            WHENCE_CUR => open.pos as i128,
            WHENCE_END => size as i128,
            _ => return Err(ERRNO_INVAL),
        };
        let next = base + delta as i128;
        if next < 0 {
            return Err(ERRNO_INVAL);
        }
        let next_u64 = u64::try_from(next).map_err(|_| ERRNO_INVAL)?;
        self.open_fds.get_mut(&fd).unwrap().pos = next_u64;
        Ok(next_u64)
    }

    pub(crate) fn set_size(&mut self, fd: i32, size: u64, now_ns: u64) -> i32 {
        let Some(open) = self.open_fds.get(&fd) else {
            return ERRNO_BADF;
        };
        if open.is_dir {
            return ERRNO_ISDIR;
        }
        let path = open.path.clone();
        let Some(VfsNode::File { data, mtime_ns }) = self.nodes.get_mut(&path) else {
            return ERRNO_NOENT;
        };
        let Ok(sz) = usize::try_from(size) else {
            return ERRNO_INVAL;
        };
        data.resize(sz, 0);
        *mtime_ns = now_ns;
        ERRNO_SUCCESS
    }

    pub(crate) fn set_mtime_fd(&mut self, fd: i32, mtime_ns: u64) -> i32 {
        let Some(open) = self.open_fds.get(&fd) else {
            return ERRNO_BADF;
        };
        let path = open.path.clone();
        match self.nodes.get_mut(&path) {
            Some(VfsNode::Dir { mtime_ns: m }) | Some(VfsNode::File { mtime_ns: m, .. }) => {
                *m = mtime_ns;
                ERRNO_SUCCESS
            }
            None => ERRNO_NOENT,
        }
    }

    pub(crate) fn set_mtime_path(&mut self, dirfd: i32, rel: &str, mtime_ns: u64) -> i32 {
        let path = match self.resolve(dirfd, rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        match self.nodes.get_mut(&path) {
            Some(VfsNode::Dir { mtime_ns: m }) | Some(VfsNode::File { mtime_ns: m, .. }) => {
                *m = mtime_ns;
                ERRNO_SUCCESS
            }
            None => ERRNO_NOENT,
        }
    }

    pub(crate) fn mkdir(&mut self, dirfd: i32, rel: &str, now_ns: u64) -> i32 {
        let path = match self.resolve(dirfd, rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        if self.nodes.contains_key(&path) {
            return ERRNO_EXIST;
        }
        let parent = parent_path(&path);
        match self.nodes.get(parent) {
            Some(VfsNode::Dir { .. }) => {}
            Some(VfsNode::File { .. }) => return ERRNO_NOTDIR,
            None => return ERRNO_NOENT,
        }
        self.nodes.insert(path, VfsNode::Dir { mtime_ns: now_ns });
        ERRNO_SUCCESS
    }

    pub(crate) fn unlink_file(&mut self, dirfd: i32, rel: &str) -> i32 {
        let path = match self.resolve(dirfd, rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        match self.nodes.get(&path) {
            None => ERRNO_NOENT,
            Some(VfsNode::Dir { .. }) => ERRNO_ISDIR,
            Some(VfsNode::File { .. }) => {
                self.nodes.remove(&path);
                ERRNO_SUCCESS
            }
        }
    }

    pub(crate) fn rmdir(&mut self, dirfd: i32, rel: &str) -> i32 {
        let path = match self.resolve(dirfd, rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        if path == "/" {
            return ERRNO_INVAL;
        }
        match self.nodes.get(&path) {
            None => return ERRNO_NOENT,
            Some(VfsNode::File { .. }) => return ERRNO_NOTDIR,
            Some(VfsNode::Dir { .. }) => {}
        }
        let prefix = format!("{path}/");
        if self.nodes.keys().any(|k| k.starts_with(&prefix)) {
            return ERRNO_NOTEMPTY;
        }
        self.nodes.remove(&path);
        ERRNO_SUCCESS
    }

    pub(crate) fn rename(&mut self, old_fd: i32, old_rel: &str, new_fd: i32, new_rel: &str) -> i32 {
        let old_path = match self.resolve(old_fd, old_rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        let new_path = match self.resolve(new_fd, new_rel) {
            Ok(p) => p,
            Err(e) => return e,
        };
        if !self.nodes.contains_key(&old_path) {
            return ERRNO_NOENT;
        }
        let new_parent = parent_path(&new_path);
        if !matches!(self.nodes.get(new_parent), Some(VfsNode::Dir { .. })) {
            return ERRNO_NOENT;
        }
        if old_path == new_path {
            return ERRNO_SUCCESS;
        }
        let node = self.nodes.remove(&old_path).unwrap();
        let is_dir = matches!(node, VfsNode::Dir { .. });
        self.nodes.insert(new_path.clone(), node);
        if is_dir {
            let old_prefix = format!("{old_path}/");
            let children: Vec<(String, VfsNode)> = self
                .nodes
                .keys()
                .filter(|k| k.starts_with(&old_prefix))
                .cloned()
                .collect::<Vec<_>>()
                .into_iter()
                .filter_map(|k| self.nodes.remove(&k).map(|v| (k, v)))
                .collect();
            for (k, v) in children {
                let suffix = &k[old_path.len()..];
                self.nodes.insert(format!("{new_path}{suffix}"), v);
            }
        }
        ERRNO_SUCCESS
    }

    /// Lists direct children of directory `fd` as `(name, filetype)`.
    pub(crate) fn list_dir(&self, fd: i32) -> Result<Vec<(String, u8)>, i32> {
        let open = self.open_fds.get(&fd).ok_or(ERRNO_BADF)?;
        if !open.is_dir {
            return Err(ERRNO_NOTDIR);
        }
        let dir = &open.path;
        let prefix = if dir == "/" {
            "/".to_string()
        } else {
            format!("{dir}/")
        };
        let mut entries = Vec::new();
        for (k, v) in &self.nodes {
            if let Some(rest) = k.strip_prefix(&prefix) {
                if !rest.is_empty() && !rest.contains('/') {
                    entries.push((rest.to_string(), v.filetype()));
                }
            }
        }
        Ok(entries)
    }
}

pub(crate) fn normalize_path(base: &str, rel: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    if !rel.starts_with('/') {
        for seg in base.split('/').filter(|s| !s.is_empty()) {
            parts.push(seg);
        }
    }
    for seg in rel.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    if parts.is_empty() {
        "/".to_string()
    } else {
        format!("/{}", parts.join("/"))
    }
}

fn parent_path(path: &str) -> &str {
    if path == "/" {
        return "/";
    }
    match path.rfind('/') {
        Some(0) | None => "/",
        Some(idx) => &path[..idx],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vfs_basic_file_and_dir_ops() {
        let mut vfs = Vfs::new();
        vfs.write_file("/var/run/secrets/token", b"secret-tok".to_vec());
        assert_eq!(
            vfs.read_file("/var/run/secrets/token"),
            Some(&b"secret-tok"[..])
        );

        let fd = vfs
            .open(ROOT_PREOPEN_FD, "var/run/secrets/token", 0, 0, 100)
            .unwrap();
        let mut buf = [0u8; 32];
        let n = vfs.read_at(fd, 0, &mut buf).unwrap();
        assert_eq!(&buf[..n], b"secret-tok");
        assert_eq!(vfs.close(fd), ERRNO_SUCCESS);

        assert_eq!(vfs.mkdir(ROOT_PREOPEN_FD, "work", 200), ERRNO_SUCCESS);
        let wfd = vfs
            .open(
                ROOT_PREOPEN_FD,
                "work/a.txt",
                OFLAGS_CREAT | OFLAGS_TRUNC,
                0,
                200,
            )
            .unwrap();
        assert_eq!(vfs.write_at(wfd, 0, b"hello", 200).unwrap(), 5);
        assert_eq!(vfs.close(wfd), ERRNO_SUCCESS);
        assert_eq!(
            vfs.rename(ROOT_PREOPEN_FD, "work/a.txt", ROOT_PREOPEN_FD, "work/b.txt"),
            ERRNO_SUCCESS
        );
        assert_eq!(vfs.read_file("/work/b.txt"), Some(&b"hello"[..]));
        assert_eq!(
            vfs.unlink_file(ROOT_PREOPEN_FD, "work/b.txt"),
            ERRNO_SUCCESS
        );
        assert_eq!(vfs.rmdir(ROOT_PREOPEN_FD, "work"), ERRNO_SUCCESS);
    }
}
