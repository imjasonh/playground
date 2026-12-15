//! [`RangeCache`] over a directory of the Origin Private File System.

use crate::browser::fetch::describe;
use crate::browser::tier2::RangeCache;
use crate::store::BoxFuture;
use crate::store::StoreError;
use js_sys::Reflect;
use js_sys::Uint8Array;
use wasm_bindgen::JsCast;
use wasm_bindgen::JsValue;
use wasm_bindgen_futures::JsFuture;
use web_sys::File;
use web_sys::FileSystemDirectoryHandle;
use web_sys::FileSystemFileHandle;
use web_sys::FileSystemGetDirectoryOptions;
use web_sys::FileSystemGetFileOptions;
use web_sys::FileSystemWritableFileStream;
use web_sys::StorageManager;

/// One OPFS directory used as a flat blob namespace. Every tab of the origin
/// sees the same files.
#[derive(Debug, Clone)]
pub struct OpfsRangeCache {
    dir: FileSystemDirectoryHandle,
}

impl OpfsRangeCache {
    /// Opens or creates the directory `name` at the OPFS root.
    pub async fn open(name: &str) -> Result<Self, StoreError> {
        let navigator = Reflect::get(&js_sys::global(), &JsValue::from_str("navigator"))
            .map_err(|e| error("navigator", &e))?;
        let storage = Reflect::get(&navigator, &JsValue::from_str("storage"))
            .map_err(|e| error("navigator.storage", &e))?;
        if storage.is_undefined() {
            return Err(StoreError::Permanent(
                "navigator.storage is unavailable; OPFS needs a secure context".to_string(),
            ));
        }
        let storage: StorageManager = storage.unchecked_into();
        let root: FileSystemDirectoryHandle = await_value("getDirectory", storage.get_directory())
            .await?
            .unchecked_into();
        let options = FileSystemGetDirectoryOptions::new();
        options.set_create(true);
        let dir = await_value(
            "getDirectoryHandle",
            root.get_directory_handle_with_options(name, &options),
        )
        .await?
        .unchecked_into();
        Ok(Self { dir })
    }

    async fn file_handle(
        &self,
        name: &str,
        create: bool,
    ) -> Result<Option<FileSystemFileHandle>, StoreError> {
        let options = FileSystemGetFileOptions::new();
        options.set_create(create);
        match JsFuture::from(self.dir.get_file_handle_with_options(name, &options)).await {
            Ok(handle) => Ok(Some(handle.unchecked_into())),
            Err(e) if is_not_found(&e) => Ok(None),
            Err(e) => Err(error("getFileHandle", &e)),
        }
    }

    async fn read_blob(&self, name: &str) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(handle) = self.file_handle(name, false).await? else {
            return Ok(None);
        };
        let file: File = match JsFuture::from(handle.get_file()).await {
            Ok(file) => file.unchecked_into(),
            Err(e) if is_not_found(&e) => return Ok(None),
            Err(e) => return Err(error("getFile", &e)),
        };
        let buffer = await_value("File.arrayBuffer", file.array_buffer()).await?;
        Ok(Some(Uint8Array::new(&buffer).to_vec()))
    }

    async fn write_blob(&self, name: &str, bytes: &[u8]) -> Result<(), StoreError> {
        let handle = self
            .file_handle(name, true)
            .await?
            .ok_or_else(|| StoreError::Transient(format!("OPFS file {name} vanished")))?;
        let stream: FileSystemWritableFileStream =
            await_value("createWritable", handle.create_writable())
                .await?
                .unchecked_into();
        let written = stream
            .write_with_u8_array(bytes)
            .map_err(|e| error("write", &e))?;
        if let Err(e) = JsFuture::from(written).await {
            // Dropping the swap file leaves the old contents in place.
            drop(JsFuture::from(stream.abort()).await);
            return Err(error("write", &e));
        }
        // close() is what swaps the new contents in.
        await_value("close", stream.close()).await.map(drop)
    }

    async fn remove_blob(&self, name: &str) -> Result<(), StoreError> {
        match JsFuture::from(self.dir.remove_entry(name)).await {
            Err(e) if !is_not_found(&e) => Err(error("removeEntry", &e)),
            _ => Ok(()),
        }
    }

    async fn list_blobs(&self) -> Result<Vec<(String, u64)>, StoreError> {
        let entries = self.dir.values();
        let mut out = Vec::new();
        loop {
            let step = entries.next().map_err(|e| error("values", &e))?;
            let step: js_sys::IteratorNext = await_value("values", step).await?.unchecked_into();
            if step.done() {
                return Ok(out);
            }
            let Ok(handle) = step.value().dyn_into::<FileSystemFileHandle>() else {
                continue;
            };
            match JsFuture::from(handle.get_file()).await {
                Ok(file) => out.push((handle.name(), file.unchecked_into::<File>().size() as u64)),
                Err(e) if is_not_found(&e) => {}
                Err(e) => return Err(error("getFile", &e)),
            }
        }
    }
}

impl RangeCache for OpfsRangeCache {
    fn read<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<Option<Vec<u8>>, StoreError>> {
        Box::pin(self.read_blob(name))
    }

    fn write<'a>(
        &'a self,
        name: &'a str,
        bytes: &'a [u8],
    ) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(self.write_blob(name, bytes))
    }

    fn remove<'a>(&'a self, name: &'a str) -> BoxFuture<'a, Result<(), StoreError>> {
        Box::pin(self.remove_blob(name))
    }

    fn list(&self) -> BoxFuture<'_, Result<Vec<(String, u64)>, StoreError>> {
        Box::pin(self.list_blobs())
    }
}

async fn await_value(op: &str, promise: js_sys::Promise) -> Result<JsValue, StoreError> {
    JsFuture::from(promise).await.map_err(|e| error(op, &e))
}

/// Returns whether `err` is a `DOMException` named `NotFoundError`, which OPFS
/// throws for a missing entry, including one another tab just removed.
fn is_not_found(err: &JsValue) -> bool {
    Reflect::get(err, &JsValue::from_str("name"))
        .ok()
        .and_then(|name| name.as_string())
        .is_some_and(|name| name == "NotFoundError")
}

/// OPFS failures, such as `QuotaExceededError`, are local: retrying the object
/// store wouldn't help, and [`Tier2Store`](crate::browser::tier2::Tier2Store)
/// falls back to the object store when a cache call fails.
fn error(op: &str, err: &JsValue) -> StoreError {
    StoreError::Permanent(format!("OPFS {op}: {}", describe(err)))
}
