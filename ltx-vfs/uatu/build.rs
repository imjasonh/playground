use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let guest_manifest = manifest_dir.join("guest/Cargo.toml");
    let guest_target_dir = out_dir.join("guest-target");

    println!("cargo:rerun-if-changed=guest/Cargo.toml");
    println!("cargo:rerun-if-changed=guest/Cargo.lock");
    println!("cargo:rerun-if-changed=guest/src/lib.rs");
    println!("cargo:rerun-if-changed=guest/.cargo/config.toml");
    println!("cargo:rerun-if-changed=src/protocol.rs");
    println!("cargo:rerun-if-changed=../../uatu/src/abi.rs");
    println!("cargo:rerun-if-changed=../src");
    println!("cargo:rerun-if-changed=../c-shim");
    println!("cargo:rerun-if-changed=../Cargo.toml");
    println!("cargo:rerun-if-changed=../Cargo.lock");

    let guest_dir = manifest_dir.join("guest");
    let status = Command::new("cargo")
        .current_dir(&guest_dir)
        .arg("build")
        .arg("--locked")
        .arg("--manifest-path")
        .arg(&guest_manifest)
        .arg("--target")
        .arg("wasm32-unknown-unknown")
        .arg("--release")
        .arg("--target-dir")
        .arg(&guest_target_dir)
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("RUSTFLAGS")
        .status()
        .expect("failed to invoke cargo for ltx-vfs uatu guest wasm build");

    assert!(
        status.success(),
        "ltx-vfs uatu guest wasm32-unknown-unknown build failed"
    );

    let wasm_path = guest_target_dir.join("wasm32-unknown-unknown/release/ltx_vfs_uatu_guest.wasm");
    assert!(
        wasm_path.exists(),
        "expected guest wasm at {}",
        wasm_path.display()
    );
    println!("cargo:rustc-env=LTX_VFS_GUEST_WASM={}", wasm_path.display());
}
