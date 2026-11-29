use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let guest_manifest = manifest_dir.join("guest/Cargo.toml");
    let guest_target_dir = out_dir.join("guest-target");

    println!("cargo:rerun-if-changed=guest/Cargo.toml");
    println!("cargo:rerun-if-changed=guest/src/lib.rs");
    println!("cargo:rerun-if-changed=src/abi.rs");
    println!("cargo:rerun-if-changed=src/targets/git_server/protocol.rs");
    println!("cargo:rerun-if-changed=../git-server/src");
    println!("cargo:rerun-if-changed=../git-server/Cargo.toml");

    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let status = Command::new(cargo)
        .arg("build")
        .arg("--manifest-path")
        .arg(&guest_manifest)
        .arg("--target")
        .arg("wasm32-unknown-unknown")
        .arg("--release")
        .arg("--target-dir")
        .arg(&guest_target_dir)
        // Avoid inheriting host-specific flags (e.g. clippy or sanitizer flags)
        // into the wasm32 guest build.
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("RUSTFLAGS")
        .status()
        .expect("failed to invoke cargo for omniscience-guest wasm build");

    assert!(
        status.success(),
        "omniscience-guest wasm32-unknown-unknown build failed"
    );

    let wasm_path = guest_target_dir.join("wasm32-unknown-unknown/release/omniscience_guest.wasm");
    assert!(
        wasm_path.exists(),
        "expected guest wasm at {}",
        wasm_path.display()
    );
    println!(
        "cargo:rustc-env=OMNISCIENCE_GUEST_WASM={}",
        wasm_path.display()
    );
}
