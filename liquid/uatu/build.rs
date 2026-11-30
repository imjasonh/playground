use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let module_dir = manifest_dir.join("..");
    let wasm_path = out_dir.join("liquid-guest.wasm");

    println!("cargo:rerun-if-changed=guest");
    println!("cargo:rerun-if-changed=../internal/sim");
    println!("cargo:rerun-if-changed=../go.mod");
    println!("cargo:rerun-if-changed=../go.sum");

    let status = Command::new("go")
        .current_dir(&module_dir)
        .args(["build", "-trimpath", "-o"])
        .arg(&wasm_path)
        .arg("./uatu/guest")
        .env("GOOS", "wasip1")
        .env("GOARCH", "wasm")
        .env("CGO_ENABLED", "0")
        .status()
        .expect("failed to run go; the liquid uatu guest needs Go on PATH");
    assert!(status.success(), "go build of the liquid uatu guest failed");

    println!("cargo:rustc-env=LIQUID_GUEST_WASM={}", wasm_path.display());
}
