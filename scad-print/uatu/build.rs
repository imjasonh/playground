//! Builds the guest with `guest/build.sh` and passes its path to `main.rs`.

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    for path in ["guest", "../public/lib", "../src/slant.js"] {
        println!("cargo:rerun-if-changed={path}");
    }

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let status = Command::new("bash")
        .arg("guest/build.sh")
        .arg(&out_dir)
        .status()
        .expect("bash runs guest/build.sh");
    assert!(status.success(), "guest/build.sh failed");

    let guest = out_dir.join("guest.wasm");
    println!("cargo:rustc-env=SCAD_PRINT_GUEST_WASM={}", guest.display());
}
