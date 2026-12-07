use std::path::PathBuf;
use std::process::Command;
use uatu::cluster::{Cluster, ProcessSpec};
use uatu::vfs::Vfs;

fn prepare_net_overlay_goroot(base_goroot: &std::path::Path, dest: &std::path::Path) {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let overlay_src = repo_root.join("go/netoverlay/net_fake.go");
    let _ = std::fs::remove_dir_all(dest);
    std::fs::create_dir_all(dest.join("src/net")).unwrap();

    // Symlink top-level entries of GOROOT except `src`.
    for entry in std::fs::read_dir(base_goroot).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "src" {
            continue;
        }
        std::os::unix::fs::symlink(entry.path(), dest.join(&name)).unwrap();
    }
    // Symlink `src/*` except `net`.
    for entry in std::fs::read_dir(base_goroot.join("src")).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "net" {
            continue;
        }
        std::os::unix::fs::symlink(entry.path(), dest.join("src").join(&name)).unwrap();
    }
    // Symlink `src/net/*` except `net_fake.go`, which points to uatu's overlay.
    for entry in std::fs::read_dir(base_goroot.join("src/net")).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        let target = if name == "net_fake.go" {
            overlay_src.clone()
        } else {
            entry.path()
        };
        std::os::unix::fs::symlink(target, dest.join("src/net").join(&name)).unwrap();
    }
}

fn build_go_wasm_with_overlay(
    dir: &std::path::Path,
    goroot_overlay: &std::path::Path,
    out: &std::path::Path,
) {
    let go_bin = goroot_overlay.join("bin/go");
    let status = Command::new(&go_bin)
        .current_dir(dir)
        .env("GOROOT", goroot_overlay)
        .env("GOTOOLCHAIN", "local")
        .env("GOOS", "wasip1")
        .env("GOARCH", "wasm")
        .args(["build", "-ldflags=-s -w", "-o", out.to_str().unwrap(), "."])
        .status()
        .expect("go build");
    assert!(status.success(), "go build failed in {}", dir.display());
}

#[test]
fn two_go_wasm_processes_communicate_over_virtual_http() {
    let tmp = std::env::temp_dir().join(format!("uatu-cluster-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let srv_dir = tmp.join("srv");
    let cli_dir = tmp.join("cli");
    std::fs::create_dir_all(&srv_dir).unwrap();
    std::fs::create_dir_all(&cli_dir).unwrap();

    std::fs::write(
        srv_dir.join("go.mod"),
        "module example.com/srv\n\ngo 1.27.0\n",
    )
    .unwrap();
    std::fs::write(
        srv_dir.join("main.go"),
        r#"package main

import (
	"fmt"
	"net/http"
	"os"
)

func main() {
	tok, err := os.ReadFile("/etc/secret/token")
	if err != nil {
		panic(err)
	}
	http.HandleFunc("/hello", func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("X-Token") != string(tok) {
			http.Error(w, "unauthorized", http.StatusUnauthorized)
			return
		}
		fmt.Fprintf(w, "hi-from-%s", os.Getenv("SERVER_NAME"))
	})
	if err := http.ListenAndServe("10.96.0.1:8080", nil); err != nil {
		panic(err)
	}
}
"#,
    )
    .unwrap();

    std::fs::write(
        cli_dir.join("go.mod"),
        "module example.com/cli\n\ngo 1.27.0\n",
    )
    .unwrap();
    std::fs::write(
        cli_dir.join("main.go"),
        r#"package main

import (
	"fmt"
	"io"
	"net/http"
	"os"
	"time"
)

func main() {
	tok, err := os.ReadFile("/var/run/token")
	if err != nil {
		panic(err)
	}
	client := &http.Client{Timeout: 5 * time.Second}
	for i := 0; i < 50; i++ {
		req, _ := http.NewRequest("GET", "http://10.96.0.1:8080/hello", nil)
		req.Header.Set("X-Token", string(tok))
		resp, err := client.Do(req)
		if err != nil {
			fmt.Fprintf(os.Stderr, "try %d: %v\n", i, err)
			time.Sleep(5 * time.Millisecond)
			continue
		}
		body, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		fmt.Printf("status=%d body=%s\n", resp.StatusCode, string(body))
		return
	}
	os.Exit(1)
}
"#,
    )
    .unwrap();

    let base_goroot = PathBuf::from(
        String::from_utf8(
            Command::new("go")
                .current_dir(&srv_dir)
                .args(["env", "GOROOT"])
                .output()
                .expect("go env GOROOT")
                .stdout,
        )
        .unwrap()
        .trim(),
    );
    let goroot_overlay = tmp.join("goroot");
    prepare_net_overlay_goroot(&base_goroot, &goroot_overlay);

    let srv_wasm = tmp.join("srv.wasm");
    let cli_wasm = tmp.join("cli.wasm");
    build_go_wasm_with_overlay(&srv_dir, &goroot_overlay, &srv_wasm);
    build_go_wasm_with_overlay(&cli_dir, &goroot_overlay, &cli_wasm);

    let engine = Cluster::new_engine().unwrap();
    let srv_mod = Cluster::compile_file(&engine, &srv_wasm).unwrap();
    let cli_mod = Cluster::compile_file(&engine, &cli_wasm).unwrap();

    let run_once = |seed: u64| -> (Option<i32>, String, String, u64) {
        let mut cluster = Cluster::new(engine.clone(), seed);
        let mut srv_vfs = Vfs::new();
        srv_vfs.write_file("/etc/secret/token", b"s3cr3t".to_vec());
        let mut cli_vfs = Vfs::new();
        cli_vfs.write_file("/var/run/token", b"s3cr3t".to_vec());

        cluster
            .spawn(ProcessSpec {
                name: "server".to_string(),
                module: srv_mod.clone(),
                args: vec!["server".to_string()],
                env: vec![("SERVER_NAME".to_string(), "k8s-sim".to_string())],
                vfs: srv_vfs,
            })
            .unwrap();
        cluster
            .spawn(ProcessSpec {
                name: "client".to_string(),
                module: cli_mod.clone(),
                args: vec!["client".to_string()],
                env: vec![],
                vfs: cli_vfs,
            })
            .unwrap();

        cluster.run_until(2000, |c| {
            c.proc_exit("client").is_some()
                || c.proc_trap("client").is_some()
                || c.proc_trap("server").is_some()
        });
        assert_eq!(
            cluster.proc_trap("server"),
            None,
            "server stderr: {}",
            cluster.proc_stderr("server")
        );
        assert_eq!(
            cluster.proc_trap("client"),
            None,
            "client stderr: {}",
            cluster.proc_stderr("client")
        );
        if cluster.proc_exit("client") != Some(0) {
            eprintln!(
                "SERVER exit={:?} stdout={} stderr={}",
                cluster.proc_exit("server"),
                cluster.proc_stdout("server"),
                cluster.proc_stderr("server")
            );
        }
        (
            cluster.proc_exit("client"),
            cluster.proc_stdout("client"),
            cluster.proc_stderr("client"),
            cluster.now_ns(),
        )
    };

    let (exit1, out1, err1, t1) = run_once(42);
    assert_eq!(exit1, Some(0), "client failed: out={out1} err={err1}");
    assert_eq!(out1.trim(), "status=200 body=hi-from-k8s-sim");

    // Same seed must replay identically, including virtual clock.
    let (exit2, out2, _, t2) = run_once(42);
    assert_eq!(exit2, exit1);
    assert_eq!(out2, out1);
    assert_eq!(t2, t1);

    let _ = std::fs::remove_dir_all(&tmp);
}
