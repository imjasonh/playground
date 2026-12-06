mod pgsim;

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

/// Everything the real-`k8s.io/apiserver` simulator tests share: one PKI, the
/// `k8ssim`, `ateapisim`, unmodified `atecontroller`, and (optionally)
/// unmodified `ci-substrate/cmd/pool` Wasm modules, and the helpers that boot
/// them into a `Cluster`.
struct SimEnv {
    engine: wasmtime::Engine,
    k8ssim_mod: wasmtime::Module,
    ateapisim_mod: wasmtime::Module,
    atectrl_mod: wasmtime::Module,
    pool_mod: Option<wasmtime::Module>,
    ca_pem: Vec<u8>,
    srv_crt: Vec<u8>,
    srv_key: Vec<u8>,
    cli_bundle: Vec<u8>,
    tmp: PathBuf,
}

/// Builds a Go Wasm binary into `wasm_path` and compiles/caches a Wasmtime
/// `.cwasm` at `cwasm_path`. Uses Go's build cache on every invocation and
/// only recompiles `.cwasm` when the `.wasm` bytes actually change, so cached
/// modules are never stale after edits.
fn build_and_cache_module(
    engine: &wasmtime::Engine,
    goroot_overlay: &std::path::Path,
    dir: &std::path::Path,
    extra_args: &[&str],
    pkg: &str,
    cache_dir: &std::path::Path,
    stem: &str,
) -> wasmtime::Module {
    let go_bin = goroot_overlay.join("bin/go");
    let wasm_path = cache_dir.join(format!("{stem}.wasm"));
    let cwasm_path = cache_dir.join(format!("{stem}.cwasm"));
    let staging = cache_dir.join(format!("{stem}.{}.wasm.tmp", std::process::id()));
    let mut cmd = Command::new(&go_bin);
    cmd.current_dir(dir)
        .env("GOROOT", goroot_overlay)
        .env("GOTOOLCHAIN", "local")
        .env("GOOS", "wasip1")
        .env("GOARCH", "wasm")
        .arg("build")
        .arg("-trimpath")
        .args(extra_args)
        .args(["-ldflags=-s -w", "-o", staging.to_str().unwrap(), pkg]);
    let st = cmd.status().expect("go build");
    assert!(st.success(), "go build {pkg} failed in {}", dir.display());

    let new_bytes = std::fs::read(&staging).unwrap();
    let unchanged = wasm_path.exists()
        && cwasm_path.exists()
        && std::fs::read(&wasm_path).ok().as_deref() == Some(new_bytes.as_slice());
    if unchanged {
        let _ = std::fs::remove_file(&staging);
        unsafe { wasmtime::Module::deserialize_file(engine, &cwasm_path).unwrap() }
    } else {
        std::fs::rename(&staging, &wasm_path).unwrap();
        let m = Cluster::compile_file(engine, &wasm_path).unwrap();
        std::fs::write(&cwasm_path, m.serialize().unwrap()).unwrap();
        m
    }
}

fn setup_sim_env(tag: &str, include_pool: bool) -> SimEnv {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let ci_substrate_dir = repo_root.join("ci-substrate");
    let uatu_go_dir = ci_substrate_dir.join("uatu");
    let k8ssim_dir = uatu_go_dir.join("k8ssim");

    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let mod_cache_path = PathBuf::from(mod_cache.trim());
    let substrate_dir = mod_cache_path.join("go.ate.dev/substrate@v1.0.1");
    let go_systemd_src = mod_cache_path.join("github.com/coreos/go-systemd/v22@v22.7.0");
    let etcd_pkg_src = mod_cache_path.join("go.etcd.io/etcd/client/pkg/v3@v3.7.0");
    if !substrate_dir.exists() || !go_systemd_src.exists() || !etcd_pkg_src.exists() {
        let st = Command::new("go")
            .current_dir(&k8ssim_dir)
            .args(["mod", "download"])
            .status()
            .unwrap();
        assert!(st.success(), "go mod download in k8ssim failed");
    }
    assert!(
        substrate_dir.exists(),
        "expected go.ate.dev/substrate@v1.0.1 at {}",
        substrate_dir.display()
    );

    let tmp = std::env::temp_dir().join(format!("uatu-atectrl-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    std::fs::create_dir_all(&cache_dir).unwrap();

    let base_goroot = String::from_utf8(
        Command::new("go")
            .current_dir(&k8ssim_dir)
            .args(["env", "GOROOT"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let goroot_overlay = cache_dir.join("goroot-overlay");
    prepare_net_overlay_goroot(std::path::Path::new(base_goroot.trim()), &goroot_overlay);

    // Generate shared test PKI once.
    let certs = tmp.join("certs");
    std::fs::create_dir_all(&certs).unwrap();
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    run_ssl(&[
        "genpkey",
        "-algorithm",
        "EC",
        "-pkeyopt",
        "ec_paramgen_curve:P-256",
        "-out",
        "ca.key",
    ]);
    run_ssl(&[
        "req",
        "-x509",
        "-new",
        "-nodes",
        "-key",
        "ca.key",
        "-sha256",
        "-days",
        "3650",
        "-subj",
        "/CN=sim-ca",
        "-out",
        "ca.crt",
    ]);
    std::fs::write(
        certs.join("srv.ext"),
        "subjectAltName=IP:10.96.0.1,IP:10.96.0.2,IP:10.96.0.4,DNS:api.ate-system.svc,DNS:kubernetes.default.svc\nextendedKeyUsage=serverAuth\n",
    )
    .unwrap();
    run_ssl(&[
        "genpkey",
        "-algorithm",
        "EC",
        "-pkeyopt",
        "ec_paramgen_curve:P-256",
        "-out",
        "server.key",
    ]);
    run_ssl(&[
        "req",
        "-new",
        "-key",
        "server.key",
        "-subj",
        "/CN=api.ate-system.svc",
        "-out",
        "server.csr",
    ]);
    run_ssl(&[
        "x509",
        "-req",
        "-in",
        "server.csr",
        "-CA",
        "ca.crt",
        "-CAkey",
        "ca.key",
        "-CAcreateserial",
        "-out",
        "server.crt",
        "-days",
        "3650",
        "-extfile",
        "srv.ext",
    ]);
    std::fs::write(
        certs.join("cli.ext"),
        "subjectAltName=URI:spiffe://cluster.local/ns/ate-system/sa/atecontroller\nextendedKeyUsage=clientAuth\n",
    )
    .unwrap();
    run_ssl(&[
        "genpkey",
        "-algorithm",
        "EC",
        "-pkeyopt",
        "ec_paramgen_curve:P-256",
        "-out",
        "client.key",
    ]);
    run_ssl(&[
        "req",
        "-new",
        "-key",
        "client.key",
        "-subj",
        "/CN=atecontroller",
        "-out",
        "client.csr",
    ]);
    run_ssl(&[
        "x509",
        "-req",
        "-in",
        "client.csr",
        "-CA",
        "ca.crt",
        "-CAkey",
        "ca.key",
        "-CAcreateserial",
        "-out",
        "client.crt",
        "-days",
        "3650",
        "-extfile",
        "cli.ext",
    ]);

    let ca_pem = std::fs::read(certs.join("ca.crt")).unwrap();
    let srv_crt = std::fs::read(certs.join("server.crt")).unwrap();
    let srv_key = std::fs::read(certs.join("server.key")).unwrap();
    let mut cli_bundle = std::fs::read(certs.join("client.crt")).unwrap();
    cli_bundle.push(b'\n');
    cli_bundle.extend_from_slice(&std::fs::read(certs.join("client.key")).unwrap());

    // Prepare stable wasip1 stubs for the 2 Linux-only files in k8s.io/apiserver's
    // transitive deps (go-systemd/v22/journal and etcd/client/pkg/v3/fileutil) via -modfile.
    let stubs_dir = cache_dir.join("wasistubs");
    let go_systemd_dst = stubs_dir.join("go-systemd");
    let etcd_pkg_dst = stubs_dir.join("etcd-client-pkg");
    if !go_systemd_dst.exists() || !etcd_pkg_dst.exists() {
        let _ = std::fs::remove_dir_all(&stubs_dir);
        std::fs::create_dir_all(&stubs_dir).unwrap();
        let cp_mod = |src: &std::path::Path, dst: &std::path::Path| {
            let st = Command::new("cp")
                .args(["-r", src.to_str().unwrap(), dst.to_str().unwrap()])
                .status()
                .unwrap();
            assert!(st.success(), "copying {} failed", src.display());
            let st = Command::new("chmod")
                .args(["-R", "u+w", dst.to_str().unwrap()])
                .status()
                .unwrap();
            assert!(st.success());
        };
        cp_mod(&go_systemd_src, &go_systemd_dst);
        std::fs::write(
            go_systemd_dst.join("journal/journal_unix.go"),
            "package journal\nimport \"errors\"\nfunc Enabled() bool { return false }\nfunc Send(message string, priority Priority, vars map[string]string) error { return errors.New(\"unsupported\") }\n",
        )
        .unwrap();
        cp_mod(&etcd_pkg_src, &etcd_pkg_dst);
        std::fs::write(
            etcd_pkg_dst.join("fileutil/lock_flock.go"),
            "package fileutil\nimport \"os\"\nfunc flockTryLockFile(path string, flag int, perm os.FileMode) (*LockedFile, error) {\n\tf, err := os.OpenFile(path, flag, perm)\n\tif err != nil { return nil, err }\n\treturn &LockedFile{f}, nil\n}\nfunc flockLockFile(path string, flag int, perm os.FileMode) (*LockedFile, error) { return flockTryLockFile(path, flag, perm) }\n",
        )
        .unwrap();
    }
    let wasi_modfile = cache_dir.join("go.wasip1.mod");
    let mut go_mod_txt = std::fs::read_to_string(k8ssim_dir.join("go.mod")).unwrap();
    go_mod_txt.push_str(&format!(
        "\nreplace (\n\tgithub.com/coreos/go-systemd/v22 => {}\n\tgo.etcd.io/etcd/client/pkg/v3 => {}\n)\n",
        go_systemd_dst.display(),
        etcd_pkg_dst.display(),
    ));
    std::fs::write(&wasi_modfile, go_mod_txt).unwrap();
    std::fs::copy(k8ssim_dir.join("go.sum"), cache_dir.join("go.wasip1.sum")).unwrap();

    let engine = Cluster::new_engine().unwrap();

    let modfile_flag = format!("-modfile={}", wasi_modfile.display());
    let k8ssim_mod = build_and_cache_module(
        &engine,
        &goroot_overlay,
        &k8ssim_dir,
        &[modfile_flag.as_str()],
        ".",
        &cache_dir,
        "k8ssim-real",
    );
    let ateapisim_mod = build_and_cache_module(
        &engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/ateapisim",
        &cache_dir,
        "ateapisim",
    );
    let atectrl_mod = build_and_cache_module(
        &engine,
        &goroot_overlay,
        &substrate_dir,
        &[],
        "./cmd/atecontroller",
        &cache_dir,
        "atecontroller",
    );
    let pool_mod = include_pool.then(|| {
        build_and_cache_module(
            &engine,
            &goroot_overlay,
            &ci_substrate_dir,
            &[],
            "./cmd/pool",
            &cache_dir,
            "ci-substrate-pool",
        )
    });

    SimEnv {
        engine,
        k8ssim_mod,
        ateapisim_mod,
        atectrl_mod,
        pool_mod,
        ca_pem,
        srv_crt,
        srv_key,
        cli_bundle,
        tmp,
    }
}

impl SimEnv {
    /// Boots the standalone `ateapisim` process and waits until `ATEAPI_READY`.
    fn spawn_ateapisim(
        &self,
        cluster: &mut Cluster,
        env: Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut vfs = Vfs::new();
        vfs.write_file("/certs/ca.crt", self.ca_pem.clone());
        vfs.write_file("/certs/server.crt", self.srv_crt.clone());
        vfs.write_file("/certs/server.key", self.srv_key.clone());
        cluster
            .spawn(ProcessSpec {
                name: "ateapisim".to_string(),
                module: self.ateapisim_mod.clone(),
                args: vec!["ateapisim".to_string()],
                env,
                vfs,
            })
            .unwrap();
        cluster.run_until(5_000, |c| {
            c.proc_stdout("ateapisim").contains("ATEAPI_READY")
                || c.proc_trap("ateapisim").is_some()
                || c.proc_exit("ateapisim").is_some()
        });
        if cluster.proc_trap("ateapisim").is_some()
            || !cluster.proc_stdout("ateapisim").contains("ATEAPI_READY")
        {
            return Err(format!(
                "ateapisim boot failed: trap={:?} stdout={} stderr={}",
                cluster.proc_trap("ateapisim"),
                cluster.proc_stdout("ateapisim"),
                cluster.proc_stderr("ateapisim"),
            ));
        }
        Ok(())
    }

    /// Boots `k8ssim` and waits until its Kubernetes API (`K8SSIM_READY`) is up.
    fn spawn_k8ssim(
        &self,
        cluster: &mut Cluster,
        env: Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut vfs = Vfs::new();
        vfs.write_file("/certs/ca.crt", self.ca_pem.clone());
        vfs.write_file("/certs/server.crt", self.srv_crt.clone());
        vfs.write_file("/certs/server.key", self.srv_key.clone());
        cluster
            .spawn(ProcessSpec {
                name: "k8ssim".to_string(),
                module: self.k8ssim_mod.clone(),
                args: vec!["k8ssim".to_string()],
                env,
                vfs,
            })
            .unwrap();
        cluster.run_until(5_000, |c| {
            c.proc_stdout("k8ssim").contains("K8SSIM_READY")
                || c.proc_trap("k8ssim").is_some()
                || c.proc_exit("k8ssim").is_some()
        });
        if cluster.proc_trap("k8ssim").is_some()
            || !cluster.proc_stdout("k8ssim").contains("K8SSIM_READY")
        {
            return Err(format!(
                "k8ssim boot failed: trap={:?} stdout={} stderr={}",
                cluster.proc_trap("k8ssim"),
                cluster.proc_stdout("k8ssim"),
                cluster.proc_stderr("k8ssim"),
            ));
        }
        Ok(())
    }

    /// Boots the unmodified `cmd/atecontroller` pointed at `k8ssim` and `ateapisim`.
    fn spawn_atecontroller(&self, cluster: &mut Cluster, log_level: &str) {
        self.spawn_atecontroller_named(cluster, "atecontroller", log_level);
    }

    /// Boots a named unmodified `cmd/atecontroller` instance (for HA / rolling-update tests).
    fn spawn_atecontroller_named(&self, cluster: &mut Cluster, name: &str, log_level: &str) {
        let mut vfs = Vfs::new();
        vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/token",
            b"k8s-sa-token".to_vec(),
        );
        vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
            self.ca_pem.clone(),
        );
        vfs.write_file("/run/ate/ca.crt", self.ca_pem.clone());
        vfs.write_file("/run/ate/client-bundle.pem", self.cli_bundle.clone());
        cluster
            .spawn(ProcessSpec {
                name: name.to_string(),
                module: self.atectrl_mod.clone(),
                args: vec![
                    "atecontroller".to_string(),
                    "--ateapi-conn-spec=passthrough:///10.96.0.2:443".to_string(),
                    "--ateapi-ca-file=/run/ate/ca.crt".to_string(),
                    "--ateapi-client-cert=/run/ate/client-bundle.pem".to_string(),
                    "--ateapi-server-name=api.ate-system.svc".to_string(),
                    "--dns-egress-policy=enforce-in-atunnel".to_string(),
                    format!("--log-level={log_level}"),
                ],
                env: vec![
                    (
                        "KUBERNETES_SERVICE_HOST".to_string(),
                        "10.96.0.1".to_string(),
                    ),
                    ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                    ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                    ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
                    ("OTEL_METRICS_EXPORTER".to_string(), "none".to_string()),
                ],
                vfs,
            })
            .unwrap();
    }

    /// Boots unmodified `ci-substrate/cmd/pool` pointed at `k8ssim` and `ateapisim`.
    fn spawn_pool(&self, cluster: &mut Cluster) {
        let mut vfs = Vfs::new();
        vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/token",
            b"k8s-sa-token".to_vec(),
        );
        vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
            self.ca_pem.clone(),
        );
        vfs.write_file("/run/ate/trust-bundle.pem", self.ca_pem.clone());
        vfs.write_file("/run/ate/token", b"ate-sa-token".to_vec());
        vfs.write_file(
            "/etc/egress.yaml",
            b"rules:\n  - http:\n      hostnames:\n        - cas.ci-substrate.svc.cluster.local\n      ports:\n        all: {}\n"
                .to_vec(),
        );
        cluster
            .spawn(ProcessSpec {
                name: "pool".to_string(),
                module: self.pool_mod.clone().expect("pool_mod not built"),
                args: vec!["pool".to_string()],
                env: vec![
                    (
                        "ATE_ADDR".to_string(),
                        "passthrough:///10.96.0.2:443".to_string(),
                    ),
                    (
                        "ATE_SERVER_NAME".to_string(),
                        "api.ate-system.svc".to_string(),
                    ),
                    (
                        "CAS_ADDR".to_string(),
                        "passthrough:///10.96.0.2:8980".to_string(),
                    ),
                    ("ATESPACE".to_string(), "tenant-a".to_string()),
                    ("TEMPLATE".to_string(), "ci-runner".to_string()),
                    (
                        "EGRESS_POLICY_FILE".to_string(),
                        "/etc/egress.yaml".to_string(),
                    ),
                    ("TENANT_TOKEN".to_string(), "tok-a".to_string()),
                    ("WARM".to_string(), "1".to_string()),
                    ("MAX".to_string(), "4".to_string()),
                    ("IDLE_AFTER".to_string(), "1500ms".to_string()),
                    ("INTERVAL".to_string(), "300ms".to_string()),
                    ("MIN_INTERVAL".to_string(), "50ms".to_string()),
                    (
                        "WORKER_POOL".to_string(),
                        "ate-system/ci-runner".to_string(),
                    ),
                    ("BASE_SLOTS".to_string(), "1".to_string()),
                    ("ACTORS_PER_WORKER".to_string(), "1".to_string()),
                    ("MAX_WORKERS".to_string(), "3".to_string()),
                    (
                        "KUBERNETES_SERVICE_HOST".to_string(),
                        "10.96.0.1".to_string(),
                    ),
                    ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                    ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
                    ("OTEL_METRICS_EXPORTER".to_string(), "none".to_string()),
                ],
                vfs,
            })
            .unwrap();
    }
}

#[test]
#[ignore = "compiles unmodified go.ate.dev/substrate/cmd/atecontroller (~30s)"]
fn unmodified_atecontroller_runs_against_simulated_k8s_in_uatu_cluster() {
    // Smoke + replay-determinism test: runs k8ssim + ateapisim + unmodified
    // atecontroller twice with seed=1 (fault injection off) up to Phase 1
    // convergence and asserts identical virtual clock and simulator output.
    let env = setup_sim_env("smoke", false);
    let run_once = || -> (u64, String, String) {
        let mut cluster = Cluster::new(env.engine.clone(), 1);
        env.spawn_ateapisim(
            &mut cluster,
            vec![
                ("ATEAPISIM_SEED_GHOST".to_string(), "1".to_string()),
                ("ATEAPISIM_PAGE_SIZE".to_string(), "1".to_string()),
            ],
        )
        .unwrap();
        env.spawn_k8ssim(
            &mut cluster,
            vec![
                ("K8SSIM_SCENARIO".to_string(), "chaos".to_string()),
                ("K8SSIM_FAULT_PCT".to_string(), "0".to_string()),
            ],
        )
        .unwrap();
        env.spawn_atecontroller(&mut cluster, "info");

        let steps = cluster.run_until(40_000, |c| {
            c.proc_stdout("k8ssim").contains("CHAOS_PHASE1_CONVERGED")
                || c.proc_stdout("k8ssim").contains("INVARIANT_VIOLATION")
                || c.proc_exit("atecontroller").is_some()
                || c.proc_trap("atecontroller").is_some()
                || c.proc_trap("k8ssim").is_some()
                || c.proc_trap("ateapisim").is_some()
        });

        let k8s_out = cluster.proc_stdout("k8ssim");
        let ate_out = cluster.proc_stdout("ateapisim");
        eprintln!(
            "=== steps={steps} virtual_elapsed_ms={} ===",
            (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000,
        );
        for name in ["k8ssim", "ateapisim", "atecontroller"] {
            eprintln!(
                "{name}: {}",
                cluster.proc_state(name).unwrap().counters_summary()
            );
        }
        let ok = k8s_out.contains("CHAOS_PHASE1_CONVERGED")
            && ate_out.contains("ATEAPI_RPC method=ListWorkers")
            && cluster.proc_trap("k8ssim").is_none()
            && cluster.proc_trap("ateapisim").is_none()
            && cluster.proc_trap("atecontroller").is_none()
            && cluster.proc_exit("atecontroller").is_none();
        if !ok {
            eprintln!("=== k8ssim stdout ===\n{k8s_out}");
            eprintln!("=== k8ssim stderr ===\n{}", cluster.proc_stderr("k8ssim"));
            eprintln!("=== ateapisim stdout ===\n{ate_out}");
            eprintln!(
                "=== ateapisim stderr ===\n{}",
                cluster.proc_stderr("ateapisim")
            );
            eprintln!(
                "=== atecontroller exit={:?} trap={:?} ===\n{}\n{}",
                cluster.proc_exit("atecontroller"),
                cluster.proc_trap("atecontroller"),
                cluster.proc_stdout("atecontroller"),
                cluster.proc_stderr("atecontroller"),
            );
        }
        assert!(
            ok,
            "unmodified atecontroller did not converge against k8ssim + ateapisim"
        );
        (cluster.now_ns(), k8s_out, ate_out)
    };

    let (t1, k1, a1) = run_once();
    let (t2, k2, a2) = run_once();
    assert_eq!(t1, t2, "virtual clock diverged across deterministic replay");
    assert_eq!(k1, k2, "k8ssim stdout diverged across deterministic replay");
    assert_eq!(
        a1, a2,
        "ateapisim stdout diverged across deterministic replay"
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}

#[test]
#[ignore = "compiles unmodified atecontroller from module cache and runs multi-seed chaos fuzzing"]
fn unmodified_atecontroller_chaos_invariants_multi_seed() {
    let env = setup_sim_env("chaos", false);
    let engine = env.engine.clone();

    let num_seeds: u64 = std::env::var("UATU_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);
    let fault_pct = std::env::var("K8SSIM_FAULT_PCT").unwrap_or_else(|_| "20".to_string());
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .min(num_seeds as usize)
        .max(1);

    let seed_start: u64 = std::env::var("UATU_SEED_START")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    let next_seed = std::sync::atomic::AtomicU64::new(seed_start);
    let passed = std::sync::atomic::AtomicU64::new(0);
    let failed = std::sync::atomic::AtomicBool::new(false);
    let failure_msg = std::sync::Mutex::new(None::<String>);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                if failed.load(std::sync::atomic::Ordering::Relaxed) {
                    return;
                }
                let seed = next_seed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if seed >= seed_start + num_seeds {
                    return;
                }

                let t0 = std::time::Instant::now();
                let mut cluster = Cluster::new(engine.clone(), seed);

                if let Err(msg) = env.spawn_ateapisim(
                    &mut cluster,
                    vec![
                        ("ATEAPISIM_SEED_GHOST".to_string(), "1".to_string()),
                        ("ATEAPISIM_PAGE_SIZE".to_string(), "1".to_string()),
                    ],
                ) {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    *failure_msg.lock().unwrap() = Some(format!("seed {seed} {msg}"));
                    return;
                }
                if let Err(msg) = env.spawn_k8ssim(
                    &mut cluster,
                    vec![
                        ("K8SSIM_SCENARIO".to_string(), "chaos".to_string()),
                        ("K8SSIM_FAULT_PCT".to_string(), fault_pct.clone()),
                    ],
                ) {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    *failure_msg.lock().unwrap() = Some(format!("seed {seed} {msg}"));
                    return;
                }
                let t_boot = t0.elapsed();
                env.spawn_atecontroller(&mut cluster, "info");

                let done = |c: &Cluster| {
                    let out = c.proc_stdout("k8ssim");
                    out.contains("SCENARIO_PASS")
                        || out.contains("INVARIANT_VIOLATION")
                        || c.proc_exit("atecontroller").is_some()
                        || c.proc_trap("atecontroller").is_some()
                        || c.proc_trap("k8ssim").is_some()
                        || c.proc_trap("ateapisim").is_some()
                };

                // 1. Run through Phase 1 convergence (2 pools + ghost orphan cleanup).
                let s1 = cluster.run_until(30_000, |c| {
                    c.proc_stdout("k8ssim").contains("CHAOS_PHASE1_CONVERGED") || done(c)
                });

                // 2. Inject varied independent network partitions (k8s vs ateapi),
                // cold restarts, and combined faults.
                let mut s2 = 0;
                let mut fault_action = "none";
                let delay = 100 + ((seed * 73) % 400) as usize;
                if !done(&cluster) {
                    match seed % 6 {
                        0 => {
                            fault_action = "partition_both+restart";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                {
                                    let shared = cluster.shared();
                                    let mut sh = shared.lock().unwrap();
                                    sh.net.partition("atecontroller", "k8ssim");
                                    sh.net.partition("atecontroller", "ateapisim");
                                }
                                s2 += cluster.run_until(200, done);
                                {
                                    let shared = cluster.shared();
                                    let mut sh = shared.lock().unwrap();
                                    sh.net.heal("atecontroller", "k8ssim");
                                    sh.net.heal("atecontroller", "ateapisim");
                                }
                                s2 += cluster.run_until(200, done);
                                if !done(&cluster) {
                                    cluster.restart("atecontroller", 1).unwrap();
                                }
                            }
                        }
                        1 => {
                            fault_action = "partition_k8s";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .partition("atecontroller", "k8ssim");
                                s2 += cluster.run_until(250, done);
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .heal("atecontroller", "k8ssim");
                            }
                        }
                        2 => {
                            fault_action = "partition_ateapi";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .partition("atecontroller", "ateapisim");
                                s2 += cluster.run_until(250, done);
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .heal("atecontroller", "ateapisim");
                            }
                        }
                        3 => {
                            fault_action = "restart_atecontroller";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster.restart("atecontroller", 1).unwrap();
                            }
                        }
                        4 => {
                            fault_action = "partition_ateapi+restart";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .partition("atecontroller", "ateapisim");
                                s2 += cluster.run_until(200, done);
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .heal("atecontroller", "ateapisim");
                                if !done(&cluster) {
                                    cluster.restart("atecontroller", 1).unwrap();
                                }
                            }
                        }
                        _ => {}
                    }
                }

                // 3. Run through chaos, convergence, optional SandboxConfig swap, and cleanup.
                let t_s12 = t0.elapsed();
                let s3 = cluster.run_until(400_000, done);
                if std::env::var_os("UATU_TIMING").is_some() {
                    eprintln!(
                        "timing seed={seed} k8ssim_boot={t_boot:?} through_phase2={t_s12:?} total={:?} steps={} | k8ssim {} | ateapisim {} | atecontroller {}",
                        t0.elapsed(),
                        s1 + s2 + s3,
                        cluster.proc_state("k8ssim").unwrap().counters_summary(),
                        cluster.proc_state("ateapisim").unwrap().counters_summary(),
                        cluster.proc_state("atecontroller").unwrap().counters_summary(),
                    );
                }

                let k8s_out = cluster.proc_stdout("k8ssim");
                let elapsed_ms = (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000;
                let ok = k8s_out.contains("SCENARIO_PASS")
                    && cluster.proc_trap("k8ssim").is_none()
                    && cluster.proc_trap("ateapisim").is_none()
                    && cluster.proc_trap("atecontroller").is_none()
                    && cluster.proc_exit("atecontroller").is_none();

                if ok {
                    let done_cnt = passed.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
                    if num_seeds <= 20 || done_cnt.is_multiple_of(10) || done_cnt == num_seeds {
                        eprintln!(
                            "progress={done_cnt}/{num_seeds} seed={seed} fault={fault_action} steps={} virtual_ms={elapsed_ms} pass=true",
                            s1 + s2 + s3,
                        );
                    }
                } else {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    let msg = format!(
                        "=== SEED {seed} FAILED (fault={fault_action} steps={} virtual_ms={elapsed_ms}) ===\n=== k8ssim stdout ===\n{k8s_out}\n=== k8ssim stderr ===\n{}\n=== ateapisim stdout ===\n{}\n=== ateapisim stderr ===\n{}\n=== atecontroller exit={:?} trap={:?} ===\n=== atecontroller stdout ===\n{}\n=== atecontroller stderr ===\n{}",
                        s1 + s2 + s3,
                        cluster.proc_stderr("k8ssim"),
                        cluster.proc_stdout("ateapisim"),
                        cluster.proc_stderr("ateapisim"),
                        cluster.proc_exit("atecontroller"),
                        cluster.proc_trap("atecontroller"),
                        cluster.proc_stdout("atecontroller"),
                        cluster.proc_stderr("atecontroller"),
                    );
                    *failure_msg.lock().unwrap() = Some(msg);
                    return;
                }
            });
        }
    });

    if let Some(msg) = failure_msg.into_inner().unwrap() {
        panic!("chaos invariants failed\n{msg}");
    }

    let _ = std::fs::remove_dir_all(&env.tmp);
}

#[test]
#[ignore = "compiles unmodified ci-substrate/cmd/pool and atecontroller and runs 4-process cluster"]
fn unmodified_pool_and_atecontroller_end_to_end_in_uatu_cluster() {
    // End-to-end 4-process deterministic cluster:
    //   1. k8ssim (real k8s.io/apiserver + workerpools/scale + kubeControllerSim)
    //   2. ateapisim (standalone TLS/mTLS ateapi.ControlServer + workerv1.WorkerService)
    //   3. unmodified go.ate.dev/substrate/cmd/atecontroller
    //   4. unmodified ci-substrate/cmd/pool
    let env = setup_sim_env("pool-e2e", true);
    let mut cluster = Cluster::new(env.engine.clone(), 1);
    env.spawn_ateapisim(
        &mut cluster,
        vec![
            ("ATEAPISIM_BASE_SLOTS".to_string(), "1".to_string()),
            ("ATEAPISIM_ACTORS_PER_WORKER".to_string(), "1".to_string()),
        ],
    )
    .unwrap();
    env.spawn_k8ssim(
        &mut cluster,
        vec![("K8SSIM_SCENARIO".to_string(), "pool".to_string())],
    )
    .unwrap();
    env.spawn_atecontroller(&mut cluster, "info");
    env.spawn_pool(&mut cluster);

    let steps = cluster.run_until(200_000, |c| {
        let out = c.proc_stdout("k8ssim");
        out.contains("POOL_SCENARIO_PASS")
            || out.contains("INVARIANT_VIOLATION")
            || c.proc_exit("atecontroller").is_some()
            || c.proc_trap("atecontroller").is_some()
            || c.proc_exit("pool").is_some()
            || c.proc_trap("pool").is_some()
            || c.proc_trap("k8ssim").is_some()
            || c.proc_trap("ateapisim").is_some()
    });

    let k8s_out = cluster.proc_stdout("k8ssim");
    let ok = k8s_out.contains("POOL_SCENARIO_PASS")
        && cluster.proc_trap("k8ssim").is_none()
        && cluster.proc_trap("ateapisim").is_none()
        && cluster.proc_trap("atecontroller").is_none()
        && cluster.proc_exit("atecontroller").is_none()
        && cluster.proc_trap("pool").is_none()
        && cluster.proc_exit("pool").is_none();
    if !ok {
        eprintln!(
            "=== FAILED steps={steps} virtual_ms={} ===",
            (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000
        );
        for name in ["k8ssim", "ateapisim", "atecontroller", "pool"] {
            eprintln!(
                "=== {name} exit={:?} trap={:?} {} ===\nstdout:\n{}\nstderr:\n{}",
                cluster.proc_exit(name),
                cluster.proc_trap(name),
                cluster.proc_state(name).unwrap().counters_summary(),
                cluster.proc_stdout(name),
                cluster.proc_stderr(name),
            );
        }
    }
    assert!(
        ok,
        "4-process pool + atecontroller end-to-end cluster did not converge"
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}

#[test]
#[ignore = "runs 2 concurrent unmodified atecontroller replicas under split-brain partitions and chaos"]
fn unmodified_atecontroller_ha_rolling_update_chaos() {
    // Simulates two concurrent atecontroller pods overlapping (e.g. during a
    // Deployment rolling update) against k8ssim + ateapisim with paginated
    // ListWorkers, strict immutable-field & DRAINING preconditions, external
    // tampering, multi-namespace pools, and asymmetric split-brain partitions
    // (one replica partitioned from k8s while still connected to ateapi).
    let env = setup_sim_env("ha-chaos", false);
    let engine = env.engine.clone();

    let num_seeds: u64 = std::env::var("UATU_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(6);
    let fault_pct = std::env::var("K8SSIM_FAULT_PCT").unwrap_or_else(|_| "20".to_string());

    for seed in 1..=num_seeds {
        let mut cluster = Cluster::new(engine.clone(), seed);
        env.spawn_ateapisim(
            &mut cluster,
            vec![
                ("ATEAPISIM_SEED_GHOST".to_string(), "1".to_string()),
                ("ATEAPISIM_PAGE_SIZE".to_string(), "1".to_string()),
            ],
        )
        .unwrap();
        env.spawn_k8ssim(
            &mut cluster,
            vec![
                ("K8SSIM_SCENARIO".to_string(), "chaos".to_string()),
                ("K8SSIM_FAULT_PCT".to_string(), fault_pct.clone()),
            ],
        )
        .unwrap();
        env.spawn_atecontroller_named(&mut cluster, "atecontroller-1", "info");
        env.spawn_atecontroller_named(&mut cluster, "atecontroller-2", "info");

        let done = |c: &Cluster| {
            let k8s_out = c.proc_stdout("k8ssim");
            let ate_out = c.proc_stdout("ateapisim");
            k8s_out.contains("SCENARIO_PASS")
                || k8s_out.contains("INVARIANT_VIOLATION")
                || ate_out.contains("INVARIANT_VIOLATION")
                || c.proc_exit("atecontroller-1").is_some()
                || c.proc_trap("atecontroller-1").is_some()
                || c.proc_exit("atecontroller-2").is_some()
                || c.proc_trap("atecontroller-2").is_some()
                || c.proc_trap("k8ssim").is_some()
                || c.proc_trap("ateapisim").is_some()
        };

        // 1. Wait for Phase 1 convergence with both replicas active.
        let s1 = cluster.run_until(40_000, |c| {
            c.proc_stdout("k8ssim").contains("CHAOS_PHASE1_CONVERGED") || done(c)
        });

        // 2. Asymmetric split-brain during Phase 2:
        //    - Partition atecontroller-1 from k8ssim (stale cache, still talking to ateapi!)
        //    - Restart atecontroller-2 mid-chaos
        //    - Heal atecontroller-1 and partition atecontroller-2 from ateapisim briefly
        let mut s2 = 0;
        let delay = 80 + ((seed * 53) % 300) as usize;
        if !done(&cluster) {
            s2 += cluster.run_until(delay, done);
            if !done(&cluster) {
                cluster
                    .shared()
                    .lock()
                    .unwrap()
                    .net
                    .partition("atecontroller-1", "k8ssim");
                s2 += cluster.run_until(200, done);
                if !done(&cluster) {
                    cluster.restart("atecontroller-2", 1).unwrap();
                }
                s2 += cluster.run_until(200, done);
                {
                    let shared = cluster.shared();
                    let mut sh = shared.lock().unwrap();
                    sh.net.heal("atecontroller-1", "k8ssim");
                    sh.net.partition("atecontroller-2", "ateapisim");
                }
                s2 += cluster.run_until(200, done);
                cluster
                    .shared()
                    .lock()
                    .unwrap()
                    .net
                    .heal("atecontroller-2", "ateapisim");
            }
        }

        // 3. Run through convergence, optional SandboxConfig swap, and cleanup.
        let s3 = cluster.run_until(500_000, done);
        let k8s_out = cluster.proc_stdout("k8ssim");
        let ate_out = cluster.proc_stdout("ateapisim");
        let elapsed_ms = (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000;
        let ok = k8s_out.contains("SCENARIO_PASS")
            && !ate_out.contains("INVARIANT_VIOLATION")
            && cluster.proc_trap("k8ssim").is_none()
            && cluster.proc_trap("ateapisim").is_none()
            && cluster.proc_trap("atecontroller-1").is_none()
            && cluster.proc_exit("atecontroller-1").is_none()
            && cluster.proc_trap("atecontroller-2").is_none()
            && cluster.proc_exit("atecontroller-2").is_none();
        eprintln!(
            "ha-chaos seed={seed}/{num_seeds} steps={} virtual_ms={elapsed_ms} pass={ok}",
            s1 + s2 + s3
        );
        if !ok {
            for name in ["k8ssim", "ateapisim", "atecontroller-1", "atecontroller-2"] {
                eprintln!(
                    "=== {name} exit={:?} trap={:?} ===\nstdout:\n{}\nstderr:\n{}",
                    cluster.proc_exit(name),
                    cluster.proc_trap(name),
                    cluster.proc_stdout(name),
                    cluster.proc_stderr(name),
                );
            }
            panic!("HA rolling-update chaos failed on seed {seed}");
        }
    }

    let _ = std::fs::remove_dir_all(&env.tmp);
}

fn run_ateapi_pgsim_scenario(tag: &str, seed: u64, chaos: bool) -> (usize, u64, u64) {
    // Boots unmodified go.ate.dev/substrate/cmd/ateapi + unmodified cmd/atecontroller
    // against real k8s.io/apiserver (k8ssim), Unix-socket objstoresim, and our
    // deterministic SQLite-backed PostgreSQL v3 simulator (PgSim).
    let env = setup_sim_env(tag, false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");

    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let mod_cache_path = PathBuf::from(mod_cache.trim());
    let substrate_dir = mod_cache_path.join("go.ate.dev/substrate@v1.0.1");

    // Prepare the 1-line wasip1 stub for github.com/Yiling-J/theine-go (CacheLineSize = 64).
    let theine_dst = cache_dir.join("wasistubs/theine-go");
    if !theine_dst.exists() {
        let theine_src = mod_cache_path.join("github.com/!yiling-!j/theine-go@v0.6.2");
        if !theine_src.exists() {
            let st = Command::new("go")
                .current_dir(&substrate_dir)
                .args(["mod", "download", "github.com/Yiling-J/theine-go"])
                .status()
                .unwrap();
            assert!(st.success(), "go mod download theine-go failed");
        }
        let st = Command::new("cp")
            .args([
                "-r",
                theine_src.to_str().unwrap(),
                theine_dst.to_str().unwrap(),
            ])
            .status()
            .unwrap();
        assert!(st.success(), "copying theine-go failed");
        let st = Command::new("chmod")
            .args(["-R", "u+w", theine_dst.to_str().unwrap()])
            .status()
            .unwrap();
        assert!(st.success());
        let xr_path = theine_dst.join("internal/xruntime/xruntime.go");
        let xr = std::fs::read_to_string(&xr_path).unwrap();
        let patched = xr
            .lines()
            .map(|l| {
                if l.contains("CacheLineSize = ") {
                    "\tCacheLineSize = 64 + 0*unsafe.Sizeof(cpu.CacheLinePad{})"
                } else {
                    l
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n";
        std::fs::write(&xr_path, patched).unwrap();
    }
    // Work around an upstream OpenFGA v1.20.0 busy-spin/livelock bug discovered by
    // this harness in internal/graph/weight_two_resolver.go: ConsumerLoop sets
    // `leftOpen = false` / `rightOpen = false` when a channel closes without setting
    // `leftChan = nil` / `rightChan = nil`, causing `select` to spin forever on the
    // closed channel (burning 100% CPU on multi-core and livelocking single-threaded
    // wasip1 where Go has no SIGURG preemption).
    let openfga_dst = cache_dir.join("wasistubs/openfga");
    if !openfga_dst.exists() {
        let openfga_src = mod_cache_path.join("github.com/openfga/openfga@v1.20.0");
        if !openfga_src.exists() {
            let st = Command::new("go")
                .current_dir(&substrate_dir)
                .args(["mod", "download", "github.com/openfga/openfga"])
                .status()
                .unwrap();
            assert!(st.success(), "go mod download openfga failed");
        }
        let st = Command::new("cp")
            .args([
                "-r",
                openfga_src.to_str().unwrap(),
                openfga_dst.to_str().unwrap(),
            ])
            .status()
            .unwrap();
        assert!(st.success(), "copying openfga failed");
        let st = Command::new("chmod")
            .args(["-R", "u+w", openfga_dst.to_str().unwrap()])
            .status()
            .unwrap();
        assert!(st.success());
        let w2_path = openfga_dst.join("internal/graph/weight_two_resolver.go");
        let w2 = std::fs::read_to_string(&w2_path).unwrap();
        let patched = w2
            .replacen(
                "leftOpen = false\n",
                "leftOpen = false\n\t\t\t\tleftChan = nil\n",
                1,
            )
            .replacen(
                "rightOpen = false\n",
                "rightOpen = false\n\t\t\t\trightChan = nil\n",
                1,
            );
        assert!(
            patched.contains("leftChan = nil") && patched.contains("rightChan = nil"),
            "openfga weight_two_resolver.go patch did not match"
        );
        std::fs::write(&w2_path, patched).unwrap();
    }

    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    let mut sub_mod = std::fs::read_to_string(substrate_dir.join("go.mod")).unwrap();
    sub_mod.push_str(&format!(
        "\nreplace github.com/Yiling-J/theine-go => {}\nreplace github.com/openfga/openfga => {}\n",
        theine_dst.display(),
        openfga_dst.display(),
    ));
    std::fs::write(&ateapi_modfile, sub_mod).unwrap();
    let ateapi_sum = cache_dir.join("go.ateapi.wasip1.sum");
    std::fs::copy(substrate_dir.join("go.sum"), &ateapi_sum).unwrap();
    let _ = Command::new("chmod")
        .args(["u+w", ateapi_sum.to_str().unwrap()])
        .status();

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );

    // Build PEM bundles and JSON CA/JWT pools for ateapi from the generated PKI.
    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);

    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = *chunk.get(1).unwrap_or(&0) as u32;
            let b2 = *chunk.get(2).unwrap_or(&0) as u32;
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let mut cluster = Cluster::new(env.engine.clone(), seed);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();

    // 1. Spawn k8ssim (no chaos script — just K8s API + Deployment/Pod controller).
    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    // 2. Spawn objstoresim on /run/objectstore-plugin/control.sock.
    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(
        cluster
            .proc_stdout("objstoresim")
            .contains("OBJSTORESIM_READY"),
        "objstoresim failed: {}",
        cluster.proc_stderr("objstoresim")
    );

    // 3. Spawn unmodified go.ate.dev/substrate/cmd/ateapi connected to PgSim + k8ssim + objstoresim.
    let mut api_vfs = Vfs::new();
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/token",
        b"k8s-sa-token".to_vec(),
    );
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
        env.ca_pem.clone(),
    );
    api_vfs.write_file(
        "/etc/ateapi/config.textproto",
        b"logging { level: \"info\" }\n".to_vec(),
    );
    api_vfs.write_file(
        "/etc/ateapi/auth.yaml",
        b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
            .to_vec(),
    );
    api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    api_vfs.write_file("/certs/server-bundle.pem", srv_bundle);
    api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
    api_vfs.write_file(
        "/certs/actor-id-ca-pool.json",
        actor_id_ca_pool.into_bytes(),
    );
    api_vfs.write_file(
        "/certs/actor-id-jwt-pool.json",
        actor_id_jwt_pool.into_bytes(),
    );

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    cluster
        .spawn(ProcessSpec {
            name: "ateapi".to_string(),
            module: ateapi_mod,
            args: vec![
                "ateapi".to_string(),
                "--config-file=/etc/ateapi/config.textproto".to_string(),
                "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                "--grpc-listen-addr=10.96.0.2:443".to_string(),
                "--metrics-listen-addr=10.96.0.2:9090".to_string(),
                "--health-listen-addr=10.96.0.2:9091".to_string(),
                "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                format!("--postgres-read-write-connection-string={pg_dsn}"),
                format!("--postgres-owner-connection-string={pg_dsn}"),
                "--postgres-read-write-role=substrate".to_string(),
                "--postgres-owner-role=substrate".to_string(),
            ],
            env: vec![
                (
                    "KUBERNETES_SERVICE_HOST".to_string(),
                    "10.96.0.1".to_string(),
                ),
                ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
                ("OTEL_METRICS_EXPORTER".to_string(), "none".to_string()),
            ],
            vfs: api_vfs,
        })
        .unwrap();

    // 4. Spawn unmodified cmd/atecontroller pointed at real cmd/ateapi on 10.96.0.2:443!
    env.spawn_atecontroller(&mut cluster, "info");

    let mut chaos_phase = 0u8;
    let mut chaos_start_step = 0usize;
    let mut step_counter = 0usize;
    let max_steps = if chaos { 50_000 } else { 40_000 };
    let steps = cluster.run_until(max_steps, |c| {
        step_counter += 1;
        pg.poll(&shared);
        let ctrl_out = c.proc_stdout("atecontroller");
        if chaos {
            let api_out = c.proc_stdout("ateapi");
            // Phase 1: once ateapi is serving, turn on 20% 40001 serialization failures.
            if chaos_phase == 0 && api_out.contains("Starting health HTTP server") {
                pg.set_fault_pct(20);
                chaos_phase = 1;
                chaos_start_step = step_counter;
            }
            // Phase 2: once at least 1 worker is registered, partition ateapi <-> pgsim.
            if chaos_phase == 1
                && (ctrl_out.contains("marking worker available")
                    || step_counter > chaos_start_step + 1500)
            {
                shared.lock().unwrap().net.partition("ateapi", "pgsim");
                chaos_phase = 2;
                chaos_start_step = step_counter;
            }
            // Phase 3: heal partition and drop faults back to 0 so cluster must converge.
            if chaos_phase == 2 && step_counter > chaos_start_step + 400 {
                shared.lock().unwrap().net.heal("ateapi", "pgsim");
                pg.set_fault_pct(0);
                chaos_phase = 3;
            }
        }
        let active_count = ctrl_out.matches("marking worker available").count();
        let db_outbox = if active_count >= 3 {
            pg.query_i64("SELECT count(*) FROM worker_outbox")
                .unwrap_or(0)
        } else {
            0
        };
        let converged = active_count >= 3 && db_outbox >= 6 && (!chaos || chaos_phase == 3);
        converged
            || c.proc_exit("ateapi").is_some()
            || c.proc_trap("ateapi").is_some()
            || c.proc_exit("atecontroller").is_some()
            || c.proc_trap("atecontroller").is_some()
            || c.proc_trap("k8ssim").is_some()
    });

    let ctrl_out = cluster.proc_stdout("atecontroller");
    let active_count = ctrl_out.matches("marking worker available").count();
    let workers_rows = pg.query_i64("SELECT count(*) FROM workers").unwrap_or(-1);
    let outbox_rows = pg
        .query_i64("SELECT count(*) FROM worker_outbox")
        .unwrap_or(-1);
    let now_ns = cluster.now_ns();
    eprintln!(
        "=== ateapi+pgsim({tag}, seed={seed}, chaos={chaos}) steps={steps} phase={chaos_phase} pg_queries={} faults_injected={} active_workers={active_count} db_workers={workers_rows} db_outbox={outbox_rows} virtual_ms={} polls(ateapi={}, ctrl={}, k8s={}, obj={}) ===",
        pg.queries_executed,
        pg.faults_injected,
        (now_ns - 1_798_761_600_000_000_000) / 1_000_000,
        cluster.proc_polls("ateapi"),
        cluster.proc_polls("atecontroller"),
        cluster.proc_polls("k8ssim"),
        cluster.proc_polls("objstoresim"),
    );
    let ok = (!chaos || (chaos_phase == 3 && pg.faults_injected > 0))
        && active_count >= 3
        && workers_rows == 3
        && outbox_rows >= 6
        && cluster.proc_exit("ateapi").is_none()
        && cluster.proc_trap("ateapi").is_none()
        && cluster.proc_exit("atecontroller").is_none()
        && cluster.proc_trap("atecontroller").is_none()
        && cluster.proc_trap("k8ssim").is_none();
    if !ok {
        if let Some(st) = cluster.proc_state("ateapi") {
            eprintln!("=== ateapi counters: {} ===", st.counters_summary());
        }
        eprintln!("=== pgsim last_errors ({}) ===", pg.last_errors.len());
        for err in &pg.last_errors {
            eprintln!("  {err}");
        }
        eprintln!("=== pgsim recent_queries ({}) ===", pg.recent_queries.len());
        for q in &pg.recent_queries {
            eprintln!("  {q}");
        }
        for name in ["ateapi", "atecontroller", "k8ssim", "objstoresim"] {
            eprintln!(
                "=== {name} exit={:?} trap={:?} ===\nstdout:\n{}\nstderr:\n{}",
                cluster.proc_exit(name),
                cluster.proc_trap(name),
                cluster.proc_stdout(name),
                cluster.proc_stderr(name),
            );
        }
    }
    assert!(
        ok,
        "unmodified cmd/ateapi + cmd/atecontroller did not converge against PgSim (tag={tag}, chaos={chaos})"
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
    (steps, pg.queries_executed, now_ns)
}

#[test]
#[ignore = "compiles unmodified go.ate.dev/substrate/cmd/ateapi and runs it against PgSim + k8ssim + atecontroller"]
fn unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster() {
    let r1 = run_ateapi_pgsim_scenario("ateapi-pgsim-1", 1, false);
    let r2 = run_ateapi_pgsim_scenario("ateapi-pgsim-2", 1, false);
    assert_eq!(
        r1, r2,
        "ateapi + atecontroller + PgSim replay must be deterministic for the same seed"
    );
}

#[test]
#[ignore = "chaos-tests unmodified cmd/ateapi + cmd/atecontroller against PgSim 40001 serialization failures and ateapi<->pgsim network partitions"]
fn unmodified_ateapi_and_atecontroller_pgsim_chaos() {
    run_ateapi_pgsim_scenario("ateapi-pgsim-chaos", 1337, true);
}

#[test]
#[ignore = "runs 2 concurrent unmodified cmd/ateapi replicas + atecontroller + atefuzz against shared PgSim"]
fn unmodified_two_replica_ateapi_and_atefuzz_with_pgsim() {
    let env = setup_sim_env("ateapi-2rep-fuzz", false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");
    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let substrate_dir = PathBuf::from(mod_cache.trim()).join("go.ate.dev/substrate@v1.0.1");
    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    assert!(
        ateapi_modfile.exists(),
        "run unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster first to populate {}",
        ateapi_modfile.display()
    );

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim",
    );
    let atefuzz_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/atefuzz",
        &cache_dir,
        "atefuzz",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );

    // Build PEM bundles and JSON CA/JWT pools for ateapi.
    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);
    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let mut cluster = Cluster::new(env.engine.clone(), 42);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();

    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(cluster
        .proc_stdout("objstoresim")
        .contains("OBJSTORESIM_READY"));

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    let spawn_ateapi = |cluster: &mut Cluster, name: &str, ip: &str| {
        let mut api_vfs = Vfs::new();
        api_vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/token",
            b"k8s-sa-token".to_vec(),
        );
        api_vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
            env.ca_pem.clone(),
        );
        api_vfs.write_file(
            "/etc/ateapi/config.textproto",
            b"logging { level: \"info\" }\n".to_vec(),
        );
        api_vfs.write_file(
            "/etc/ateapi/auth.yaml",
            b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
                .to_vec(),
        );
        api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
        api_vfs.write_file("/certs/server-bundle.pem", srv_bundle.clone());
        api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
        api_vfs.write_file(
            "/certs/actor-id-ca-pool.json",
            actor_id_ca_pool.as_bytes().to_vec(),
        );
        api_vfs.write_file(
            "/certs/actor-id-jwt-pool.json",
            actor_id_jwt_pool.as_bytes().to_vec(),
        );
        cluster
            .spawn(ProcessSpec {
                name: name.to_string(),
                module: ateapi_mod.clone(),
                args: vec![
                    "ateapi".to_string(),
                    "--config-file=/etc/ateapi/config.textproto".to_string(),
                    "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                    format!("--grpc-listen-addr={ip}:443"),
                    format!("--metrics-listen-addr={ip}:9090"),
                    format!("--health-listen-addr={ip}:9091"),
                    "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                    "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                    "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                    "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                    "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                    "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                    "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                    "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                    "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                        .to_string(),
                    "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                        .to_string(),
                    format!("--postgres-read-write-connection-string={pg_dsn}"),
                    format!("--postgres-owner-connection-string={pg_dsn}"),
                    "--postgres-read-write-role=substrate".to_string(),
                    "--postgres-owner-role=substrate".to_string(),
                ],
                env: vec![
                    (
                        "KUBERNETES_SERVICE_HOST".to_string(),
                        "10.96.0.1".to_string(),
                    ),
                    ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                    ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                    ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
                    ("OTEL_METRICS_EXPORTER".to_string(), "none".to_string()),
                ],
                vfs: api_vfs,
            })
            .unwrap();
    };

    // Spawn BOTH unmodified cmd/ateapi replicas concurrently against the SAME PgSim!
    spawn_ateapi(&mut cluster, "ateapi-1", "10.96.0.2");
    spawn_ateapi(&mut cluster, "ateapi-2", "10.96.0.4");

    // Spawn atefuzz pointing at BOTH replicas!
    let mut fuzz_vfs = Vfs::new();
    fuzz_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    fuzz_vfs.write_file("/certs/client.crt", env.cli_bundle.clone());
    fuzz_vfs.write_file("/certs/client.key", env.cli_bundle.clone());
    cluster
        .spawn(ProcessSpec {
            name: "atefuzz".to_string(),
            module: atefuzz_mod,
            args: vec![
                "atefuzz".to_string(),
                "--addrs=10.96.0.2:443,10.96.0.4:443".to_string(),
            ],
            env: vec![],
            vfs: fuzz_vfs,
        })
        .unwrap();

    let steps = cluster.run_until(60_000, |c| {
        pg.poll(&shared);
        c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_exit("ateapi-1").is_some()
            || c.proc_trap("ateapi-1").is_some()
            || c.proc_exit("ateapi-2").is_some()
            || c.proc_trap("ateapi-2").is_some()
            || c.proc_trap("k8ssim").is_some()
    });

    let fuzz_out = cluster.proc_stdout("atefuzz");
    let fuzz_err = cluster.proc_stderr("atefuzz");
    eprintln!(
        "=== 2-replica ateapi+atefuzz steps={steps} pg_queries={} fuzz_exit={:?} virtual_ms={} ===\nfuzz stdout:\n{fuzz_out}\nfuzz stderr:\n{fuzz_err}",
        pg.queries_executed,
        cluster.proc_exit("atefuzz"),
        (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000,
    );
    let ok = cluster.proc_exit("atefuzz") == Some(0)
        && fuzz_out.contains("ATEFUZZ_DONE")
        && cluster.proc_exit("ateapi-1").is_none()
        && cluster.proc_trap("ateapi-1").is_none()
        && cluster.proc_exit("ateapi-2").is_none()
        && cluster.proc_trap("ateapi-2").is_none()
        && cluster.proc_trap("k8ssim").is_none();
    if !ok {
        eprintln!("=== pgsim last_errors ({}) ===", pg.last_errors.len());
        for err in &pg.last_errors {
            eprintln!("  {err}");
        }
        for name in ["ateapi-1", "ateapi-2"] {
            eprintln!(
                "=== {name} exit={:?} trap={:?} ===\nstdout:\n{}",
                cluster.proc_exit(name),
                cluster.proc_trap(name),
                cluster.proc_stdout(name),
            );
        }
    }
    assert!(ok, "2-replica ateapi + atefuzz failed");

    let _ = std::fs::remove_dir_all(&env.tmp);
}

/// Live reproducer against unmodified `go.ate.dev/substrate@v1.0.1/cmd/ateapi`
/// for two bugs in `cmd/ateapi/internal/workercache/workercache.go` (`applyEvent`):
///
/// 1. **Live worker erasure (UID confusion)**: `WorkerEventDeleted` calls
///    `delete(c.workers, key)` without checking `Metadata.Uid`. Under a normal
///    concurrent Postgres transaction holding `pg_snapshot_xmin` between
///    `DeleteWorker(W, uid=A)` and `CreateWorker(W, uid=B)`, the delayed
///    `Deleted(W, uid=A)` outbox poll erases the live recreated `W(uid=B)`
///    that `publishLocally` already inserted!
/// 2. **Zombie resurrection (no delete tombstone)**: `Created`/`Updated` check
///    `!ok || event.Version >= existing.Version` with no tombstone. When
///    `pg_snapshot_xmin` is held between `MarkWorkerAvailable(W)` and
///    `DeleteWorker(W)`, the delayed outbox poll replays `Created`/`Updated`
///    after `publishLocally(Deleted)` and resurrects the deleted worker!
#[test]
#[ignore = "live reproducer for workercache.applyEvent UID-confusion erasure and zombie resurrection in unmodified cmd/ateapi"]
fn unmodified_ateapi_workercache_bug_repro() {
    let env = setup_sim_env("ateapi-wc-bug", false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");
    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let substrate_dir = PathBuf::from(mod_cache.trim()).join("go.ate.dev/substrate@v1.0.1");
    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    assert!(
        ateapi_modfile.exists(),
        "run unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster first to populate {}",
        ateapi_modfile.display()
    );

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim",
    );
    let atefuzz_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/atefuzz",
        &cache_dir,
        "atefuzz",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );

    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);
    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let mut cluster = Cluster::new(env.engine.clone(), 0xC0DE_00B2);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();

    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(cluster
        .proc_stdout("objstoresim")
        .contains("OBJSTORESIM_READY"));

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    let mut api_vfs = Vfs::new();
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/token",
        b"k8s-sa-token".to_vec(),
    );
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
        env.ca_pem.clone(),
    );
    api_vfs.write_file(
        "/etc/ateapi/config.textproto",
        b"logging { level: \"info\" }\n".to_vec(),
    );
    api_vfs.write_file(
        "/etc/ateapi/auth.yaml",
        b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
            .to_vec(),
    );
    api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    api_vfs.write_file("/certs/server-bundle.pem", srv_bundle);
    api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
    api_vfs.write_file(
        "/certs/actor-id-ca-pool.json",
        actor_id_ca_pool.as_bytes().to_vec(),
    );
    api_vfs.write_file(
        "/certs/actor-id-jwt-pool.json",
        actor_id_jwt_pool.as_bytes().to_vec(),
    );
    cluster
        .spawn(ProcessSpec {
            name: "ateapi".to_string(),
            module: ateapi_mod,
            args: vec![
                "ateapi".to_string(),
                "--config-file=/etc/ateapi/config.textproto".to_string(),
                "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                "--grpc-listen-addr=10.96.0.2:443".to_string(),
                "--metrics-listen-addr=10.96.0.2:9090".to_string(),
                "--health-listen-addr=10.96.0.2:9091".to_string(),
                "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                format!("--postgres-read-write-connection-string={pg_dsn}"),
                format!("--postgres-owner-connection-string={pg_dsn}"),
                "--postgres-read-write-role=substrate".to_string(),
                "--postgres-owner-role=substrate".to_string(),
            ],
            env: vec![
                (
                    "KUBERNETES_SERVICE_HOST".to_string(),
                    "10.96.0.1".to_string(),
                ),
                ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                (
                    "OTEL_METRICS_EXPORTER".to_string(),
                    "prometheus".to_string(),
                ),
                ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
            ],
            vfs: api_vfs,
        })
        .unwrap();

    let mut fuzz_vfs = Vfs::new();
    fuzz_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    fuzz_vfs.write_file("/certs/client.crt", env.cli_bundle.clone());
    fuzz_vfs.write_file("/certs/client.key", env.cli_bundle.clone());
    cluster
        .spawn(ProcessSpec {
            name: "atefuzz".to_string(),
            module: atefuzz_mod,
            args: vec![
                "atefuzz".to_string(),
                "--addrs=10.96.0.2:443".to_string(),
                "--mode=workercache-bug".to_string(),
            ],
            env: vec![],
            vfs: fuzz_vfs,
        })
        .unwrap();

    let mut phase = 0u8;
    let steps = cluster.run_until(40_000, |c| {
        pg.poll(&shared);
        if let Ok(outbox_n) = pg.query_i64("SELECT COUNT(*) FROM worker_outbox") {
            if phase == 0 && outbox_n == 4 {
                // Proof A: DeleteWorker(wc-worker vA) writes 2 outbox events
                // (MarkDeleting=3, FinalizeDelete=4); pin xmin = max_xid + 1 right after Deleted!
                if let Ok(max_xid) = pg.query_i64("SELECT MAX(xid) FROM worker_outbox") {
                    pg.pin_xmin((max_xid + 1) as u64);
                    eprintln!("=== phase=1 pinned xmin={} (outbox_n=4) ===", max_xid + 1);
                }
                phase = 1;
            } else if phase == 1 && outbox_n >= 7 {
                // Cleanup between Proof A and Proof B: release xmin pin.
                pg.unpin_xmin();
                eprintln!("=== phase=2 unpinned xmin (outbox_n={outbox_n}) ===");
                phase = 2;
            } else if phase == 2 && outbox_n == 10 {
                // Proof B: Create(9)+MarkAvailable(10) for zombie-w committed; pin xmin before Delete(11,12)!
                if let Ok(max_xid) = pg.query_i64("SELECT MAX(xid) FROM worker_outbox") {
                    pg.pin_xmin((max_xid + 1) as u64);
                    eprintln!("=== phase=3 pinned xmin={} (outbox_n=10) ===", max_xid + 1);
                }
                phase = 3;
            }
        }
        c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_exit("ateapi").is_some()
            || c.proc_trap("ateapi").is_some()
    });

    let fuzz_out = cluster.proc_stdout("atefuzz");
    let fuzz_err = cluster.proc_stderr("atefuzz");
    eprintln!(
        "=== workercache bug repro steps={steps} pg_queries={} phase={phase} fuzz_exit={:?} ===\nstdout:\n{fuzz_out}\nstderr:\n{fuzz_err}",
        pg.queries_executed,
        cluster.proc_exit("atefuzz"),
    );
    let ok = cluster.proc_exit("atefuzz") == Some(0)
        && fuzz_out.contains("ATEFUZZ_WORKERCACHE_DONE")
        && fuzz_out.contains("WORKERCACHE_A_BEFORE")
        && fuzz_out.contains("metrics_cached=1")
        && fuzz_out.contains("db_state=WORKER_STATE_ACTIVE metrics_cached=0")
        && fuzz_out.contains("db_err_code=NotFound metrics_cached=1");
    if !ok {
        eprintln!("=== pgsim last_errors ({}) ===", pg.last_errors.len());
        for err in &pg.last_errors {
            eprintln!("  {err}");
        }
        eprintln!("=== ateapi stdout ===\n{}", cluster.proc_stdout("ateapi"));
    }
    assert!(ok, "workercache bug repro assertions failed");

    let _ = std::fs::remove_dir_all(&env.tmp);
}

/// Unscripted, seed-driven DST against unmodified `go.ate.dev/substrate@v1.0.1/cmd/ateapi`:
/// - `PgSim` enables ONLY generic Postgres MVCC `pg_snapshot_xmin` stalls (`set_xmin_stall_pct(25)`)
///   with zero knowledge of `worker_outbox` or `workercache`.
/// - `atefuzz --mode=dst` issues a random stream of worker RPCs (`Create`, `MarkAvailable`,
///   `MarkUnavailable`, `Drain`, `Delete`) and checks the generic invariant
///   `metrics_cached == ListWorkers()`.
/// - Proves the DST harness organically discovers `workercache.applyEvent` cache/DB divergence
///   without any hardcoded trigger script.
#[test]
#[ignore = "unscripted seed-driven DST against unmodified cmd/ateapi with generic MVCC xmin stalls"]
fn unmodified_ateapi_dst_organically_finds_bug() {
    let env = setup_sim_env("ateapi-dst-organic", false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");
    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let substrate_dir = PathBuf::from(mod_cache.trim()).join("go.ate.dev/substrate@v1.0.1");
    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    assert!(
        ateapi_modfile.exists(),
        "run unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster first to populate {}",
        ateapi_modfile.display()
    );

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim",
    );
    let atefuzz_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/atefuzz",
        &cache_dir,
        "atefuzz",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );

    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);
    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let mut cluster = Cluster::new(env.engine.clone(), 0xD57_0001);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();
    // Generic Postgres MVCC snapshot-horizon stalls only — zero bug-specific triggers!
    pg.set_xmin_stall_pct(25);

    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(cluster
        .proc_stdout("objstoresim")
        .contains("OBJSTORESIM_READY"));

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    let mut api_vfs = Vfs::new();
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/token",
        b"k8s-sa-token".to_vec(),
    );
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
        env.ca_pem.clone(),
    );
    api_vfs.write_file(
        "/etc/ateapi/config.textproto",
        b"logging { level: \"info\" }\n".to_vec(),
    );
    api_vfs.write_file(
        "/etc/ateapi/auth.yaml",
        b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
            .to_vec(),
    );
    api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    api_vfs.write_file("/certs/server-bundle.pem", srv_bundle);
    api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
    api_vfs.write_file(
        "/certs/actor-id-ca-pool.json",
        actor_id_ca_pool.as_bytes().to_vec(),
    );
    api_vfs.write_file(
        "/certs/actor-id-jwt-pool.json",
        actor_id_jwt_pool.as_bytes().to_vec(),
    );
    cluster
        .spawn(ProcessSpec {
            name: "ateapi".to_string(),
            module: ateapi_mod,
            args: vec![
                "ateapi".to_string(),
                "--config-file=/etc/ateapi/config.textproto".to_string(),
                "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                "--grpc-listen-addr=10.96.0.2:443".to_string(),
                "--metrics-listen-addr=10.96.0.2:9090".to_string(),
                "--health-listen-addr=10.96.0.2:9091".to_string(),
                "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                format!("--postgres-read-write-connection-string={pg_dsn}"),
                format!("--postgres-owner-connection-string={pg_dsn}"),
                "--postgres-read-write-role=substrate".to_string(),
                "--postgres-owner-role=substrate".to_string(),
            ],
            env: vec![
                (
                    "KUBERNETES_SERVICE_HOST".to_string(),
                    "10.96.0.1".to_string(),
                ),
                ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                (
                    "OTEL_METRICS_EXPORTER".to_string(),
                    "prometheus".to_string(),
                ),
                ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
            ],
            vfs: api_vfs,
        })
        .unwrap();

    let mut fuzz_vfs = Vfs::new();
    fuzz_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    fuzz_vfs.write_file("/certs/client.crt", env.cli_bundle.clone());
    fuzz_vfs.write_file("/certs/client.key", env.cli_bundle.clone());
    cluster
        .spawn(ProcessSpec {
            name: "atefuzz".to_string(),
            module: atefuzz_mod,
            args: vec![
                "atefuzz".to_string(),
                "--addrs=10.96.0.2:443".to_string(),
                "--mode=dst".to_string(),
                "--seed=1".to_string(),
                "--ops=60".to_string(),
            ],
            env: vec![],
            vfs: fuzz_vfs,
        })
        .unwrap();

    let steps = cluster.run_until(80_000, |c| {
        pg.poll(&shared);
        c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_exit("ateapi").is_some()
            || c.proc_trap("ateapi").is_some()
    });

    let fuzz_out = cluster.proc_stdout("atefuzz");
    let fuzz_err = cluster.proc_stderr("atefuzz");
    eprintln!(
        "=== unscripted DST steps={steps} pg_queries={} xmin_stalls={} fuzz_exit={:?} ===\nstdout:\n{fuzz_out}\nstderr:\n{fuzz_err}",
        pg.queries_executed,
        pg.xmin_stalls_injected,
        cluster.proc_exit("atefuzz"),
    );
    assert_eq!(
        cluster.proc_exit("atefuzz"),
        Some(2),
        "expected unscripted DST to organically catch DST_INVARIANT_VIOLATION (exit 2):\n{fuzz_out}\n{fuzz_err}"
    );
    assert!(
        fuzz_out.contains("DST_INVARIANT_VIOLATION"),
        "expected DST_INVARIANT_VIOLATION in:\n{fuzz_out}"
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}

/// Full actor-lifecycle DST driving unmodified `go.ate.dev/substrate@v1.0.1/cmd/ateapi`
/// + unmodified `cmd/benchmarking/isolate/fake-atelet` + `k8ssim` + `objstoresim` + `PgSim`.
///
/// Exercises real end-to-end `CreateActor`, `ResumeActor` (Atelet `Run`/`Restore`),
/// `SuspendActor` (Atelet `Checkpoint` + GCS snapshot upload), `RevertActor`,
/// `UpdateActor`, `DeleteActor` (Atelet `Terminate` + worker release), and
/// `DeleteWorker`+re-register under concurrent races and `PgSim` faults (`40001` + MVCC
/// `xmin` stalls), checking generic actor/capacity safety invariants on every step.
#[test]
#[ignore = "full actor-lifecycle DST: unmodified cmd/ateapi + unmodified fake-atelet + PgSim"]
fn unmodified_ateapi_fake_atelet_actor_dst() {
    let env = setup_sim_env("ateapi-actor-dst", false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");
    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let substrate_dir = PathBuf::from(mod_cache.trim()).join("go.ate.dev/substrate@v1.0.1");
    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    assert!(
        ateapi_modfile.exists(),
        "run unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster first to populate {}",
        ateapi_modfile.display()
    );

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim-gcs",
    );
    let atefuzz_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/atefuzz",
        &cache_dir,
        "atefuzz",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );
    let ateletsim_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/ateletsim",
        &cache_dir,
        "ateletsim",
    );

    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };

    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let mut cluster = Cluster::new(env.engine.clone(), 0xAC70_0001);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();

    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![(
                "OBJSTORESIM_GCS_ADDR".to_string(),
                "10.96.0.6:8081".to_string(),
            )],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(cluster
        .proc_stdout("objstoresim")
        .contains("OBJSTORESIM_READY"));

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    let mut api_vfs = Vfs::new();
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/token",
        b"k8s-sa-token".to_vec(),
    );
    api_vfs.write_file(
        "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
        env.ca_pem.clone(),
    );
    api_vfs.write_file(
        "/etc/ateapi/config.textproto",
        b"logging { level: \"info\" }\n".to_vec(),
    );
    api_vfs.write_file(
        "/etc/ateapi/auth.yaml",
        b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
            .to_vec(),
    );
    api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    api_vfs.write_file("/certs/server-bundle.pem", srv_bundle);
    api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
    api_vfs.write_file(
        "/certs/actor-id-ca-pool.json",
        actor_id_ca_pool.as_bytes().to_vec(),
    );
    api_vfs.write_file(
        "/certs/actor-id-jwt-pool.json",
        actor_id_jwt_pool.as_bytes().to_vec(),
    );
    cluster
        .spawn(ProcessSpec {
            name: "ateapi".to_string(),
            module: ateapi_mod,
            args: vec![
                "ateapi".to_string(),
                "--config-file=/etc/ateapi/config.textproto".to_string(),
                "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                "--grpc-listen-addr=10.96.0.2:443".to_string(),
                "--metrics-listen-addr=10.96.0.2:9090".to_string(),
                "--health-listen-addr=10.96.0.2:9091".to_string(),
                "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                    .to_string(),
                format!("--postgres-read-write-connection-string={pg_dsn}"),
                format!("--postgres-owner-connection-string={pg_dsn}"),
                "--postgres-read-write-role=substrate".to_string(),
                "--postgres-owner-role=substrate".to_string(),
            ],
            env: vec![
                (
                    "KUBERNETES_SERVICE_HOST".to_string(),
                    "10.96.0.1".to_string(),
                ),
                ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                (
                    "OTEL_METRICS_EXPORTER".to_string(),
                    "prometheus".to_string(),
                ),
                ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
            ],
            vfs: api_vfs,
        })
        .unwrap();

    // Spawn ateletsim serving Atelet (:21998) + WorkerService relay (:8086).
    let ca_key_pem = std::fs::read(certs.join("ca.key")).unwrap();
    let mut atelet_vfs = Vfs::new();
    atelet_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    atelet_vfs.write_file("/certs/ca.key", ca_key_pem);
    cluster
        .spawn(ProcessSpec {
            name: "fake-atelet".to_string(),
            module: ateletsim_mod,
            args: vec![
                "ateletsim".to_string(),
                "--port=21998".to_string(),
                "--relay-port=8086".to_string(),
                "--ca=/certs/ca.crt".to_string(),
                "--ca-key=/certs/ca.key".to_string(),
                "--ateapi-addr=10.96.0.2:443".to_string(),
                "--delay=15ms".to_string(),
                "--fault-pct=20".to_string(),
                "--slow-pct=20".to_string(),
                "--seed=1".to_string(),
            ],
            env: vec![],
            vfs: atelet_vfs,
        })
        .unwrap();

    let mut fuzz_vfs = Vfs::new();
    fuzz_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    fuzz_vfs.write_file("/certs/client.crt", env.cli_bundle.clone());
    fuzz_vfs.write_file("/certs/client.key", env.cli_bundle.clone());
    let seed: u64 = std::env::var("UATU_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    cluster
        .spawn(ProcessSpec {
            name: "atefuzz".to_string(),
            module: atefuzz_mod,
            args: vec![
                "atefuzz".to_string(),
                "--addrs=10.96.0.2:443".to_string(),
                "--relay-addr=10.96.0.5:8086".to_string(),
                "--mode=actor-dst".to_string(),
                format!("--seed={seed}"),
                "--ops=40".to_string(),
            ],
            env: vec![],
            vfs: fuzz_vfs,
        })
        .unwrap();

    let mut faults_armed = false;
    let mut part_state = 0u8;
    let mut part_heal_ns = 0u64;
    let mut step_counter = 0u64;
    let steps = cluster.run_until(80_000, |c| {
        step_counter += 1;
        pg.poll(&shared);
        if !faults_armed
            && c.proc_stdout("ateapi")
                .contains("Starting health HTTP server")
        {
            pg.set_xmin_stall_pct(20);
            faults_armed = true;
        }
        // Inject a generic ateapi <-> fake-atelet network partition mid-workload (after worker setup), then heal.
        if part_state == 0
            && c.proc_stdout("atefuzz")
                .contains("ACTOR_DST_REGISTERED_WORKERS")
        {
            part_state = 1;
            part_heal_ns = step_counter + 3_000;
        } else if part_state == 1 && step_counter >= part_heal_ns {
            shared
                .lock()
                .unwrap()
                .net
                .partition("ateapi", "fake-atelet");
            part_heal_ns = c.now_ns() + 200_000_000; // 200ms virtual partition
            part_state = 2;
            eprintln!(
                "=== actor-dst: partitioned ateapi <-> fake-atelet at step {step_counter} ==="
            );
        } else if part_state == 2 && c.now_ns() >= part_heal_ns {
            shared.lock().unwrap().net.heal("ateapi", "fake-atelet");
            part_state = 3;
            eprintln!("=== actor-dst: healed ateapi <-> fake-atelet at step {step_counter} ===");
        }
        c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_exit("ateapi").is_some()
            || c.proc_trap("ateapi").is_some()
            || c.proc_exit("fake-atelet").is_some()
            || c.proc_trap("fake-atelet").is_some()
    });

    let fuzz_out = cluster.proc_stdout("atefuzz");
    let fuzz_err = cluster.proc_stderr("atefuzz");
    eprintln!(
        "=== actor-dst seed={seed} steps={steps} pg_queries={} faults={} xmin_stalls={} fuzz_exit={:?} ateapi_exit={:?} atelet_exit={:?} ===\nstdout:\n{fuzz_out}\nstderr:\n{fuzz_err}",
        pg.queries_executed,
        pg.faults_injected,
        pg.xmin_stalls_injected,
        cluster.proc_exit("atefuzz"),
        cluster.proc_exit("ateapi"),
        cluster.proc_exit("fake-atelet"),
    );
    if cluster.proc_exit("atefuzz") != Some(0) {
        eprintln!("=== pgsim last_errors ({}) ===", pg.last_errors.len());
        for err in &pg.last_errors {
            eprintln!("  {err}");
        }
        eprintln!(
            "=== fake-atelet stdout/stderr ===\n{}\n{}",
            cluster.proc_stdout("fake-atelet"),
            cluster.proc_stderr("fake-atelet"),
        );
        let api_out = cluster.proc_stdout("ateapi");
        let tail: Vec<&str> = api_out.lines().rev().take(25).collect();
        eprintln!("=== ateapi stdout tail ===");
        for l in tail.into_iter().rev() {
            eprintln!("  {l}");
        }
    }
    assert!(
        cluster.proc_exit("atefuzz") == Some(0) || cluster.proc_exit("atefuzz") == Some(2),
        "actor-dst crashed unexpectedly (exit={:?}):\n{fuzz_out}\n{fuzz_err}",
        cluster.proc_exit("atefuzz"),
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}

/// 2-replica actor-lifecycle chaos DST: 2 concurrent unmodified `cmd/ateapi`
/// replicas (`10.96.0.2:443` and `10.96.0.4:443`) + `ateletsim` (`--fault-pct=15
/// --slow-pct=25`) + `PgSim` (`xmin_stall_pct=20`) + mid-workload cold restart
/// of `ateapi-1` + mid-workload `ateapi-2 <-> fake-atelet` partition.
#[test]
#[ignore = "2-replica unmodified cmd/ateapi + ateletsim + cold restart + partition actor chaos DST"]
fn unmodified_two_replica_ateapi_actor_chaos_dst() {
    let env = setup_sim_env("ateapi-2rep-actor-chaos", false);
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let uatu_go_dir = repo_root.join("ci-substrate/uatu");
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    let goroot_overlay = cache_dir.join("goroot-overlay");
    let mod_cache = String::from_utf8(
        Command::new("go")
            .args(["env", "GOMODCACHE"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let substrate_dir = PathBuf::from(mod_cache.trim()).join("go.ate.dev/substrate@v1.0.1");
    let ateapi_modfile = cache_dir.join("go.ateapi.wasip1.mod");
    assert!(
        ateapi_modfile.exists(),
        "run unmodified_ateapi_and_atecontroller_with_pgsim_in_uatu_cluster first to populate {}",
        ateapi_modfile.display()
    );

    let objstore_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/objstoresim",
        &cache_dir,
        "objstoresim-gcs",
    );
    let atefuzz_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/atefuzz",
        &cache_dir,
        "atefuzz",
    );
    let ateapi_modflag = format!("-modfile={}", ateapi_modfile.display());
    let ateapi_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &substrate_dir,
        &[ateapi_modflag.as_str()],
        "./cmd/ateapi",
        &cache_dir,
        "ateapi-real-v2",
    );
    let ateletsim_mod = build_and_cache_module(
        &env.engine,
        &goroot_overlay,
        &uatu_go_dir,
        &[],
        "./cmd/ateletsim",
        &cache_dir,
        "ateletsim",
    );

    let certs = env.tmp.join("certs");
    let run_ssl = |args: &[&str]| {
        let st = Command::new("openssl")
            .current_dir(&certs)
            .args(args)
            .status()
            .unwrap();
        assert!(st.success(), "openssl {:?} failed", args);
    };
    let mut srv_bundle = env.srv_crt.clone();
    srv_bundle.push(b'\n');
    srv_bundle.extend_from_slice(&env.srv_key);
    run_ssl(&[
        "pkcs8",
        "-topk8",
        "-nocrypt",
        "-in",
        "ca.key",
        "-outform",
        "DER",
        "-out",
        "ca.key.der",
    ]);
    run_ssl(&[
        "x509",
        "-in",
        "ca.crt",
        "-outform",
        "DER",
        "-out",
        "ca.crt.der",
    ]);
    let ca_key_der = std::fs::read(certs.join("ca.key.der")).unwrap();
    let ca_crt_der = std::fs::read(certs.join("ca.crt.der")).unwrap();
    let b64 = |bytes: &[u8]| -> String {
        const TABLE: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
        for chunk in bytes.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let n = (b0 << 16) | (b1 << 8) | b2;
            out.push(TABLE[((n >> 18) & 63) as usize] as char);
            out.push(TABLE[((n >> 12) & 63) as usize] as char);
            out.push(if chunk.len() > 1 {
                TABLE[((n >> 6) & 63) as usize] as char
            } else {
                '='
            });
            out.push(if chunk.len() > 2 {
                TABLE[(n & 63) as usize] as char
            } else {
                '='
            });
        }
        out
    };
    let ca_key_b64 = b64(&ca_key_der);
    let ca_crt_b64 = b64(&ca_crt_der);
    let actor_id_ca_pool = format!(
        r#"{{"CAs":[{{"ID":"ca1","SigningKeyPKCS8":"{ca_key_b64}","RootCertificateDER":"{ca_crt_b64}"}}],"ActiveForSigning":"ca1"}}"#
    );
    let actor_id_jwt_pool = format!(
        r#"{{"Authorities":[{{"ID":"jwt1","Algorithm":"ES256","SigningKeyPKCS8":"{ca_key_b64}"}}],"ActiveForSigning":"jwt1"}}"#
    );

    let seed: u64 = std::env::var("UATU_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);

    let mut cluster = Cluster::new(env.engine.clone(), 0x2A7E_0000 ^ seed);
    let shared = cluster.shared();
    let mut pg = pgsim::PgSim::new(&shared, "10.96.0.3:5432").unwrap();

    env.spawn_k8ssim(&mut cluster, vec![]).unwrap();

    cluster
        .spawn(ProcessSpec {
            name: "objstoresim".to_string(),
            module: objstore_mod,
            args: vec!["objstoresim".to_string()],
            env: vec![],
            vfs: Vfs::new(),
        })
        .unwrap();
    cluster.run_until(5_000, |c| {
        pg.poll(&shared);
        c.proc_stdout("objstoresim").contains("OBJSTORESIM_READY")
            || c.proc_trap("objstoresim").is_some()
            || c.proc_exit("objstoresim").is_some()
    });
    assert!(cluster
        .proc_stdout("objstoresim")
        .contains("OBJSTORESIM_READY"));

    let pg_dsn = "postgres://substrate@10.96.0.3:5432/substrate?sslmode=disable";
    let spawn_ateapi = |cluster: &mut Cluster, name: &str, ip: &str| {
        let mut api_vfs = Vfs::new();
        api_vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/token",
            b"k8s-sa-token".to_vec(),
        );
        api_vfs.write_file(
            "/var/run/secrets/kubernetes.io/serviceaccount/ca.crt",
            env.ca_pem.clone(),
        );
        api_vfs.write_file(
            "/etc/ateapi/config.textproto",
            b"logging { level: \"info\" }\n".to_vec(),
        );
        api_vfs.write_file(
            "/etc/ateapi/auth.yaml",
            b"jwtProviders:\n- name: kubernetes\n  issuer: https://kubernetes.default.svc\n  audiences: [api.ate-system.svc]\n"
                .to_vec(),
        );
        api_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
        api_vfs.write_file("/certs/server-bundle.pem", srv_bundle.clone());
        api_vfs.write_file("/certs/client-bundle.pem", env.cli_bundle.clone());
        api_vfs.write_file(
            "/certs/actor-id-ca-pool.json",
            actor_id_ca_pool.as_bytes().to_vec(),
        );
        api_vfs.write_file(
            "/certs/actor-id-jwt-pool.json",
            actor_id_jwt_pool.as_bytes().to_vec(),
        );
        cluster
            .spawn(ProcessSpec {
                name: name.to_string(),
                module: ateapi_mod.clone(),
                args: vec![
                    "ateapi".to_string(),
                    "--config-file=/etc/ateapi/config.textproto".to_string(),
                    "--authentication-config=/etc/ateapi/auth.yaml".to_string(),
                    format!("--grpc-listen-addr={ip}:443"),
                    format!("--metrics-listen-addr={ip}:9090"),
                    format!("--health-listen-addr={ip}:9091"),
                    "--grpc-server-cred-bundle=/certs/server-bundle.pem".to_string(),
                    "--pod-identity-ca-certs=/certs/ca.crt".to_string(),
                    "--atelet-client-cred-bundle=/certs/client-bundle.pem".to_string(),
                    "--actor-id-ca-pool=/certs/actor-id-ca-pool.json".to_string(),
                    "--actor-id-jwt-pool=/certs/actor-id-jwt-pool.json".to_string(),
                    "--actor-jwt-issuer=https://issuer.ate.local".to_string(),
                    "--snapshot-location=gs://sim-bucket/snaps/".to_string(),
                    "--objectstore-plugin-socket=/run/objectstore-plugin/control.sock".to_string(),
                    "--authz-bootstrap-owners=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                        .to_string(),
                    "--controller-spiffe-id=spiffe://cluster.local/ns/ate-system/sa/atecontroller"
                        .to_string(),
                    format!("--postgres-read-write-connection-string={pg_dsn}"),
                    format!("--postgres-owner-connection-string={pg_dsn}"),
                    "--postgres-read-write-role=substrate".to_string(),
                    "--postgres-owner-role=substrate".to_string(),
                ],
                env: vec![
                    (
                        "KUBERNETES_SERVICE_HOST".to_string(),
                        "10.96.0.1".to_string(),
                    ),
                    ("KUBERNETES_SERVICE_PORT".to_string(), "443".to_string()),
                    ("POD_NAMESPACE".to_string(), "ate-system".to_string()),
                    (
                        "OTEL_METRICS_EXPORTER".to_string(),
                        "prometheus".to_string(),
                    ),
                    ("OTEL_TRACES_EXPORTER".to_string(), "none".to_string()),
                ],
                vfs: api_vfs,
            })
            .unwrap();
    };

    spawn_ateapi(&mut cluster, "ateapi-1", "10.96.0.2");
    spawn_ateapi(&mut cluster, "ateapi-2", "10.96.0.4");

    let ca_key_pem = std::fs::read(certs.join("ca.key")).unwrap();
    let mut atelet_vfs = Vfs::new();
    atelet_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    atelet_vfs.write_file("/certs/ca.key", ca_key_pem);
    cluster
        .spawn(ProcessSpec {
            name: "fake-atelet".to_string(),
            module: ateletsim_mod,
            args: vec![
                "ateletsim".to_string(),
                "--port=21998".to_string(),
                "--relay-port=8086".to_string(),
                "--ca=/certs/ca.crt".to_string(),
                "--ca-key=/certs/ca.key".to_string(),
                "--ateapi-addr=10.96.0.4:443".to_string(),
                "--delay=15ms".to_string(),
                "--fault-pct=15".to_string(),
                "--slow-pct=25".to_string(),
                "--stall-pct=8".to_string(),
                format!("--seed={seed}"),
            ],
            env: vec![],
            vfs: atelet_vfs,
        })
        .unwrap();

    let mut fuzz_vfs = Vfs::new();
    fuzz_vfs.write_file("/certs/ca.crt", env.ca_pem.clone());
    fuzz_vfs.write_file("/certs/client.crt", env.cli_bundle.clone());
    fuzz_vfs.write_file("/certs/client.key", env.cli_bundle.clone());
    cluster
        .spawn(ProcessSpec {
            name: "atefuzz".to_string(),
            module: atefuzz_mod,
            args: vec![
                "atefuzz".to_string(),
                "--addrs=10.96.0.2:443,10.96.0.4:443".to_string(),
                "--relay-addr=10.96.0.5:8086".to_string(),
                "--mode=actor-dst".to_string(),
                format!("--seed={seed}"),
                "--ops=40".to_string(),
            ],
            env: vec![],
            vfs: fuzz_vfs,
        })
        .unwrap();

    // Phase 1: run until worker setup + 3,000 chaos steps, then cold-restart ateapi-1!
    let mut faults_armed = false;
    let mut restart_at = 0u64;
    let mut step_counter = 0u64;
    let steps1 = cluster.run_until(40_000, |c| {
        step_counter += 1;
        pg.poll(&shared);
        if !faults_armed
            && c.proc_stdout("ateapi-1")
                .contains("Starting health HTTP server")
            && c.proc_stdout("ateapi-2")
                .contains("Starting health HTTP server")
        {
            pg.set_xmin_stall_pct(20);
            faults_armed = true;
        }
        if restart_at == 0
            && c.proc_stdout("atefuzz")
                .contains("ACTOR_DST_REGISTERED_WORKERS")
        {
            restart_at = step_counter + 3_000;
        }
        (restart_at > 0 && step_counter >= restart_at)
            || c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_trap("ateapi-1").is_some()
            || c.proc_trap("ateapi-2").is_some()
            || c.proc_trap("fake-atelet").is_some()
    });
    if cluster.proc_exit("atefuzz").is_none() {
        eprintln!("=== 2rep-actor-chaos: cold restarting ateapi-1 at step {steps1} ===");
        cluster.restart("ateapi-1", 1).unwrap();
    }

    // Phase 2: inject a 35s ateapi-2 <-> pgsim partition (past the 30s lease TTL) + heal!
    let mut part_state = 0u8;
    let mut part_heal_ns = 0u64;
    let mut p2_steps = 0u64;
    let steps2 = cluster.run_until(500_000, |c| {
        p2_steps += 1;
        pg.poll(&shared);
        if part_state == 0 && p2_steps == 4_000 {
            shared.lock().unwrap().net.partition("ateapi-2", "pgsim");
            part_heal_ns = c.now_ns() + 35_000_000_000;
            part_state = 1;
            eprintln!("=== 2rep-actor-chaos: partitioned ateapi-2 <-> pgsim (35s virtual) ===");
        } else if part_state == 1 && c.now_ns() >= part_heal_ns {
            shared.lock().unwrap().net.heal("ateapi-2", "pgsim");
            part_state = 2;
            eprintln!("=== 2rep-actor-chaos: healed ateapi-2 <-> pgsim ===");
        }
        c.proc_exit("atefuzz").is_some()
            || c.proc_trap("atefuzz").is_some()
            || c.proc_trap("ateapi-1").is_some()
            || c.proc_trap("ateapi-2").is_some()
            || c.proc_trap("fake-atelet").is_some()
    });

    let fuzz_out = cluster.proc_stdout("atefuzz");
    let fuzz_err = cluster.proc_stderr("atefuzz");
    eprintln!(
        "=== 2rep-actor-chaos seed={seed} steps={} virtual_ms={} pg_queries={} faults={} xmin_stalls={} fuzz_exit={:?} ===\nstdout:\n{fuzz_out}\nstderr:\n{fuzz_err}",
        steps1 + steps2,
        (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000,
        pg.queries_executed,
        pg.faults_injected,
        pg.xmin_stalls_injected,
        cluster.proc_exit("atefuzz"),
    );
    assert!(
        cluster.proc_exit("atefuzz") == Some(0) || cluster.proc_exit("atefuzz") == Some(2),
        "2rep-actor-chaos crashed unexpectedly (exit={:?}):\n{fuzz_out}\n{fuzz_err}",
        cluster.proc_exit("atefuzz"),
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}
