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
/// `k8ssim` and unmodified `atecontroller` Wasm modules (built once and cached
/// under the temp dir), and the helpers that boot them into a `Cluster`.
struct SimEnv {
    engine: wasmtime::Engine,
    k8ssim_mod: wasmtime::Module,
    atectrl_mod: wasmtime::Module,
    ca_pem: Vec<u8>,
    srv_crt: Vec<u8>,
    srv_key: Vec<u8>,
    cli_bundle: Vec<u8>,
    tmp: PathBuf,
}

fn setup_sim_env(tag: &str) -> SimEnv {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap();
    let k8ssim_dir = repo_root.join("ci-substrate/uatu/k8ssim");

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
    assert!(
        substrate_dir.exists(),
        "expected go.ate.dev/substrate@v1.0.1 at {}",
        substrate_dir.display()
    );

    let tmp = std::env::temp_dir().join(format!("uatu-atectrl-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let base_goroot = String::from_utf8(
        Command::new("go")
            .current_dir(&k8ssim_dir)
            .args(["env", "GOROOT"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let goroot_overlay = tmp.join("goroot-overlay");
    prepare_net_overlay_goroot(std::path::Path::new(base_goroot.trim()), &goroot_overlay);
    let go_bin = goroot_overlay.join("bin/go");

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
        "subjectAltName=IP:10.96.0.1,IP:10.96.0.2,DNS:api.ate-system.svc,DNS:kubernetes.default.svc\nextendedKeyUsage=serverAuth\n",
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
    std::fs::write(certs.join("cli.ext"), "extendedKeyUsage=clientAuth\n").unwrap();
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

    // Prepare temporary wasip1 stubs for the 2 Linux-only files in k8s.io/apiserver's
    // transitive deps (go-systemd/v22/journal and etcd/client/pkg/v3/fileutil) via -modfile.
    let stubs_dir = tmp.join("wasistubs");
    std::fs::create_dir_all(&stubs_dir).unwrap();
    let go_systemd_dst = stubs_dir.join("go-systemd");
    let etcd_pkg_dst = stubs_dir.join("etcd-client-pkg");
    let cp_mod = |src: PathBuf, dst: &std::path::Path| {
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
    cp_mod(
        mod_cache_path.join("github.com/coreos/go-systemd/v22@v22.7.0"),
        &go_systemd_dst,
    );
    std::fs::write(
        go_systemd_dst.join("journal/journal_unix.go"),
        "package journal\nimport \"errors\"\nfunc Enabled() bool { return false }\nfunc Send(message string, priority Priority, vars map[string]string) error { return errors.New(\"unsupported\") }\n",
    )
    .unwrap();
    cp_mod(
        mod_cache_path.join("go.etcd.io/etcd/client/pkg/v3@v3.7.0"),
        &etcd_pkg_dst,
    );
    std::fs::write(
        etcd_pkg_dst.join("fileutil/lock_flock.go"),
        "package fileutil\nimport \"os\"\nfunc flockTryLockFile(path string, flag int, perm os.FileMode) (*LockedFile, error) {\n\tf, err := os.OpenFile(path, flag, perm)\n\tif err != nil { return nil, err }\n\treturn &LockedFile{f}, nil\n}\nfunc flockLockFile(path string, flag int, perm os.FileMode) (*LockedFile, error) { return flockTryLockFile(path, flag, perm) }\n",
    )
    .unwrap();
    let wasi_modfile = tmp.join("go.wasip1.mod");
    let mut go_mod_txt = std::fs::read_to_string(k8ssim_dir.join("go.mod")).unwrap();
    go_mod_txt.push_str(&format!(
        "\nreplace (\n\tgithub.com/coreos/go-systemd/v22 => {}\n\tgo.etcd.io/etcd/client/pkg/v3 => {}\n)\n",
        go_systemd_dst.display(),
        etcd_pkg_dst.display(),
    ));
    std::fs::write(&wasi_modfile, go_mod_txt).unwrap();
    std::fs::copy(k8ssim_dir.join("go.sum"), tmp.join("go.wasip1.sum")).unwrap();

    // Build and cache real k8s.io/apiserver-backed k8ssim-real.wasm + .cwasm,
    // and reuse cached atecontroller.cwasm.
    let cache_dir = std::env::temp_dir().join("uatu-atectrl-cache");
    std::fs::create_dir_all(&cache_dir).unwrap();
    let k8ssim_wasm = cache_dir.join("k8ssim-real.wasm");
    if !k8ssim_wasm.exists() {
        let st = Command::new(&go_bin)
            .current_dir(&k8ssim_dir)
            .env("GOROOT", &goroot_overlay)
            .env("GOTOOLCHAIN", "local")
            .env("GOOS", "wasip1")
            .env("GOARCH", "wasm")
            .args([
                "build",
                &format!("-modfile={}", wasi_modfile.display()),
                "-ldflags=-s -w",
                "-o",
                k8ssim_wasm.to_str().unwrap(),
                ".",
            ])
            .status()
            .unwrap();
        assert!(
            st.success(),
            "building real k8s.io/apiserver k8ssim.wasm failed"
        );
    }

    let atectrl_wasm = cache_dir.join("atecontroller.wasm");
    if !atectrl_wasm.exists() {
        let st = Command::new(&go_bin)
            .current_dir(&substrate_dir)
            .env("GOROOT", &goroot_overlay)
            .env("GOTOOLCHAIN", "local")
            .env("GOOS", "wasip1")
            .env("GOARCH", "wasm")
            .args([
                "build",
                "-ldflags=-s -w",
                "-o",
                atectrl_wasm.to_str().unwrap(),
                "./cmd/atecontroller",
            ])
            .status()
            .unwrap();
        assert!(
            st.success(),
            "building unmodified atecontroller.wasm failed"
        );
    }

    // Compile modules once and reuse across all seeds.
    let engine = Cluster::new_engine().unwrap();
    let k8ssim_cwasm = cache_dir.join("k8ssim-real.cwasm");
    let k8ssim_mod = if k8ssim_cwasm.exists() {
        unsafe { wasmtime::Module::deserialize_file(&engine, &k8ssim_cwasm).unwrap() }
    } else {
        let m = Cluster::compile_file(&engine, &k8ssim_wasm).unwrap();
        std::fs::write(&k8ssim_cwasm, m.serialize().unwrap()).unwrap();
        m
    };
    let atectrl_cwasm = cache_dir.join("atecontroller.cwasm");
    let atectrl_mod = if atectrl_cwasm.exists() {
        unsafe { wasmtime::Module::deserialize_file(&engine, &atectrl_cwasm).unwrap() }
    } else {
        let m = Cluster::compile_file(&engine, &atectrl_wasm).unwrap();
        std::fs::write(&atectrl_cwasm, m.serialize().unwrap()).unwrap();
        m
    };
    SimEnv {
        engine,
        k8ssim_mod,
        atectrl_mod,
        ca_pem,
        srv_crt,
        srv_key,
        cli_bundle,
        tmp,
    }
}

impl SimEnv {
    /// Boots `k8ssim` and waits until both its Kubernetes API (`K8SSIM_READY`)
    /// and ateapi (`ATEAPI_READY`) listeners are up. Returns an error message
    /// if it trapped or exited first.
    fn spawn_k8ssim(
        &self,
        cluster: &mut Cluster,
        env: Vec<(String, String)>,
    ) -> Result<(), String> {
        let mut vfs = Vfs::new();
        vfs.write_file("/certs/ca.crt", self.ca_pem.clone());
        vfs.write_file("/certs/server.crt", self.srv_crt.clone());
        vfs.write_file("/certs/server.key", self.srv_key.clone());
        let mut env = env;
        // etcd's versionpb and ateapi/v1 both register extension 50000 on
        // google.protobuf.MessageOptions while sharing one binary.
        env.push((
            "GOLANG_PROTOBUF_REGISTRATION_CONFLICT".to_string(),
            "warn".to_string(),
        ));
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
            let out = c.proc_stdout("k8ssim");
            (out.contains("K8SSIM_READY") && out.contains("ATEAPI_READY"))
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

    /// Boots the unmodified `cmd/atecontroller` pointed at `k8ssim`.
    fn spawn_atecontroller(&self, cluster: &mut Cluster, log_level: &str) {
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
                name: "atecontroller".to_string(),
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
}

#[test]
#[ignore = "compiles unmodified go.ate.dev/substrate/cmd/atecontroller (~30s)"]
fn unmodified_atecontroller_runs_against_simulated_k8s_in_uatu_cluster() {
    // Smoke test: the chaos scenario with fault injection off, up to Phase 1
    // convergence (WorkerPools reconciled to Deployments, workers registered
    // with ateapi, the pre-seeded orphan worker deleted).
    let env = setup_sim_env("smoke");
    let mut cluster = Cluster::new(env.engine.clone(), 1);
    env.spawn_k8ssim(
        &mut cluster,
        vec![
            ("K8SSIM_SCENARIO".to_string(), "chaos".to_string()),
            ("K8SSIM_FAULT_PCT".to_string(), "0".to_string()),
        ],
    )
    .unwrap();
    env.spawn_atecontroller(&mut cluster, "debug");

    let steps = cluster.run_until(40_000, |c| {
        c.proc_stdout("k8ssim").contains("CHAOS_PHASE1_CONVERGED")
            || c.proc_stdout("k8ssim").contains("INVARIANT_VIOLATION")
            || c.proc_exit("atecontroller").is_some()
            || c.proc_trap("atecontroller").is_some()
            || c.proc_trap("k8ssim").is_some()
    });

    let k8s_out = cluster.proc_stdout("k8ssim");
    eprintln!(
        "=== steps={steps} virtual_elapsed_ms={} ===",
        (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000,
    );
    for name in ["k8ssim", "atecontroller"] {
        eprintln!(
            "{name}: {}",
            cluster.proc_state(name).unwrap().counters_summary()
        );
    }
    let ok = k8s_out.contains("CHAOS_PHASE1_CONVERGED")
        && k8s_out.contains("ATEAPI_RPC method=ListWorkers")
        && cluster.proc_trap("k8ssim").is_none()
        && cluster.proc_trap("atecontroller").is_none()
        && cluster.proc_exit("atecontroller").is_none();
    if !ok {
        eprintln!("=== k8ssim stdout ===\n{k8s_out}");
        eprintln!("=== k8ssim stderr ===\n{}", cluster.proc_stderr("k8ssim"));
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
        "unmodified atecontroller did not converge against k8ssim"
    );

    let _ = std::fs::remove_dir_all(&env.tmp);
}

#[test]
#[ignore = "compiles unmodified atecontroller from module cache and runs multi-seed chaos fuzzing"]
fn unmodified_atecontroller_chaos_invariants_multi_seed() {
    let env = setup_sim_env("chaos");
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
                };

                // 1. Run through Phase 1 convergence (2 pools + ghost orphan cleanup).
                let s1 = cluster.run_until(25_000, |c| {
                    c.proc_stdout("k8ssim").contains("CHAOS_PHASE1_CONVERGED") || done(c)
                });

                // 2. Inject varied network partitions, cold restarts, and combined faults.
                let mut s2 = 0;
                let mut fault_action = "none";
                let delay = 100 + ((seed * 73) % 400) as usize;
                if !done(&cluster) {
                    match seed % 5 {
                        0 => {
                            fault_action = "partition+restart";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .partition("atecontroller", "k8ssim");
                                s2 += cluster.run_until(200, done);
                                cluster
                                    .shared()
                                    .lock()
                                    .unwrap()
                                    .net
                                    .heal("atecontroller", "k8ssim");
                                s2 += cluster.run_until(200, done);
                                if !done(&cluster) {
                                    cluster.restart("atecontroller", 1).unwrap();
                                }
                            }
                        }
                        3 => {
                            fault_action = "restart_atecontroller";
                            s2 += cluster.run_until(delay, done);
                            if !done(&cluster) {
                                cluster.restart("atecontroller", 1).unwrap();
                            }
                        }
                        1 | 4 => {
                            fault_action = "net_partition";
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
                        _ => {}
                    }
                }

                // 3. Run through chaos, convergence, optional SandboxConfig swap, and cleanup.
                let t_s12 = t0.elapsed();
                let s3 = cluster.run_until(400_000, done);
                if std::env::var_os("UATU_TIMING").is_some() {
                    eprintln!(
                        "timing seed={seed} k8ssim_boot={t_boot:?} through_phase2={t_s12:?} total={:?} steps={} | k8ssim {} | atecontroller {}",
                        t0.elapsed(),
                        s1 + s2 + s3,
                        cluster.proc_state("k8ssim").unwrap().counters_summary(),
                        cluster.proc_state("atecontroller").unwrap().counters_summary(),
                    );
                }

                let k8s_out = cluster.proc_stdout("k8ssim");
                let elapsed_ms = (cluster.now_ns() - 1_798_761_600_000_000_000) / 1_000_000;
                let ok = k8s_out.contains("SCENARIO_PASS")
                    && cluster.proc_trap("k8ssim").is_none()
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
                        "=== SEED {seed} FAILED (fault={fault_action} steps={} virtual_ms={elapsed_ms}) ===\n=== k8ssim stdout ===\n{k8s_out}\n=== k8ssim stderr ===\n{}\n=== atecontroller exit={:?} trap={:?} ===\n=== atecontroller stdout ===\n{}\n=== atecontroller stderr ===\n{}",
                        s1 + s2 + s3,
                        cluster.proc_stderr("k8ssim"),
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
