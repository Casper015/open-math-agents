"""Sequential Linux build, one Lean process per module, using the caller's Lake environment."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SPLIT = "SupplierChunks.AuditSplit"
FINAL = "SupplierChunks.Audit"
SPLIT_THEOREM = "OMA.case139_supplier_split"
AUDITS = {SPLIT: [SPLIT_THEOREM], FINAL: [
    SPLIT_THEOREM, "OMA.case139_must_277_or_487", "OMA.case139_triple_split",
    "OMA.ThirdSupplier139.obstruction",
]}

def hash_file(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def module_path(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)

def dependency_order(src, targets):
    done, visiting, ordered = set(), set(), []
    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"cyclic imports at {name}")
        path = src / module_path(name, ".lean")
        content = path.read_text()
        imports = re.findall(r"^import (\S+)\s*$", content, re.M)
        visiting.add(name)
        for dep in imports:
            if dep.startswith("SupplierChunks."):
                visit(dep)
        visiting.remove(name)
        done.add(name)
        ordered.append((name, path, imports))
    for name in targets:
        visit(name)
    return ordered

def atomic_json(path, value):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)

def audit(name, log):
    if name not in AUDITS:
        return {}
    text = log.read_text(errors="replace")
    reports = {}
    for theorem in AUDITS[name]:
        m = re.search(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
        if m:
            axioms = set(filter(None, (x.strip() for x in m[1].split(","))))
        elif re.search(r"'"+re.escape(theorem)+r"' does not depend on any axioms", text):
            axioms = set()
        else:
            raise ValueError(f"missing axiom report for {theorem}")
        if axioms - ALLOWED:
            raise ValueError(f"{theorem}: unexpected axioms {sorted(axioms - ALLOWED)}")
        reports[theorem] = sorted(axioms)
    return reports

def terminate_group(pid, sig):
    try:
        os.killpg(pid, sig)
    except ProcessLookupError:
        pass

def measured_command(argv, cwd, env, log, timeout):
    # wait4 gives the compiler's own peak RSS, separately for every module.
    start = time.monotonic()
    expired = False
    with log.open("wb") as output, subprocess.Popen(
        argv, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
        start_new_session=True,
    ) as child:
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                wall = time.monotonic() - start
                if timeout and wall >= timeout:
                    if not expired:
                        terminate_group(child.pid, signal.SIGTERM)
                        expired = True
                    elif wall >= timeout + 5:
                        terminate_group(child.pid, signal.SIGKILL)
                time.sleep(0.1)
        finally:
            if child.returncode is None:
                terminate_group(child.pid, signal.SIGKILL)
                child.wait()
    code = child.returncode if child.returncode >= 0 else 128 - child.returncode
    rss = usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss
    return dict(exit_code=124 if expired else code, signal=-child.returncode if child.returncode < 0 else None,
                timed_out=expired, wall_seconds=round(time.monotonic()-start, 3), peak_rss_kib=rss)

def build(src, out, ordered, lean, env, job_key, external, timeout):
    lib, logs, state = out/"lib", out/"logs", out/"state"
    for directory in (lib, logs, state):
        directory.mkdir(parents=True, exist_ok=True)
    keys = dict(external)
    fresh = 0
    for i, (name, path, imports) in enumerate(ordered, 1):
        key = hashlib.sha256(json.dumps(
            [job_key, name, hash_file(path), [keys[d] for d in imports]],
            separators=(",", ":")).encode()).hexdigest()
        keys[name] = key
        target = lib/module_path(name, ".olean")
        marker = state/(name+".json")
        previous = json.loads(marker.read_text()) if marker.is_file() else {}
        artifacts = previous.get("files", {})
        if (name not in AUDITS and previous.get("key")==key and target.name in artifacts
            and all((target.parent/f).is_file() and hash_file(target.parent/f)==h for f,h in artifacts.items())):
            continue
        log = logs/(name+".log")
        print(f"[{i}/{len(ordered)}] {name}", flush=True)
        atomic_json(out/"status.json", dict(status="running", module=name, log=str(log)))
        fresh += 1
        with tempfile.TemporaryDirectory(dir=out, prefix="stage-") as scratch:
            tmp = Path(scratch)/target.name
            stats = measured_command([str(lean), "-j1", "-o", str(tmp), str(path.relative_to(src))],
                                     src, env, log, timeout)
            stats.update(module=name, log=str(log), key=key)
            reason = ""
            if not stats["exit_code"]:
                try:
                    if not tmp.is_file() or tmp.stat().st_size == 0:
                        raise ValueError("compiler did not produce the requested olean")
                    stats["axioms"] = audit(name, log)
                except ValueError as error:
                    reason = str(error)
                    stats["exit_code"] = 65
            with (out/"metrics.jsonl").open("a") as stream:
                stream.write(json.dumps(stats)+"\n")
            print(f"  exit={stats['exit_code']} wall={stats['wall_seconds']:.1f}s "
                  f"peak_RSS={stats['peak_rss_kib']/1024:.1f} MiB", flush=True)
            if stats["exit_code"]:
                log_tail = "\n".join(log.read_text(errors="replace").splitlines()[-12:])
                print(f"Stopped on {name}. {reason}\n{log_tail}", file=sys.stderr)
                atomic_json(out/"status.json", dict(stats, status="failed", reason=reason))
                return stats["exit_code"]
            target.parent.mkdir(parents=True,exist_ok=True)
            outputs = {f.name:hash_file(f) for f in Path(scratch).iterdir() if f.is_file()}
            for f in outputs:
                (Path(scratch)/f).replace(target.parent/f)
            for obsolete in artifacts.keys()-outputs.keys():
                (target.parent/obsolete).unlink(missing_ok=True)
            atomic_json(marker, dict(key=key, files=outputs))
    msg=dict(status="passed", last_module=ordered[-1][0], stages=len(ordered),
             compiled=fresh, reused=len(ordered)-fresh)
    atomic_json(out/"status.json",msg)
    print(f"Passed {msg['last_module']}. Compiled {fresh}, reused {msg['reused']}.",flush=True)
    return 0

class Stopped(Exception):
    def __init__(self, sig):
        self.sig = sig

def stop(sig, _frame):
    raise Stopped(sig)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target",nargs="?",default="all",choices=["split","all"])
    parser.add_argument("--plan",action="store_true",help="list module order without starting a compiler")
    args=parser.parse_args()
    targets=[SPLIT] if args.target=="split" else [SPLIT,FINAL]
    src=ROOT/"src"
    ordered=dependency_order(src,targets)
    if args.plan:
        print("\n".join(name for name,_,_ in ordered))
        return 0
    timeout=float(os.getenv("STAGE_TIMEOUT","1800"))
    if timeout < 0:
        raise ValueError("STAGE_TIMEOUT must be nonnegative (zero disables the per-stage timeout)")
    out=Path(os.getenv("CHUNK_BUILD_DIR",str(ROOT/".build"))).resolve()
    out.mkdir(parents=True,exist_ok=True)
    with (out/"lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit(f"Another runner holds {out}/lock")
        # Resolve Lake's paths while still in the formal-conjectures directory.
        prefix=Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip()).resolve()
        lean=prefix/"bin/lean"
        search=[Path(p).resolve() for p in os.getenv("LEAN_PATH","").split(os.pathsep) if p]
        search.append(prefix/"lib/lean")
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out/"lib",*search])),LEAN_NUM_THREADS="1")
        externals={d for _,_,imports in ordered for d in imports if not d.startswith("SupplierChunks.")}
        external={}
        for d in sorted(externals):
            rel=module_path(d,".olean")
            file=next((folder/rel for folder in search if (folder/rel).is_file()),None)
            if not file:
                raise SystemExit(f"Missing pinned dependency {d}; checked Lake's LEAN_PATH")
            external[d]=str(file)+":"+hash_file(file)
        version=subprocess.check_output([str(lean),"--version"],text=True).strip()
        print(version,flush=True)
        key=json.dumps([str(prefix),version,hash_file(lean),"-j1",str(Path.cwd())])
        signal.signal(signal.SIGTERM, stop)
        signal.signal(signal.SIGINT, stop)
        try:
            return build(src,out,ordered,lean,env,key,external,timeout)
        except Stopped as error:
            progress = out/"status.json"
            details = json.loads(progress.read_text()) if progress.is_file() else {}
            atomic_json(progress,dict(details,status="interrupted",signal=error.sig))
            return 128 + error.sig

if __name__=="__main__":
    sys.exit(main())
