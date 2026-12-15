"""Sequential, timed, direct-Lean build for generated modules.

Lake is the normal build; this exists to measure one module at a time
(wall, CPU, peak RSS of that child, load) with a hard timeout per
module, and to keep exactly one heavy Lean process running.  Modules
are discovered under the given roots, imports are read from the
sources, and targets are built in dependency order.  Nothing here is
trusted: it only invokes Lean.

usage: python3 tools/gen/build.py --build-dir DIR [--root DIR ...]
         [--timeout S] [--csv FILE] [--force] [--require-idle]
         MODULE [MODULE ...]
"""
import argparse
import csv
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$", re.M)


def discover(roots):
    """module name -> (root, source path); first root wins."""
    found = {}
    for root in roots:
        for src in sorted(root.rglob("*.lean")):
            if ".lake" in src.parts:
                continue
            mod = ".".join(src.relative_to(root).with_suffix("").parts)
            found.setdefault(mod, (root, src))
    return found


def order(modules, targets):
    seen, out, stack = set(), [], []

    def visit(mod):
        if mod in seen:
            return
        if mod in stack:
            raise ValueError(f"import cycle through {mod}")
        if mod not in modules:
            return  # Init and other toolchain modules
        stack.append(mod)
        for dep in IMPORT.findall(modules[mod][1].read_text()):
            visit(dep)
        stack.pop()
        seen.add(mod)
        out.append(mod)

    for t in targets:
        if t not in modules:
            raise ValueError(f"unknown module {t}")
        visit(t)
    return out


def other_lean_running():
    me = str(os.getpid())
    for proc in Path("/proc").glob("[0-9]*/cmdline"):
        if proc.parent.name == me:
            continue
        try:
            argv = proc.read_bytes().split(b"\0")
        except OSError:
            continue
        if argv and Path(argv[0].decode(errors="ignore")).name in ("lean", "lake"):
            return proc.parent.name
    return None


def run_timed(cmd, env, timeout):
    """Run one child; return (rc, wall, cpu, peak_kib) from wait4."""
    start = time.time()
    proc = subprocess.Popen(cmd, env=env)
    while True:
        pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if time.time() - start > timeout:
            proc.send_signal(signal.SIGKILL)
            _, status, ru = os.wait4(proc.pid, 0)
            return 124, time.time() - start, ru.ru_utime + ru.ru_stime, ru.ru_maxrss
        time.sleep(0.05)
    rc = os.waitstatus_to_exitcode(status)
    return rc, time.time() - start, ru.ru_utime + ru.ru_stime, ru.ru_maxrss


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", type=Path, required=True)
    ap.add_argument("--root", type=Path, action="append", default=[])
    ap.add_argument("--timeout", type=float, default=1800)
    ap.add_argument("--csv", type=Path)
    ap.add_argument("--force", action="store_true", help="rebuild even if oleans look fresh")
    ap.add_argument("--require-idle", action="store_true",
                    help="refuse to start while another lean/lake process runs")
    ap.add_argument("--lean", default=str(Path.home() / ".elan/bin/lean"))
    ap.add_argument("targets", nargs="+")
    a = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    roots = [r.resolve() for r in (a.root or [repo])]
    if a.require_idle and (pid := other_lean_running()):
        print(f"another lean/lake process is running (pid {pid}); not starting", file=sys.stderr)
        return 3
    modules = discover(roots)
    mods = order(modules, a.targets)
    env = dict(os.environ, LEAN_PATH=str(a.build_dir.resolve()),
               ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")
    rows = []
    for mod in mods:
        root, src = modules[mod]
        olean = a.build_dir / (mod.replace(".", "/") + ".olean")
        deps = [d for d in IMPORT.findall(src.read_text()) if d in modules]
        fresh = (olean.exists() and not a.force
                 and olean.stat().st_mtime >= src.stat().st_mtime
                 and all((a.build_dir / (d.replace(".", "/") + ".olean")).exists()
                         and olean.stat().st_mtime >=
                         (a.build_dir / (d.replace(".", "/") + ".olean")).stat().st_mtime
                         for d in deps))
        if fresh:
            print(f"skip {mod}", flush=True)
            continue
        olean.parent.mkdir(parents=True, exist_ok=True)
        load = os.getloadavg()[0]
        print(f"BUILD {mod} load={load:.2f}", flush=True)
        rc, wall, cpu, peak = run_timed(
            [a.lean, f"--root={root}", "-DwarningAsError=true",
             "-o", str(olean), str(src)], env, a.timeout)
        print(f"RESULT {mod} rc={rc} wall={wall:.3f}s cpu={cpu:.3f}s "
              f"peakKiB={peak} load0={load:.2f}", flush=True)
        rows.append(dict(module=mod, rc=rc, wall_seconds=f"{wall:.3f}",
                         cpu_seconds=f"{cpu:.3f}", peak_child_kib=peak,
                         load1_at_start=f"{load:.2f}"))
        if a.csv:
            new = not a.csv.exists()
            with a.csv.open("a", newline="") as f:
                w = csv.DictWriter(f, fieldnames=list(rows[-1]))
                if new:
                    w.writeheader()
                w.writerow(rows[-1])
        if rc != 0:
            return rc
    print(f"OK {len(rows)} built, {len(mods) - len(rows)} skipped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
