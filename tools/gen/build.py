"""Timed, direct-Lean build for generated modules, sequential or parallel.

Lake is the normal build; this exists to measure one module at a time
(wall, CPU, peak RSS of that child, load) with a hard timeout per
module.  With the default --jobs 1 it keeps exactly one heavy Lean
process running, in the same order and with the same stdout as the
original sequential build.  --jobs N runs a true DAG scheduler: a
module starts only after every module it imports has been built or
skipped, at most N Lean children run at once, and ready modules are
taken in the original dependency order.  Modules are discovered under
the given roots, imports are read from the sources, and targets are
built in dependency order.  Nothing here is trusted: it only invokes
Lean.

Failure modes, and what is done about each:

- Deep import chains (q = 7 chunk groups chain module to module,
  with no small bound on the depth): the dependency walk is
  iterative, so Python's recursion limit is irrelevant.  Import cycles are still reported by name.
- Stale olean that looks fresh: mtimes alone lie when a dependency is
  rebuilt in this run but the dependent's olean carries a later
  (e.g. future or coarse-grained) mtime.  Any module whose direct
  dependency was rebuilt this run is rebuilt too, which propagates
  transitively because each intermediate module rebuilds in turn.
  Otherwise the original freshness rule stands: olean present, at
  least as new as the source and as every dependency olean.  An edit
  that leaves the source mtime unchanged or older is still invisible;
  --force is the escape hatch.
- Timing attribution under parallelism: each child is reaped with
  wait4 on its own pid in its own thread, never RUSAGE_CHILDREN, so
  CPU and peak RSS belong to that module alone.
- A module fails: no new work is launched, children already running
  are allowed to finish (their oleans are valid and make the rerun
  cheaper), every failure is named on stderr, and the exit code is
  the first failure's nonzero code.  A child that cannot even be
  started (missing Lean binary) is a failure of that module, exit
  127, not a lost thread exception.
- Racy bookkeeping: worker threads only run Lean and report through a
  queue; all printing, CSV writes and scheduler state live in the
  main thread.  The children's own diagnostics still inherit stdout
  and stderr, so under --jobs > 1 Lean error output from concurrent
  modules can interleave; the RESULT and FAILED lines name the module
  and its code.
- Memory: --jobs multiplies peak RSS.  Measured generated modules
  peak at several GiB each, so N is the caller's budget decision, not
  something this script guesses from the CPU count.
- Timeout: the per-module timeout SIGKILLs that Lean child (Lean is a
  single process here) and reports rc 124; other running modules are
  unaffected except that the failure stops new launches.
- --require-idle is a preflight check only: it refuses to start while
  another lean/lake process runs, and does not police the machine
  afterwards (its own children would trip it).

usage: python3 tools/gen/build.py --build-dir DIR [--root DIR ...]
         [--timeout S] [--csv FILE] [--force] [--require-idle]
         [--jobs N] MODULE [MODULE ...]
"""
import argparse
import csv
import heapq
import os
import queue
import re
import signal
import subprocess
import sys
import threading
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


def _imports(modules, mod):
    """Local imports of one module, source order, duplicates dropped."""
    deps, seen = [], set()
    for dep in IMPORT.findall(modules[mod][1].read_text()):
        if dep in modules and dep not in seen:
            seen.add(dep)
            deps.append(dep)
    return deps


def _graph(modules, targets):
    """(modules in dependency order, module -> local dependencies).

    Iterative postorder DFS: exactly the order the old recursive walk
    produced (imports in source order, targets in argument order,
    toolchain modules ignored), with no recursion limit on chain
    depth.  Each source in the closure is read once.
    """
    seen, out, deps = set(), [], {}
    for t in targets:
        if t not in modules:
            raise ValueError(f"unknown module {t}")
        if t in seen:
            continue
        deps[t] = _imports(modules, t)
        frames, on_stack = [(t, iter(deps[t]))], {t}
        while frames:
            mod, pending = frames[-1]
            descended = False
            for dep in pending:
                if dep in seen:
                    continue
                if dep in on_stack:
                    raise ValueError(f"import cycle through {dep}")
                deps[dep] = _imports(modules, dep)
                frames.append((dep, iter(deps[dep])))
                on_stack.add(dep)
                descended = True
                break
            if not descended:
                frames.pop()
                on_stack.remove(mod)
                seen.add(mod)
                out.append(mod)
    return out, deps


def order(modules, targets):
    return _graph(modules, targets)[0]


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
    """Run one child; return (rc, wall, cpu, peak_kib) from wait4.

    wait4 is called on this child's pid only, so the rusage is this
    module's even when other children run concurrently.
    """
    start = time.time()
    proc = subprocess.Popen(cmd, env=env)
    while True:
        pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if time.time() - start > timeout:
            proc.send_signal(signal.SIGKILL)
            _, status, ru = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            return 124, time.time() - start, ru.ru_utime + ru.ru_stime, ru.ru_maxrss
        time.sleep(0.05)
    rc = os.waitstatus_to_exitcode(status)
    proc.returncode = rc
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
    ap.add_argument("--jobs", type=int, default=1,
                    help="at most N Lean children at once (default 1; "
                         "each can peak at several GiB, so N is a memory budget)")
    ap.add_argument("--lean", default=str(Path.home() / ".elan/bin/lean"))
    ap.add_argument("targets", nargs="+")
    a = ap.parse_args()
    if a.jobs < 1:
        ap.error("--jobs must be at least 1")
    repo = Path(__file__).resolve().parents[2]
    roots = [r.resolve() for r in (a.root or [repo])]
    if a.require_idle and (pid := other_lean_running()):
        print(f"another lean/lake process is running (pid {pid}); not starting", file=sys.stderr)
        return 3
    modules = discover(roots)
    mods, deps = _graph(modules, a.targets)
    env = dict(os.environ, LEAN_PATH=str(a.build_dir.resolve()),
               ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")

    def olean_of(mod):
        return a.build_dir / (mod.replace(".", "/") + ".olean")

    rows = []
    rebuilt = set()
    failures = []  # (module, rc), in completion order
    index = {mod: i for i, mod in enumerate(mods)}
    waiting = {mod: len(deps[mod]) for mod in mods}
    dependents = {mod: [] for mod in mods}
    for mod in mods:
        for dep in deps[mod]:
            dependents[dep].append(mod)
    ready = [(index[mod], mod) for mod in mods if not waiting[mod]]
    heapq.heapify(ready)
    done = queue.Queue()
    running = {}
    finished = 0

    def complete(mod):
        nonlocal finished
        finished += 1
        for dependent in dependents[mod]:
            waiting[dependent] -= 1
            if not waiting[dependent]:
                heapq.heappush(ready, (index[dependent], dependent))

    def worker(mod, cmd):
        try:
            done.put((mod, run_timed(cmd, env, a.timeout), None))
        except Exception as exc:  # e.g. Lean binary missing
            done.put((mod, None, exc))

    while finished < len(mods):
        # Dispatch only into a free slot, skips included: with --jobs 1
        # this is the old sequential loop, line for line.  A skip is
        # decided only once every dependency has finished, so the
        # rebuilt set it consults is final for that module.
        while ready and len(running) < a.jobs and not failures:
            _, mod = heapq.heappop(ready)
            root, src = modules[mod]
            olean = olean_of(mod)
            fresh = (olean.exists() and not a.force
                     and not any(d in rebuilt for d in deps[mod])
                     and olean.stat().st_mtime >= src.stat().st_mtime
                     and all(olean_of(d).exists()
                             and olean.stat().st_mtime >= olean_of(d).stat().st_mtime
                             for d in deps[mod]))
            if fresh:
                print(f"skip {mod}", flush=True)
                complete(mod)
                continue
            olean.parent.mkdir(parents=True, exist_ok=True)
            load = os.getloadavg()[0]
            print(f"BUILD {mod} load={load:.2f}", flush=True)
            running[mod] = load
            threading.Thread(
                target=worker, daemon=True,
                args=(mod, [a.lean, f"--root={root}", "-DwarningAsError=true",
                            "-o", str(olean), str(src)])).start()
        if not running:
            break  # a failure stopped dispatch, or nothing is left
        mod, result, exc = done.get()
        load = running.pop(mod)
        if exc is not None:
            print(f"FAILED {mod}: {exc!r}", file=sys.stderr, flush=True)
            failures.append((mod, 127))
            complete(mod)
            continue
        rc, wall, cpu, peak = result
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
            print(f"FAILED {mod} rc={rc}", file=sys.stderr, flush=True)
            failures.append((mod, rc))
        else:
            rebuilt.add(mod)
        complete(mod)
    if failures:
        return failures[0][1]
    if finished < len(mods):  # unreachable: _graph rejects cycles
        raise RuntimeError(f"scheduler stalled with {len(mods) - finished} modules left")
    print(f"OK {len(rows)} built, {len(mods) - len(rows)} skipped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
