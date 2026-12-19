"""Parallel kernel replay of built modules, one process per module.

Each module goes through tools/q7/Replay.lean: only its imports are
imported, only its own declarations are sent to the kernel.
Resumable: a marker under <build-dir>/.replay/ records the sha256
of the olean that passed AND of tools/q7/Replay.lean (the checker
policy), and a rerun skips a module only when both still hash to
the marker -- mtimes are never trusted, so a rebuilt or corrupted
olean, or any checker-policy change, is always replayed again.  A failure
stops new work, names the module, and exits nonzero.

usage: python3 tools/q7/replay.py --build-dir DIR [--jobs N]
         [--lean PATH] [MODULE ...]     (default: every olean in DIR)
"""
import argparse
import hashlib
import os
import subprocess
import sys
from concurrent.futures import CancelledError, ThreadPoolExecutor, as_completed
from pathlib import Path


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("modules", nargs="*")
    a = ap.parse_args()
    if a.jobs < 1:
        ap.error("--jobs must be at least 1")
    repo = Path(__file__).resolve().parents[2]
    build = a.build_dir.resolve()
    mods = a.modules or sorted(
        ".".join(p.relative_to(build).with_suffix("").parts)
        for p in build.rglob("*.olean"))
    if not mods:
        print(f"no oleans under {build}", file=sys.stderr)
        return 2
    markers = build / ".replay"
    markers.mkdir(exist_ok=True)
    checker = hashlib.sha256(
        (repo / "tools/q7/Replay.lean").read_bytes()).hexdigest()
    env = dict(os.environ, LEAN_PATH=str(build),
               ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")

    def one(mod):
        olean = build / (mod.replace(".", "/") + ".olean")
        if not olean.exists():
            return mod, 2, f"missing olean {olean}"
        digest = hashlib.sha256(olean.read_bytes()).hexdigest()
        marker = markers / (mod + ".ok")
        if marker.exists() and marker.read_text().strip() == f"{checker} {digest}":
            return mod, 0, "skip (marker checker+olean sha256 match)"
        r = subprocess.run([a.lean, "--run", str(repo / "tools/q7/Replay.lean"), mod],
                           env=env, capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip()
        if r.returncode == 0:
            marker.write_text(f"{checker} {digest}\n")
        return mod, r.returncode, out

    done = failed = 0
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futures = {ex.submit(one, m): m for m in mods}
        for fut in as_completed(futures):
            if fut.cancelled():
                continue  # queued work cancelled after a failure, not an error
            try:
                mod, rc, out = fut.result()
            except CancelledError:
                continue
            done += 1
            print(f"[{done}/{len(mods)}] {out}", flush=True)
            if rc != 0:
                failed += 1
                print(f"REPLAY FAILED {mod} rc={rc}; cancelling queued modules",
                      file=sys.stderr, flush=True)
                for f in futures:
                    f.cancel()
    print(f"replay: {done} module(s) attempted, {failed} failed, "
          f"{len(mods)} total")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
