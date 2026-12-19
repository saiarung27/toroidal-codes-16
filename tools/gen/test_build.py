"""Tests for build.py's scheduler.  Stdlib only, fast, no repo modules.

Most tests drive a fake Lean (a small script that sleeps, burns CPU or
fails on directives in the source, records its start/end, and writes
the olean it was asked for): that is the honest way to test scheduling,
concurrency bounds and timing attribution, none of which depend on
elaboration.  One test builds two tiny modules with the real Lean when
a binary is available, and is skipped otherwise.

usage: python3 tools/gen/test_build.py [-v]
"""
import csv
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build as B  # noqa: E402

FAKE_LEAN = r'''
import json, os, re, sys, time
from pathlib import Path
start = time.time()
args = sys.argv[1:]
olean = Path(args[args.index("-o") + 1])
src = Path(args[-1])
text = src.read_text()
def directive(name, default=0.0):
    m = re.search(rf"(?:^|\s){name}=([0-9.]+)", text, re.M)
    return float(m.group(1)) if m else default
time.sleep(directive("sleep"))
# busy is CPU seconds, not wall: on a loaded or CPU-capped machine a
# wall-clock spin accrues far less CPU than its duration.
end_busy = time.process_time() + directive("busy")
while time.process_time() < end_busy:
    pass
rc = int(directive("fail"))
if rc == 0:
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"fake olean for " + src.name.encode())
log = Path(os.environ["FAKE_LEAN_DIR"])
log.mkdir(parents=True, exist_ok=True)
(log / (olean.stem + ".json")).write_text(json.dumps(
    {"module_file": str(olean), "start": start, "end": time.time(), "rc": rc}))
sys.exit(rc)
'''


def max_overlap(runs):
    events = sorted([(r["start"], 1) for r in runs.values()]
                    + [(r["end"], -1) for r in runs.values()],
                    key=lambda e: (e[0], e[1]))
    cur = best = 0
    for _, delta in events:
        cur += delta
        best = max(best, cur)
    return best


class BuildTest(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="build-test-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.root = self.tmp / "src"
        self.out = self.tmp / "out"
        self.root.mkdir()
        self.fake = self.tmp / "fake-lean"
        self.fake.write_text(f"#!{sys.executable}\n" + FAKE_LEAN)
        self.fake.chmod(0o755)
        self.runs = 0

    def module(self, mod, imports=(), directives=""):
        path = self.root / (mod.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(f"import {i}\n" for i in imports)
                        + (f"-- {directives}\n" if directives else "")
                        + "theorem t : True := trivial\n")
        return path

    def run_build(self, targets, *extra, lean=None):
        """Run build.py; return (process, {olean stem: fake-Lean record})."""
        self.runs += 1
        log = self.tmp / f"fake-log-{self.runs}"
        env = dict(os.environ, FAKE_LEAN_DIR=str(log))
        proc = subprocess.run(
            [sys.executable, str(Path(B.__file__)), "--build-dir", str(self.out),
             "--root", str(self.root), "--lean", str(lean or self.fake),
             *extra, *targets],
            capture_output=True, text=True, env=env, timeout=300)
        runs = {p.stem: json.loads(p.read_text()) for p in log.glob("*.json")} \
            if log.exists() else {}
        return proc, runs

    def diamond(self, sleep=0.4):
        self.module("P.Base")
        for name in "ABCD":
            self.module(f"P.{name}", ["P.Base"], f"sleep={sleep}")
        self.module("P.Top", [f"P.{n}" for n in "ABCD"])

    def test_parallel_bound_concurrency_and_dependency_order(self):
        self.diamond()
        csv_file = self.tmp / "timings.csv"
        proc, runs = self.run_build(["P.Top"], "--jobs", "2", "--csv", str(csv_file))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(set(runs), {"Base", "A", "B", "C", "D", "Top"})
        # Actually concurrent, and never more than --jobs.
        self.assertEqual(max_overlap(runs), 2)
        for name in "ABCD":
            self.assertLessEqual(runs["Base"]["end"], runs[name]["start"])
            self.assertLessEqual(runs[name]["end"], runs["Top"]["start"])
        self.assertIn("OK 6 built, 0 skipped", proc.stdout)
        with csv_file.open(newline="") as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(rows), 6)
        self.assertEqual({r["module"] for r in rows},
                         {"P.Base", "P.A", "P.B", "P.C", "P.D", "P.Top"})
        self.assertTrue(all(int(r["peak_child_kib"]) > 0 for r in rows))
        self.assertEqual(csv_file.read_text().count("module,rc,"), 1)

    def test_jobs1_is_the_sequential_build(self):
        self.diamond(sleep=0.05)
        proc, runs = self.run_build(["P.Top"])  # default --jobs 1
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(max_overlap(runs), 1)
        lines = [line.split(" load")[0].split(" rc=")[0]
                 for line in proc.stdout.splitlines()]
        expected = []
        for mod in ["P.Base", "P.A", "P.B", "P.C", "P.D", "P.Top"]:
            expected += [f"BUILD {mod}", f"RESULT {mod}"]
        self.assertEqual(lines, expected + ["OK 6 built, 0 skipped"])

    def test_resume_skips_fresh_oleans(self):
        self.diamond(sleep=0.02)
        proc, _ = self.run_build(["P.Top"], "--jobs", "3")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        proc, runs = self.run_build(["P.Top"], "--jobs", "3")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(runs, {})
        self.assertIn("OK 0 built, 6 skipped", proc.stdout)

    def test_rebuilt_dependency_forces_dependent_despite_mtimes(self):
        base = self.module("P.Base")
        self.module("P.Top", ["P.Base"])
        proc, _ = self.run_build(["P.Top"], "--jobs", "2")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        # Dependent olean far in the future: mtimes alone call it fresh
        # even after Base is rebuilt.  The rebuilt set must overrule.
        top_olean = self.out / "P/Top.olean"
        future = top_olean.stat().st_mtime + 7200
        os.utime(top_olean, (future, future))
        newer = (self.out / "P/Base.olean").stat().st_mtime + 5
        os.utime(base, (newer, newer))
        proc, runs = self.run_build(["P.Top"], "--jobs", "2")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(set(runs), {"Base", "Top"})

    def test_failure_stops_launching_and_names_the_module(self):
        self.module("P.F", directives="sleep=0.2 fail=7")
        self.module("P.X", directives="sleep=0.6")
        self.module("P.Y")
        self.module("P.Z")
        self.module("P.Top", ["P.F", "P.X", "P.Y", "P.Z"])
        csv_file = self.tmp / "timings.csv"
        proc, runs = self.run_build(["P.Top"], "--jobs", "2", "--csv", str(csv_file))
        self.assertEqual(proc.returncode, 7, proc.stdout + proc.stderr)
        # F failed, X was already running and finished, nothing new launched.
        self.assertEqual(set(runs), {"F", "X"})
        self.assertIn("FAILED P.F rc=7", proc.stderr)
        self.assertNotIn("OK ", proc.stdout)
        with csv_file.open(newline="") as f:
            self.assertEqual({r["module"] for r in csv.DictReader(f)}, {"P.F", "P.X"})

    def test_cpu_is_attributed_to_the_right_child(self):
        self.module("P.Busy", directives="busy=0.4")
        self.module("P.Idle", directives="sleep=1.0")
        self.module("P.Top", ["P.Busy", "P.Idle"])
        csv_file = self.tmp / "timings.csv"
        proc, _ = self.run_build(["P.Top"], "--jobs", "2", "--csv", str(csv_file))
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        with csv_file.open(newline="") as f:
            cpu = {r["module"]: float(r["cpu_seconds"]) for r in csv.DictReader(f)}
        self.assertGreater(cpu["P.Busy"], 0.3)
        self.assertLess(cpu["P.Idle"], 0.2)

    def test_jobs_must_be_positive(self):
        self.module("P.A")
        proc, runs = self.run_build(["P.A"], "--jobs", "0")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(runs, {})

    def test_deep_chain_order_and_cycle(self):
        n = 3000
        for i in range(n):
            self.module(f"C.M{i:04d}", [f"C.M{i - 1:04d}"] if i else [])
        modules = B.discover([self.root])
        mods = B.order(modules, [f"C.M{n - 1:04d}"])
        self.assertEqual(mods, [f"C.M{i:04d}" for i in range(n)])
        self.module("C.M0000", [f"C.M{n - 1:04d}"])
        with self.assertRaisesRegex(ValueError, "import cycle"):
            B.order(B.discover([self.root]), ["C.M0000"])

    def test_order_matches_the_old_recursive_walk(self):
        graph = {"P.Top": ["P.A", "P.B", "P.A"], "P.A": ["P.C", "P.D"],
                 "P.B": ["P.D", "Init"], "P.C": ["P.D"], "P.D": [],
                 "P.Other": ["P.B"]}
        for mod, imports in graph.items():
            self.module(mod, imports)
        modules = B.discover([self.root])

        def recursive(targets):  # the pre---jobs implementation, verbatim in shape
            seen, out, stack = set(), [], []

            def visit(mod):
                if mod in seen:
                    return
                if mod in stack:
                    raise ValueError(f"import cycle through {mod}")
                if mod not in modules:
                    return
                stack.append(mod)
                for dep in B.IMPORT.findall(modules[mod][1].read_text()):
                    visit(dep)
                stack.pop()
                seen.add(mod)
                out.append(mod)

            for t in targets:
                visit(t)
            return out

        for targets in (["P.Top"], ["P.Other", "P.Top"], ["P.D", "P.Top"]):
            self.assertEqual(B.order(modules, targets), recursive(targets))

    def test_timeout_kills_that_child(self):
        self.module("P.Slow", directives="sleep=5")
        proc, _ = self.run_build(["P.Slow"], "--timeout", "0.3")
        self.assertEqual(proc.returncode, 124, proc.stdout + proc.stderr)
        self.assertIn("FAILED P.Slow rc=124", proc.stderr)

    def test_require_idle_refuses_while_lean_runs(self):
        if not Path("/bin/sleep").exists():
            self.skipTest("no /bin/sleep to stand in for a lean process")
        impostor = self.tmp / "lean"
        shutil.copy("/bin/sleep", impostor)
        child = subprocess.Popen([str(impostor), "10"])
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        self.module("P.A")
        proc, runs = self.run_build(["P.A"], "--require-idle")
        self.assertEqual(proc.returncode, 3, proc.stdout + proc.stderr)
        self.assertEqual(runs, {})

    def test_real_lean_tiny_build(self):
        lean = os.environ.get("LEAN") or str(Path.home() / ".elan/bin/lean")
        if not Path(lean).exists():
            lean = shutil.which("lean")
        if not lean:
            self.skipTest("no Lean binary")
        (self.root / "R").mkdir()
        (self.root / "R/Base.lean").write_text("theorem base_ok : 1 + 1 = 2 := rfl\n")
        (self.root / "R/Top.lean").write_text(
            "import R.Base\ntheorem top_ok : 1 + 1 = 2 := base_ok\n")
        proc, _ = self.run_build(["R.Top"], "--jobs", "2", "--timeout", "120", lean=lean)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertTrue((self.out / "R/Base.olean").exists())
        self.assertTrue((self.out / "R/Top.olean").exists())
        proc, _ = self.run_build(["R.Top"], "--jobs", "2", lean=lean)
        self.assertIn("OK 0 built, 2 skipped", proc.stdout)


if __name__ == "__main__":
    unittest.main()
