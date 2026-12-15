"""Real tests for Replay.lean: a good module passes, a planted
ill-typed olean (theorem False := Unit.unit, written with
saveModuleData so no kernel ever saw it) is rejected by the kernel,
and replay.py markers skip only an unchanged olean.

usage: python3 tools/q7/test_replay.py [--lean PATH]
"""
import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

MKBAD = """
import Lean.Environment
open Lean
def main (args : List String) : IO UInt32 := do
  let [out] := args | return 2
  let ci : ConstantInfo := .thmInfo
    { name := `Bad.falseThm, levelParams := [],
      type := .const `False [], value := .const `Unit.unit [] }
  let data : ModuleData :=
    { imports := #[{ module := `Init }], constNames := #[`Bad.falseThm],
      constants := #[ci], extraConstNames := #[], entries := #[] }
  saveModuleData out `Bad data
  return 0
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=str(Path.home() / ".elan/bin/lean"))
    a = ap.parse_args()
    repo = Path(__file__).resolve().parents[2]
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        (td / "Good.lean").write_text(
            "theorem goodThm : 2 + 2 = 4 := by decide +kernel\n"
            "def goodDef : Nat := 41 + 1\n")
        subprocess.run([a.lean, f"--root={td}", "-o", str(td / "Good.olean"),
                        str(td / "Good.lean")], check=True, env=env)
        (td / "MkBad.lean").write_text(MKBAD)
        subprocess.run([a.lean, "--run", str(td / "MkBad.lean"),
                        str(td / "Bad.olean")], check=True, env=env)

        def replay(*mods):
            return subprocess.run(
                [sys.executable, str(repo / "tools/q7/replay.py"),
                 "--build-dir", str(td), "--jobs", "2", "--lean", a.lean, *mods],
                capture_output=True, text=True, env=env)

        r = replay("Good")
        assert r.returncode == 0 and "REPLAY OK Good" in r.stdout, r.stdout + r.stderr
        print("good module replays:", r.stdout.strip().splitlines()[0])
        r = replay("Good")
        assert r.returncode == 0 and "skip (marker" in r.stdout, r.stdout
        print("unchanged olean skipped by sha256 marker")
        r = replay("Bad")
        assert r.returncode != 0 and "declaration type mismatch" in r.stdout, \
            r.stdout + r.stderr
        print("planted False := Unit.unit rejected by the kernel")
        # A changed olean must not hide behind its old marker.
        (td / "Good.olean").write_bytes((td / "Bad.olean").read_bytes())
        r = replay("Good")
        assert r.returncode != 0, r.stdout + r.stderr
        print("changed olean replayed again and rejected")
    print("test_replay: all passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
