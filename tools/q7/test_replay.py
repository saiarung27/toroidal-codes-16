"""Real tests for Replay.lean: a good module passes, a planted
ill-typed olean (theorem False := Unit.unit, written with
saveModuleData so no kernel ever saw it) is rejected by the kernel,
and replay.py markers skip only an unchanged olean.

Compiler auxiliaries (2026-12-16 q = 7 audit failure): a module whose
List.foldl specialization emits an unsafe `._at.`/`._spec_1` axiom
passes with the skipped names printed, while user-authored unsafe,
private unsafe, partial, axiom, and sorry modules are each rejected.
So are `unsafe axiom Foo._x : False` and a bare `Foo._spec_1` unsafe
axiom without `._at.` (2026-12-18 review: Lean does allow
leading-underscore names).  Markers record the checker hash too, so
a stale-policy or legacy olean-only marker never skips.
A failure with queued modules exits cleanly, no CancelledError.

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

        def replay(*mods, jobs="2"):
            return subprocess.run(
                [sys.executable, str(repo / "tools/q7/replay.py"),
                 "--build-dir", str(td), "--jobs", jobs, "--lean", a.lean, *mods],
                capture_output=True, text=True, env=env)

        fixtures = {
            "Spec": "def specUser (xs : List Nat) : Nat :=\n"
                    "  xs.foldl (fun a b => a + b * 3) 0\n",
            "UserUnsafe": "unsafe def userUnsafe : Nat := 1\n",
            "PrivUnsafe": "private unsafe def privUnsafe : Nat := 2\n",
            "UserPartial": "partial def userPartial (n : Nat) : Nat := userPartial n\n",
            "UserAxiom": "axiom userAxiom : False\n",
            "UserSorry": "theorem userSorry : False := sorry\n",
            "UnderscoreAxiom": "namespace Foo\nunsafe axiom _x : False\nend Foo\n",
            "SpecAxiomNoAt": "namespace Foo\nunsafe axiom _spec_1 : False\nend Foo\n",
        }
        for name, src in fixtures.items():
            (td / f"{name}.lean").write_text(src)
            subprocess.run([a.lean, f"--root={td}", "-o", str(td / f"{name}.olean"),
                            str(td / f"{name}.lean")],
                           check=True, env=env, capture_output=True)

        r = replay("Good")
        assert r.returncode == 0 and "REPLAY OK Good" in r.stdout, r.stdout + r.stderr
        print("good module replays:", r.stdout.strip().splitlines()[0])
        r = replay("Good")
        assert r.returncode == 0 and "skip (marker" in r.stdout, r.stdout
        print("unchanged olean skipped by sha256 marker")
        # A marker from an older checker policy must not skip.
        marker = td / ".replay" / "Good.ok"
        marker.write_text("0" * 64 + " " + marker.read_text().split()[1] + "\n")
        r = replay("Good")
        assert r.returncode == 0 and "REPLAY OK Good" in r.stdout \
            and "skip (marker" not in r.stdout, r.stdout + r.stderr
        print("stale-checker marker replayed again, not skipped")
        # A pre-policy marker (olean hash only) must not skip either.
        marker.write_text(marker.read_text().split()[1] + "\n")
        r = replay("Good")
        assert r.returncode == 0 and "REPLAY OK Good" in r.stdout \
            and "skip (marker" not in r.stdout, r.stdout + r.stderr
        print("legacy olean-only marker replayed again, not skipped")
        r = replay("Bad")
        assert r.returncode != 0 and "declaration type mismatch" in r.stdout, \
            r.stdout + r.stderr
        print("planted False := Unit.unit rejected by the kernel")
        # A changed olean must not hide behind its old marker.
        (td / "Good.olean").write_bytes((td / "Bad.olean").read_bytes())
        r = replay("Good")
        assert r.returncode != 0, r.stdout + r.stderr
        print("changed olean replayed again and rejected")
        r = replay("Spec")
        assert r.returncode == 0 and "_spec_1" in r.stdout \
            and "skipped=[" in r.stdout, r.stdout + r.stderr
        print("compiler _spec auxiliary skipped and named:", r.stdout.strip().splitlines()[0])
        for name, needle in [("UserUnsafe", "not a known compiler auxiliary"),
                             ("PrivUnsafe", "not a known compiler auxiliary"),
                             ("UnderscoreAxiom", "own unsafe axiom"),
                             ("SpecAxiomNoAt", "own unsafe axiom"),
                             ("UserPartial", "own opaque"),
                             ("UserAxiom", "own safe axiom"),
                             ("UserSorry", "forbidden reference sorryAx")]:
            r = replay(name)
            assert r.returncode != 0 and needle in r.stdout + r.stderr, \
                (name, r.stdout + r.stderr)
            print(f"{name} rejected: {needle}")
        # Failure with work still queued: clean nonzero, no traceback.
        r = replay("Bad", "Spec", "UserUnsafe", "UserAxiom", jobs="1")
        assert r.returncode == 1 and "CancelledError" not in r.stdout + r.stderr \
            and "Traceback" not in r.stdout + r.stderr, r.stdout + r.stderr
        print("queued cancellation exits cleanly")
    print("test_replay: all passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
