# Instructions for Dots

Full plan: lean/PLAN.md. Contract: Toroidal/Spec.lean, Contract.lean, Interface.lean.

## Rules every agent follows

Paste this block at the top of every agent's instructions. It applies to all three.

1. **Repository.** `saiarung27/toroidal-codes-16` is private. Start from commit `c80c501f411d00467d1b255eb3dd1938e45ec6c4`. The integration branch is `lean-formal`. Each agent works on its own branch (`lean-muse`, `lean-duet`, `lean-dots`) and merges into `lean-formal` by pull request. Never push to `main`.
2. **Ownership.** Each agent edits only the files it owns (listed in its section). To change another agent's file, open an issue-style note in `lean/INTERFACES.md` and wait for that owner.
3. **Existing files stay untouched.** Do not edit `evidence/`, `formal/`, the C++ checkers, the PDFs or the paper sources. They remain the independent cross-check.
4. **Toolchain.** Lean 4.19.0 exactly (`lean-toolchain` = `leanprover/lean4:v4.19.0`). Core Lean only for `Toroidal/Spec.lean`, `Contract.lean`, `Interface.lean`, everything under `Toroidal/Checker/`, and every generated file. Mathlib v4.19.0 (rev `c44e0c8ee63ca166450922a373c7409c5d26b00b`, as in `oeis-a403066`) is allowed only under `Toroidal/Theory/`, and only if a proof truly needs it. Generated files must never import Mathlib.
5. **Forbidden in anything the main theorems depend on:** `sorry`, `admit`, new `axiom`s, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `@[extern]`, `unsafe`, `partial`. Use `decide +kernel` for computation. Raising `maxHeartbeats` or `maxRecDepth` is allowed but must be noted in `lean/timings.csv`.
6. **Commits.** Author every commit as `Sai Arun Gunuganti <saiarung27@users.noreply.github.com>`. No AI co-author trailers. Small commits with plain messages.
7. **Privacy and money.** Do not make the repository public, publish anything, upload files to other services or contact anyone. Do not buy compute or turn on paid runners; ask Sai first.
8. **Status.** At every checkpoint in the schedule, update `lean/STATUS-<agent>.md` with what is done, what is blocked, the next step, and measured build times and memory.
9. **Honesty.** Never mark a deliverable done while it contains a stub. If a design assumption fails, say so in the status file the same hour.

## Your task

You are Dots, one of three agents formalising a computer-assisted theorem in Lean 4.19.0.
First read lean/PLAN.md, sections "Rules every agent follows" and "Frozen contract".
Your area is the pipeline: data generation, build, compute, audit and calibration.
You also review and merge pull requests into lean-formal once CI is green.

CONTEXT
- Repository saiarung27/toroidal-codes-16 (private). Branches lean-formal (integration) and
  lean-dots (yours) already exist, cut from c80c501f411d00467d1b255eb3dd1938e45ec6c4 plus the
  plan commit. lean-formal already holds lean/PLAN.md and the three contract files.
- Certificates: evidence/*.proof, little-endian u16 streams, format in evidence/README.md
  ("Why the certificates prove impossibility"). evidence/7-4-13.proof is restored from
  7-4-13.proof.zst by evidence/restore.sh. evidence/peel.cpp holds the orbit-elimination order
  logic you must port. evidence/second.log has the expected counts.
- Formats: Muse defines PeelData (Toroidal/Peel/Format.lean); Duet defines chunks
  (Toroidal/Checker/Format.lean). Both are posted by Day 0, 23:00.
- The generator is outside the trusted base: anything it gets wrong fails to type-check.
  It must still be deterministic, so output can be compared byte for byte.

FILES YOU OWN
- lakefile.toml, Toroidal.lean (root), .github/workflows/lean.yml
- Toroidal/Spec.lean, Contract.lean, Interface.lean are already on lean-formal. Check their
  sha256 values against lean/PLAN.md; after that, owners edit only their own stubs.
- Toroidal/Witness.lean (lower bounds) and Toroidal/Main.lean (final theorems)
- Toroidal/Gen/** (generated; commit only q=3..6 and q=8; q=7 is generated at build time)
- tools/gen/*.py (Python 3, standard library only), audit/lean.sh, audit/Replay.lean
- lean/INTERFACES.md, lean/timings.csv, lean/STATUS-dots.md
- README section "Lean verification", on Day 2 only

DAY 0 (Mon 14 Dec), BY 23:00
1. On lean-dots add lakefile.toml, a root Toroidal.lean, and a CI job running lake build with
   -DwarningAsError=true (stub warnings allowed only from Interface.lean until Day 2 noon).
   The repository already pins lean-toolchain to leanprover/lean4:v4.19.0. Pin actions by
   SHA and set persist-credentials: false, as in the existing workflow. Merge into
   lean-formal, then tell Muse and Duet the build is ready.
2. Toroidal/Witness.lean: IsCode proofs for the q=7 and q=8 codes and for the q=3..6
   calibration codes (the YES lines in evidence/3-4-2.out, 4-4-4.out, 5-4-6.out, 6-4-12.out),
   each by decide +kernel, plus not IsCode at the next threshold for the q=7 and q=8 codes.

DAY 1 (Tue 15 Dec)
3. 10:00 to 14:00. tools/gen/ reads a .proof file and emits, per anchor: the AdjTable and its
   correctness lemma; the chunks (Duet's format, chunk size from Gate 1); the PeelData (port
   peel.cpp's elimination order); and Anchor.lean proving AnchorExcluded with Muse's theorem.
   Cross-check roots, nodes and third points against evidence/second.log
   (q=8: 2,026 roots, 30,105 nodes, 12,126 third points; q=7: 1,040, 3,990,476 and 6,407).
   Write a sha256 of all generated output to lean/timings.csv.
4. By 18:00 (GATE 2). Toroidal.maxMin3, maxMin4, maxMin5, maxMin6 and maxMin8 build end to
   end; only Muse's reduction may still be a stub. Record wall time, CPU time and peak memory
   per anchor in lean/timings.csv.
5. By 20:00. Send Sai a q=7 compute proposal with numbers (cores, hours, cost), ranked:
   Sai's own machine if it has 8 or more cores and 32 GB; a paid GitHub larger runner (only
   with Sai's approval); or sharded private runners (check the monthly minutes and the 500 MB
   artifact quota first; all chunk .olean files must end up on one machine for the final
   theorem).

DAY 2 (Wed 16 Dec)
6. By 08:00. Start the q=7 build on the agreed machine with lake build -j <cores>, logging the
   time of every chunk. Restart from the last finished chunk if interrupted.
7. audit/lean.sh, modelled on oeis-a403066/audit/verify.sh:
   - fresh build into a temporary directory with -DwarningAsError=true
   - exact axiom lines for maxMin3..maxMin8: each a subset of [propext, Classical.choice,
     Quot.sound]; fail on sorryAx or Lean.ofReduceBool
   - #check output of each maxMin theorem compared with the expected statement text
   - kernel replay (port oeis-a403066/audit/Replay.lean); full replay for q <= 6 and q = 8;
     q=7 replay on the same machine as its build
   - grep: no sorry, admit, axiom, native_decide, implemented_by, extern, unsafe or partial
     anywhere under Toroidal/
   - two planted failures that must fail to build: IsCode c8 20, and the q=8 t=19 chunks
     generated from bad-8-4-19.proof (in Claude's audit bundle toroidal-audit-evidence.zip)
   - the existing bash verify.sh still passes
8. By 20:00. Everything merged on lean-formal. Tag lean-v1-rc. Full log in
   lean/audit-2026-12-16.txt. README section "Lean verification" with a where-to-inspect
   table like oeis-a403066. Hand over for the final check.

REPORT in lean/STATUS-dots.md at Day 0 23:00, Day 1 12:00 and 18:00, Day 2 12:00 and 20:00.
