# q = 7 result, 2026-12-16

Build complete on one VM, Lean 4.19.0, core library only, from
`b18a1bb` as-is; the replay-tooling fix came after the build. No proof
source, generated tree, Spec, or Contract file changed.

```text
19,380 / 19,380 modules built, every build row rc=0
Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12
'Toroidal.maxMin7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

That is: among 16-word codes in Z_7^4 under squared toroidal
distance, the best possible minimum distance is 12. A witness code
achieves 12, and the generated anchor exclusions (18 anchors, 1,040
roots, 3,990,476 nodes, 341,758,564 placements; tree sha256 in
`lean/timings.csv`) rule out 13, with every certificate recomputed
by the Lean checkers in the kernel. No C++ is in the trusted path.

Build rows in `q7-build-2026-12-15.csv` and
`q7-build-2026-12-16.csv` here: 19,380 unique modules, 38.5
CPU-hours summed, peak child 3,502,380 KiB (`Toroidal.Gen.Q7`).

## Kernel replay: complete

Completed 2026-12-17 23:18 ET (2026-12-18T04:18:20Z):

```text
19,380 / 19,380 modules replayed, 0 failed
[19380/19380] REPLAY OK Toroidal.Main7
Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12
'Toroidal.maxMin7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Full replay logs: `q7-run-2026-12-17.log` and
`q7-run-2026-12-18.log` in this directory, hashes below.

The first replay attempt failed on its first modules, on
compiler-generated specialization declarations
(`List.foldl._at.Toroidal.Checker.wordMask._spec_1` and kin) that
the old substring allowlist in `tools/q7/Replay.lean` did not know,
and `tools/q7/replay.py` then raised `CancelledError` for cancelled
queued modules. That was a tooling failure, not a proof failure;
the build and axioms above were already complete.

Fixed at the mechanism, not by extending the substring list:
unsafe/partial declarations are skipped only when a name component
other than `_private` starts with `_`, which the Lean frontend
forbids in user declarations (`Name.isInternal`), and every skipped
name is printed. Own safe axioms, own opaque constants (what a
user `partial def` becomes), and any reference to `sorryAx`,
`Lean.ofReduceBool`, or `Lean.ofReduceNat` fail the module. Skipped
constants never enter the replay environment, so no kernel-checked
declaration can rest on one. `tools/q7/test_replay.py` proves the
good and `_spec` cases pass and planted ill-typed, unsafe, private
unsafe, partial, axiom, and sorry modules are rejected.

The audit was resumed 2026-12-16 evening ET, resumable by olean
sha256 markers, one old-policy marker cleared first so every module
was replayed under the new policy. It completed with 0 failures:
**q = 7 built, axiom-checked, and fully kernel-replayed.**

## What is and is not in git

Generated `Toroidal/Gen/Q7` sources (1.8 GB, gitignored) and built
`.q7-build` oleans (2.4 GB, gitignored) stay out of git, as designed:
`bash tools/q7/run.sh --jobs N` restores the certificate,
regenerates the tree, checks it against the recorded sha256, builds,
prints the axioms, and replays.

The logs in this directory are a frozen snapshot taken before the
replay resumed, because `lean/q7-run-2026-12-16.log` in the working
tree keeps growing during replay:

```text
e3c0140d45304cdb8f267eb789608a11563c12646abe16b5d2af83ccc220a185  q7-build-2026-12-15.csv
e77a1e3f9e9749c98c532386616287b67c16b3f9430de0d28914210a1d90aaa2  q7-build-2026-12-16.csv
9da86d1f77c783a7ac577e58fe37ee51fed86fba4324686a309c96600612b0e7  q7-run-2026-12-15.log
b82658c58d2bcc85a8a6c7b3abedbede4becf88d7b4a4b277480ed6a504766bc  q7-run-2026-12-16-pre-replay-resume.log
97430b876e1e629b7fb330872a4029653fed9c71d907defaba2d5272bd2eb62e  q7-run-2026-12-17.log
07d0b1c1d3cea643bb37b860ec68fedf9b2f9a1501289738cc4e420ddf07a68e  q7-run-2026-12-18.log
```
