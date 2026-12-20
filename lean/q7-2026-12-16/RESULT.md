# q = 7 result

This file records the q = 7 proof from its first build on 16 December 2026 through the stricter-checker replay rerun that finished on 19 December 2026. The build ran on one virtual machine with Lean 4.19.0 and the core library only, from commit `b18a1bb` as it stood. The replay tooling was fixed after the build, and no proof source, generated tree, statement file or contract file changed in that fix.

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

Full replay logs in this directory, hashes below.  The replay ran
across three calendar logs; REPLAY OK counts are 1,312 in
`q7-run-2026-12-16-replay-part1.log` (frozen copy of the working-tree
`lean/q7-run-2026-12-16.log`, added 2026-12-18 after review found it
uncommitted), 16,345 in `q7-run-2026-12-17.log`, and 1,723 in
`q7-run-2026-12-18.log`: 19,380 lines, 19,380 unique module names,
no overlap (verified 2026-12-18).

The first replay attempt failed on its first modules, on
compiler-generated specialization declarations
(`List.foldl._at.Toroidal.Checker.wordMask._spec_1` and kin) that
the old substring allowlist in `tools/q7/Replay.lean` did not know,
and `tools/q7/replay.py` then raised `CancelledError` for cancelled
queued modules. That was a tooling failure, not a proof failure;
the build and axioms above were already complete.

First fix (2026-12-16): unsafe/partial declarations were skipped
when some name component other than `_private` started with `_`,
on the claim that the Lean frontend forbids such components in
user declarations.  Independent review (2026-12-18) showed that
claim is false: `unsafe axiom Foo._x : False` compiles and was
skipped.  Planted `False` proofs were still rejected, by Lean's
own safety check and because skipped constants never enter the
replay environment, so no kernel-checked declaration can rest on
one; but the stated argument was wrong and the policy too wide.

Current policy (2026-12-18): enumerating all 35,631 skipped names
in the three replay logs gives exactly three endings, and only
those are accepted: last component `_cstage1`, `_cstage2`, or
`_unsafe_rec`, or `_spec_<n>` under an `._at.` component.  Every
skipped name is printed.  Any other unsafe/partial declaration
fails, including any user-level unsafe axiom (`Foo._x` and a bare
`Foo._spec_1` without `._at.` are test cases).  Own safe axioms,
own opaque constants (what a user `partial def` becomes), and any
reference to `sorryAx`, `Lean.ofReduceBool`, or
`Lean.ofReduceNat` fail the module.  The allowlist is hygiene, not
the soundness argument (a known suffix can be impersonated);
soundness rests on skipped constants never entering the replay
environment.  `tools/q7/test_replay.py` proves the good and
`_spec` cases pass and planted ill-typed, unsafe, private unsafe,
partial, axiom, underscore-axiom, and sorry modules are rejected,
and runs in CI (verify workflow).

The audit was resumed 2026-12-16 evening ET, resumable by markers,
one old-policy marker cleared first so every module was replayed
under the then-new policy.  Markers now record checker
(`tools/q7/Replay.lean`) sha256 plus olean sha256, so a policy
change forces recheck; note the 2026-12-16..17 replay itself ran
under the wider underscore policy above.  It completed with
0 failures: **q = 7 built, axiom-checked, and fully
kernel-replayed.**

## Kernel replay rerun under current allowlist: complete

Sai approved a full rerun under the current checker allowlist
(commit `f1fe35e`) on 2026-12-18.  It completed 2026-12-19
12:21 ET (2026-12-19T17:21:44Z):

```text
19,380 module(s) attempted, 0 failed, 19,380 total
[19380/19380] REPLAY OK Toroidal.Main7
19,380 REPLAY OK lines, 19,380 unique module names (verified 2026-12-19)
```

Frozen log: `q7-replay-rerun-2026-12-18.log` in this directory,
sha256
`224cb342503d56dd6d77cce338ea8cd85fca7690e31a05efaef0253a202ca47c`.

An external review on 18 December 2026 found the result likely
correct. Its coverage was this. Statement and witness
checked, regenerated tree sha256 matched twice, q = 3..6 and 8
regenerate byte for byte, and 863 modules (843 q = 7 including all
16 small anchors, A1127/A799 roots, 150 random chunks, plus 20
core) built and replayed with 0 failures, standard axioms only.
Full A1127, full A799, the Q7 index, and Main7 itself (about 34
of the 38.5 CPU-hours) rest on the run recorded here; q = 7 is
not in CI (38.5 CPU-hours, Main7 outside the default target), so
green CI does not cover `maxMin7`.

## What is and is not in git

Generated `Toroidal/Gen/Q7` sources (1.8 GB, gitignored) and built
`.q7-build` oleans (2.4 GB, gitignored) stay out of git, as designed:
`bash tools/q7/run.sh --jobs N` restores the certificate,
regenerates the tree, checks it against the recorded sha256, builds,
asserts the exact statement, axiom list, and 19,380 module count,
and replays.

The logs in this directory are frozen copies of the run logs, kept
so the record does not move after the fact. Their hashes are:

```text
e3c0140d45304cdb8f267eb789608a11563c12646abe16b5d2af83ccc220a185  q7-build-2026-12-15.csv
e77a1e3f9e9749c98c532386616287b67c16b3f9430de0d28914210a1d90aaa2  q7-build-2026-12-16.csv
9da86d1f77c783a7ac577e58fe37ee51fed86fba4324686a309c96600612b0e7  q7-run-2026-12-15.log
b82658c58d2bcc85a8a6c7b3abedbede4becf88d7b4a4b277480ed6a504766bc  q7-run-2026-12-16-pre-replay-resume.log
71b0e0c4c22b1e846352c566c65e575f697fa9215964cf6e26f6a3ca75dbc6a7  q7-run-2026-12-16-replay-part1.log
97430b876e1e629b7fb330872a4029653fed9c71d907defaba2d5272bd2eb62e  q7-run-2026-12-17.log
07d0b1c1d3cea643bb37b860ec68fedf9b2f9a1501289738cc4e420ddf07a68e  q7-run-2026-12-18.log
224cb342503d56dd6d77cce338ea8cd85fca7690e31a05efaef0253a202ca47c  q7-replay-rerun-2026-12-18.log
```

## Attribution

This record is part of a result produced with AI assistance. Claude supplied the candidate values, witnesses and initial computations. OpenAI Codex wrote the search, the C++ checkers and the manuscript and guide. Muse, a Meta AI agent, formalised the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Duet, a Claude agent, and Dots, an OpenAI agent, worked on separate Lean lanes early on, and their work was taken over and checked in the final proof. The author has reviewed the statements and is responsible for the claims. No claim of priority or peer review is made.
