# q = 8 result

The theorem is `Toroidal.maxMin8 : Toroidal.MaxMinIs 8 19`, in
`Toroidal/Main.lean`. In plain words, sixteen distinct words in
Z_8^4 can be placed so that every pair is at squared toroidal
distance at least 19, and no such code exists at distance 20.
`MaxMinIs` is defined in `Toroidal/Spec.lean`.

The proof depends only on the standard axioms:

```text
'Toroidal.maxMin8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Toroidal/Main.lean` ends with a `#print axioms` line, so every
build prints that list again and the build log carries it.

## How it was checked

The certificate behind the proof has 40 anchors, 2,026 roots,
30,105 tree nodes, 12,126 third points and 3,941,178 placements.
The generated Lean tree has 409 files. Its sha256 is
`e8b36965974f4210f8c0d3f96530355fecde495570a3d7650adb9654a651e0e1`.

A clean build of the default target covered 478 modules, which
includes the q = 3 to 6 theorems as a regression check. It took
4,052.9 seconds of wall time summed over modules and peaked at
3,994,464 KiB in one module.

The same build then ran in continuous integration on a clean
machine. The Lean workflow run 49450780471 and the verify
workflow run 49450780554 both passed on 14 December 2026. The
Lean workflow still builds the default target on pushes to `main`
and on pull requests into `main` or `lean-formal`, so `maxMin8`
stays checked there. It does not check q = 7. That proof is
outside the default target and takes about 38.5 CPU-hours, and
its record is `lean/q7-2026-12-16/RESULT.md`.

Claude then rebuilt the proof independently, in a report dated 15 December 2026. That rebuild covered the same 478 modules and replayed 32,831 declarations in the kernel, with the same counts and the same three axioms.

## Attribution

This record is part of a result produced with AI assistance. Claude supplied the candidate values, witnesses and initial computations. OpenAI Codex wrote the search, the C++ checkers and the manuscript and guide. Muse, a Meta AI agent, formalised the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Duet, a Claude agent, and Dots, an OpenAI agent, worked on separate Lean lanes early on, and their work was taken over and checked in the final proof. The author has reviewed the statements and is responsible for the claims. No claim of priority or peer review is made.
