# Sixteen words on a torus

How far apart can sixteen four-digit combinations be if each dial wraps around? With seven settings per dial the best minimum distance is **2√3**. With eight settings it is **√19**.

[Paper](Toroidal.pdf) · [Illustrated introduction](Guide.pdf) · [Proof details](evidence/README.md) · [Second checker](evidence/SECOND-REPLAY.md) · [Actions](../../actions/workflows/verify.yml)

Private draft for review. These are the two blank length-four cells in [Zhong, Luo and Song, Table 2, v1, page 18](https://arxiv.org/pdf/2606.13008v1#page=18). No claim of priority or peer review is made.

## What is proved, and how

For each coordinate take the shorter circular difference, square it and add the four squares. We allow any sixteen distinct words. An explicit set gives a lower bound. To prove that no better set exists, it suffices to rule out the next integer squared distance.

| Alphabet | Squared minimum attained | Threshold excluded | Certificate nodes |
|---|---:|---:|---:|
| 7 | 12 | 13 | 3,990,476 |
| 8 | 19 | 20 | 30,105 |

[Witness.lean](formal/Witness.lean) checks the alphabet, distinctness, size, all pair inequalities and an equality for each set. [Rules.lean](formal/Rules.lean) proves the general coloring, branch and orbit elimination rules. A proof of those rules alone does not establish the upper bounds; in that older `formal/` path the symmetry hypotheses, least-edge enumeration and proof files are outside the Lean kernel. The `Toroidal/` Lean formalisation closes that gap: q = 3..6 and 8 are proved in the default target, and q = 7 (`Toroidal.maxMin7 : MaxMinIs 7 12`, standard axioms only) via `Toroidal/Main7.lean` and `bash tools/q7/run.sh --jobs N`, which regenerates the gitignored sources, checks the recorded tree sha256, builds all 19,380 modules and kernel-replays each one (run 2026-12-15..17, 0 failures; `lean/q7-2026-12-16/RESULT.md`). Upper bounds there are kernel-checked; no C++ is in the trusted path.

The upper bounds are computer-assisted. [verify.cpp](evidence/verify.cpp) reconstructs the candidate lists and checks a coloring at every node. [peel.cpp](evidence/peel.cpp) checks the same certificates with a different argument for coverage. It removes an orbit only when all remaining neighbors are covered. Both rely on the least-edge argument on page 2. A [simpler search](evidence/simple.cpp) drops the tie rule and the third anchor but shares the search kernel.

## Run the checks

Use Linux, Bash, Python 3, GCC with C++17, zstd, GNU coreutils and Lean 4.19.0. The Lean files use only the standard library. The [workflow](.github/workflows/verify.yml) specifies the toolchain download and checksum.

```sh
bash verify.sh
```

This checks the Lean statements, rejects two altered lower bounds, restores the large proof, validates checksums, checks nine calibrations and both targets, and compares the two replays and six damaged-certificate tests with their recorded outputs. Run from a clean checkout. For a full new search, use the following command once in a fresh little-endian Linux checkout with OpenMP.

```sh
bash evidence/regenerate.sh
```

It creates a new directory and compares all eleven proof files byte for byte. The five empty files are intentional. The checker rules out even a third point in those two-dimensional cases.

To rebuild the PDFs, install the Python package typst==0.15.2, Libertinus Serif and DejaVu Sans and Mono. Run `python3 build.py`.

## Attribution

Sai Arun Gunuganti, independent researcher. Claude supplied the candidate values, witnesses and initial computations. OpenAI Codex wrote the new search, checkers and formal proofs and prepared the manuscript and guide. The original solvers were not used in these decision runs. External review is pending. [Prior-work log](evidence/README.md#prior-work-log--all-checks-on-14-december-2026) · [Review checklist](docs/Review.md) · [Citation](CITATION.cff) · [Rights](LICENSE.md)
