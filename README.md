# Sixteen words on a torus

How far apart can sixteen four-digit combinations be if each dial wraps around? With seven settings per dial the best minimum distance is **2√3**. With eight settings it is **√19**.

[Paper](Toroidal.pdf) · [Zenodo DOI 10.5281/zenodo.25436174](https://doi.org/10.5281/zenodo.25436174) · [Illustrated introduction](Guide.pdf) · [Proof details](evidence/README.md) · [Second checker](evidence/SECOND-REPLAY.md) · [Lean workflow](../../actions/workflows/lean.yml) · [Verify workflow](../../actions/workflows/verify.yml)

These are the two blank length-four cells in [Zhong, Luo and Song, Table 2, v1, page 18](https://arxiv.org/pdf/2606.13008v1#page=18). No claim of priority or peer review is made.

## What is proved, and how

For each coordinate take the shorter circular difference, square it and add the four squares. We allow any sixteen distinct words. An explicit set gives a lower bound. To prove that no better set exists, it suffices to rule out the next integer squared distance.

| Alphabet | Squared minimum attained | Threshold excluded | Certificate nodes |
|---|---:|---:|---:|
| 7 | 12 | 13 | 3,990,476 |
| 8 | 19 | 20 | 30,105 |

The upper bounds are proved in Lean. The theorems are `Toroidal.maxMin7 : Toroidal.MaxMinIs 7 12` and `Toroidal.maxMin8 : Toroidal.MaxMinIs 8 19`, in `Toroidal/Main7.lean` and `Toroidal/Main.lean`. `MaxMinIs q d`, defined in `Toroidal/Spec.lean`, means two things. A code of sixteen distinct words in $Z_q^4$ exists with every pair at squared distance at least $d$. And no such code exists at $d+1$. Both theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The q = 8 record, with its build and replay counts, is `lean/q8-2026-12-14/RESULT.md`, and `Toroidal/Main.lean` ends with a `#print axioms` line so every build prints the list again. The q = 7 record is `lean/q7-2026-12-16/RESULT.md`.

The q = 7 proof was replayed in the Lean kernel module by module. All 19,380 modules passed and none failed. The replay was run again under a stricter checker rule and passed again, 19,380 of 19,380. The generated q = 7 sources are not in git. They are large, so they are gitignored and regenerated on the build machine. The generator checks the recorded tree hash before building. Main7 is outside the default Lake target, so a plain build does not check q = 7. Use the q = 7 command below for that.

The C++ programs are a cross-check. [verify.cpp](evidence/verify.cpp) reconstructs the candidate lists and checks a coloring at every node. [peel.cpp](evidence/peel.cpp) checks the same certificates with a different argument for coverage. It removes an orbit only when all remaining neighbors are covered. A [simpler search](evidence/simple.cpp) drops the tie rule and the third anchor but shares the search kernel.

## Run the checks

Use Linux with Bash, Python 3, GCC with C++17, zstd and GNU coreutils. Lean is version 4.19.0 exactly. The q = 7 script requires [elan](https://github.com/leanprover/elan) and uses it to fetch that toolchain, and `lake` comes with the toolchain elan installs, so install elan first and let it provide both `lean` and `lake`. The Lean files use only the standard library, no Mathlib. Continuous integration runs two workflows. The [Lean workflow](.github/workflows/lean.yml) builds the default target on pushes to `main` and on pull requests into `main` or `lean-formal`, which checks `maxMin8`. The [verify workflow](.github/workflows/verify.yml) runs the C++ cross-check and the replay-checker tests. Neither workflow checks q = 7, for the reason given below.

For q = 3 to 6 and q = 8, build the default target. This checks `maxMin8` in the kernel.

```sh
lake build
```

For q = 7, regenerate the gitignored sources, build all 19,380 modules and replay each one in the kernel. Plan the machine before starting. The build is about 38.5 CPU-hours, so expect about a day at two jobs. The largest single module peaked at about 3.4 GiB of memory, so two jobs want at least 8 GiB of RAM, and more jobs want proportionally more. The generated sources take 1.8 GB and the built files about 2.4 GB, so keep at least 10 GB of disk free. The script asserts the statement, the axioms and the module count, and it can be rerun after an interruption.

```sh
bash tools/q7/run.sh --jobs 2
```

The C++ cross-check is separate.

```sh
bash verify.sh
```

That script checks the older `formal/` lower bounds, restores the large certificate, validates checksums, and runs both C++ checkers and the damaged-certificate tests. It does not check `maxMin7` or `maxMin8`. For a full new search, use the following command once in a fresh little-endian Linux checkout with OpenMP.

```sh
bash evidence/regenerate.sh
```

It creates a new directory and compares all eleven proof files byte for byte. The five empty files are intentional. The checker rules out even a third point in those two-dimensional cases.

To rebuild the PDFs, install the Python package typst==0.15.2, Libertinus Serif and DejaVu Sans and Mono. Run `python3 build.py`.

## Attribution

Sai Arun Gunuganti, independent researcher. This work was done with AI assistance. AI tools supplied the candidate values, witnesses and initial computations, wrote a separate search and the C++ checkers, and drafted the manuscript and guide. AI assistance was also used to formalise the result in Lean for q = 3 to 8, including the q = 7 kernel replay and the checker fix. Early work on separate Lean lanes was taken over and checked in the final proof. The author has reviewed the statements and is responsible for the claims. No claim of priority or peer review is made. An external review on 18 December 2026 found the result likely correct, without independently replaying the full q = 7 proof. The limits are recorded in `lean/q7-2026-12-16/RESULT.md`. [Prior-work log](evidence/README.md#prior-work-log) · [Review checklist](docs/Review.md) · [Citation](CITATION.cff) · [Rights](LICENSE.md)
