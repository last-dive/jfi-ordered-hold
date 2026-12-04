# Numerical certificates for the ordered sample-and-hold link

This supplement reproduces the four rows of Table 1, the two witnesses at 180 ms, the individual rate guarantees below, and the numerical certificates in Appendix A. The plant and feedback are fixed as in Thomas et al., *Automatica* 129 (2021), 109603, Eq. (101). Both per-packet delay caps are 75 ms. Only the continuous slice and the rate/endpoint comparisons fix the first sampling budget at 600 ms; both budgets vary on the grid.

## Run the checks

Unzip the archive and enter `ordered-hold-numerics/`. Use Python 3.10 or later with the packages in `requirements.txt` (tested: CPython 3.13.9, SymPy 1.14.0, mpmath 1.3.0 on Linux x86-64). If these packages are not installed, prepare a separate Python environment first. With the dependencies installed, the checks require no network, solver, original-paper figure, manuscript tree or Lean installation. Do not use `-O`: assertions are part of the certificates.

```sh
python3 -B verify.py
```

The command runs each of the three checks below; a failed test stops the run. `metrics.json` contains reference values for comparison, not a lookup table of grid decisions. `inputs/mix_witness.json` is the 191.50 ms multiplier witness. `inputs/table-A1.tsv` transcribes the 16 terms and scaled weights of Table A.1. The checker compares this data table term by term with the witness. If desired, first run `sha256sum -c SHA256SUMS` to check the files.

| Paper result | Individual command | What it checks |
|---|---|---|
| Table 1, Fig. 2b classifications, §§4.2 and 6.3 | `python3 -B static.py` | Both endpoints of the radius enclosures, all four grid rows and slice brackets; the determinant identity (18), the paper's positive matrix and two split-radius test vectors; the free-input energy test at both time origins. |
| §6.3, prescribed state decay | `python3 -B ratecert_physical.py` | Rational upper bounds for the weighted links and strict matrix witnesses; a separate frequency obstruction at 90 ms. |
| Appendix A, positive and negative endpoints | `python3 -B appendix.py` | The 16 displayed multipliers, two full-frequency checks of the same certificate, and the reachable first-component pole of the periodic return map. |

## How Table 1 is computed

`python3 -B grid.py` runs the grid and slice calculation with the Python standard library alone. At positive gap budget the two reflected segments have lengths `h-r` and `r`; the empty segment is omitted. Starting with the constant profile, `sharp()` integrates successive profiles in the Bernstein basis. After degree elevation, the smallest and largest coefficient ratios bound the sharp gain on either side. The iteration stops when their difference is strictly less than 10⁻¹³ s and rounds both endpoints outwards to that unit. Across the **135 distinct positive single-link budgets** in the grid, 65 final intervals have width 10⁻¹³ s and 70 have width 2×10⁻¹³ s. For example, at `h = 0.600 s` the radius lies in `[0.4377389313377, 0.4377389313378] s`. These are gain widths, not widths of a budget bracket.

For each budget pair the classifier tests both the lower and the upper radii in (18), including the direct-term condition at infinite frequency. It raises an error on disagreement. All counts including the axis limits are **1791 / 3601 / 3646 / 3705**; among the 3600 strictly positive pairs they are **1674 / 3450 / 3495 / 3554** (age / split / algebraic / sharp). With `h1 = 600 ms`, bisection stops at adjacent 10⁻⁸ s budget ticks. In particular **182.15512 ms passes** and **182.15513 ms fails** the sharp static test. No classification uses values read from the published figure. As a timing reference only, a single pass classifying all 3751 grid pairs with a fresh radius cache took about one second on an AMD EPYC 9654 with CPython 3.13.9; this excludes imports, slice bisection, file checks and plotting.

**Optional original-figure comparison.** If you independently have a point list for the blue set in Thomas et al., Fig. 9, use `python3 -B grid.py --compare-blue BLUE.tsv`. The tab-separated file must have integer columns `ix`, `iy` indexing `h1 = 10*ix ms`, `h2 = 5*iy ms`. Only this optional command reads it, after the classification. No paper PDF, blue-point list or precomputed grid mask is distributed.

## Four discrete decay guarantees

Each row is a feasible rate in the physical state estimate (16), verified at the stated budget using (15). These are lower guarantees, not pointwise optima, interpolation data or an estimate of the plant's actual rate.

| Second gap budget (ms) | Certified rate (s⁻¹) |
|---:|---:|
| 90 | 0.5615 |
| 150 | 0.220 |
| 180 | 0.012 |
| 182 | 0.0008 |

For the positive results `ratecert_gain.py` constructs a positive cell profile and checks the upper row inequalities in rational arithmetic. The printed storage/scaling witnesses are checked by principal minors. At 90 ms, a separate lower-radius witness and the obstruction at 1.975 rad/s exclude **that weighted static test** at 0.562 s⁻¹, not physical decay at that rate. The 0.012 s⁻¹ numerical certificate at 180 ms is distinct from the 10⁻⁴ s⁻¹ guarantee in the separate Lean development.

## What the appendix checks do and do not show

At 191.50 ms, `joint_primary.py` splits the frequency axis at 512 rad/s (2443 finite intervals and 12 tail-phase intervals); `joint_alternative.py` uses different coordinates and splits at 400 rad/s (1525 and 12). At 226.34 ms, `reachable.py` checks the event sequence, propagates the specified initial state and zero holds to a packet-free section, and checks opposite determinant signs and a nonzero reachable numerator. This is one legal unbounded execution, not failure of every schedule. The protocol restrictions and the definition of the prefix margin are in §6.4 and Appendix A.4 of the paper.

The default scripts check these finite witnesses. They do not prove the general single-link theorem or certify a floating-point solver for (11). The separate [figure-data instructions](figure-data/README.md) give the schedules and commands to reproduce the plotted data, including the single trajectory in Fig. 3. The Lean proofs are in Supplement S2.
