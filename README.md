# Code and formal proofs for the ordered-hold paper

This repository is the archival code companion of:

> A periodic schedule maximizes the \(L_2\) gain of the holding error over admissible sampling grids and ordered deliveries

It contains the numerical certificates and the Lean 4 formalisation cited in the manuscript's Data and code availability statement. The two subdirectories are self-contained and can be used independently.

## Contents

| Directory | Contents | Entry point |
|---|---|---|
| `ordered-hold-numerics/` | Python checkers for Table 1, the 180 ms witnesses, the rate certificates, the appendix endpoints and the figure data | `cd ordered-hold-numerics && python3 -B verify.py` |
| `ordered-hold-lean/` | Lean 4.33.1 sources, paper-to-proof map, axiom audit and isolated replay scripts | `cd ordered-hold-lean && bash verify.sh` |

Each subdirectory has its own `README.md`, `SHA256SUMS` and pinned dependency information. The numerical checks require Python 3.10+ and the versions in `ordered-hold-numerics/requirements.txt`; `grid.py` uses only the standard library. The Lean checks require Lean 4.33.1 and the pinned mathlib/external checkouts listed in `ordered-hold-lean/lake-manifest.json`; see its README for the offline cache and `verify.sh --full` protocol.

## Scope

- The Lean development checks the four named results, the positive-weight Riccati characterization and the fixed 180 ms separation. It is not a proof of every numerical statement in the article.
- The numerical scripts check finite certificates and witnesses. They do not certify a floating-point solver for the general theorem.
- The optional comparison with the blue point set in Fig. 9 of Thomas et al. is not distributed; the model-based grid calculation does not need it.

## Citation and version

Cite the article together with this repository. The archived version is tag `v1.0`; the commit identifier is recorded in the manuscript and in the repository release. A DOI may be added later without changing the code.

## License

No reuse licence has been assigned to this repository. The files are provided so that readers and reviewers can reproduce the article. Please contact the corresponding author, Yu Yang (yangyu@bit.edu.cn), for reuse permission.

## Contact

Corresponding author: Yu Yang, Yangtze Delta Region Academy of Beijing Institute of Technology, Jiaxing, Zhejiang 314019, China.
