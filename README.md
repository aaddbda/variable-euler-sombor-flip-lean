# variable-euler-sombor-flip-lean

Lean 4.36.0 / Mathlib v4.36.0 formalization, exact C++17 dynamic programming phase
diagram, 60-digit `mpmath` verification receipts, and *MATCH*-ready short paper for the
variable Euler–Sombor index of chemical trees ($`\Delta \le 4`$):

$$
F_\lambda(T) = \sum_{uv \in E(T)} \sqrt{d_u^2 + d_v^2 + \lambda\, d_u d_v}, \qquad \lambda \in (-2, 2).
$$

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Date**: December 25, 2026
- **License**: Apache-2.0
- **Target Repository**: https://github.com/aaddbda/variable-euler-sombor-flip-lean
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25622462.svg)](https://doi.org/10.5281/zenodo.25622462) (`10.5281/zenodo.25622462`)

## Main Results

1. **Infinite Chemical-Tree Phase Transition (Lean 4 theorem, zero floating-point)**:
   Explicit trees $`T_\lambda^{(m)}, T_1^{(m)} \in \mathcal{T}_{21+3m,\, 14+2m}`$
   ($`m \ge 0`$) whose $`F_\lambda`$-ordering reverses strictly and uniquely at the exact
   radical threshold

$$
\lambda_c = \frac{-459 + 24\sqrt{14}}{188} \approx -1.96383097190119897205\ldots \in (-197/100, -196/100).
$$

   For every $`m \ge 0`$:
   - `tLamFam_isTree`, `t1Fam_isTree`: Mathlib `SimpleGraph.IsTree`
   - `tLamFam_maxDeg_le4`, `t1Fam_maxDeg_le4`: chemical tree bound $`\Delta \le 4`$
   - `tLamFam_leafCount`, `t1Fam_leafCount`: exact leaf count $`k = 14 + 2m`$
   - `varEUSIndex_tLamFam_eq`, `varEUSIndex_t1Fam_eq`: exact `edgeFinset` closed forms
   - `vareus_fam_exact_phase_transition`: strict reversal uniquely at $`\lambda_c`$

2. **Positive Half-Line Stability on $`\lambda \in [0, 2)`$ (Lean 4 theorem)**:
   Chemical-tree ($`\Delta \le 4`$) stability theorems motivated by Rather–Ali Open
   Problem 26 (*MATCH* Vol. 97) and Su (*AIMS Math.* 2025, `10.3934/math.2025948`):
   - `eus_strict_convex` ($`\lambda \in (-2, 2)`$)
   - `eus_f44_gt_f34` ($`\lambda > -7/4`$)
   - `eus_f24_gt_f33` ($`\lambda \in (-2, 2)`$)
   - `eus_su_A1_pos` ($`\lambda \in [0, 2)`$)
   - `eus_su_A2_pos` ($`\lambda \in (-7/4, 2)`$)
   - `eus_flip_pos_on_nonneg` ($`\lambda \ge 0`$)

3. **Extended Exact DP Phase Diagram on $`5 \le n \le 35`$ (C++17 + 60-digit `mpmath`)**:
   42,444 $`(n, k, \lambda)`$ evaluations across 108 values of $`\lambda \in [-1.999, 1.99]`$
   find exactly 17 flipping $`(n, k)`$ pairs, all sharing the identical net edge-type
   delta $`\Delta(m_{24}, m_{34}, m_{44}) = (-2, +6, -4)`$ and the same critical crossing
   $`\lambda_c`$ (residual $`-1.556 \times 10^{-60}`$ at 60-digit precision).
   Global extremality across $`\mathcal{T}_{n,k}`$ is established by the exact C++17 DP
   scan, distinct from the Lean 4 infinite-family and stability proofs.

## Verification Summary

- `lake build` (`Lean 4.36.0` + `Mathlib v4.36.0`): **exit 0, 6,598 jobs, 0 errors, 0 warnings**
- `lake env lean verify_axioms.lean`: **25/25 public declarations** strictly within
  `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`,
  custom `axiom`, `unsafe`, or `implemented_by`)
- Line width: **0 lines > 100 chars** in `VarEUSFlip.lean`
- Receipt SHA-256 (`vareus_dp_n35_results.json`):
  `817940045f6e1b9b495408483ead1714247946a355dc70133d2b5d0d06ca8530`

## Reproducing

```bash
# Lean 4 build and axiom audit
lake exe cache get && lake build
lake env lean verify_axioms.lean

# C++17 exact DP (5 <= n <= 35)
g++ -std=c++17 -O3 -pthread -Wall -Wextra -o /tmp/vareus_tree_dp_ext scripts/vareus_tree_dp_ext.cpp
/tmp/vareus_tree_dp_ext

# 60-digit mpmath independent verification
python3 scripts/vareus_verify_ext.py

# Paper compilation
cd paper && tectonic -X compile vareus_chemical_trees.tex --keep-logs

# Integrity check
sha256sum -c SHA256SUMS.txt
```
