<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Linear-Dimension Freiman–Ruzsa Structure over the Integers and Discrete Convex Geometry

**Author:** David Vostřák · **Release:** `v3.1.0` · **Zenodo Preprint (v2):** [`10.5281/zenodo.25204723`](https://doi.org/10.5281/zenodo.25204723) *(v1: [`10.5281/zenodo.25159588`](https://doi.org/10.5281/zenodo.25159588))* · **License:** [Apache-2.0](../LICENSE)

This directory contains the complete unified monograph (`92 pp.`), **eight self-contained single-problem papers (`11–17 pp.` each)** extracted from it for fast reading, **two visual and expository guides** (*The Cost of Entropy*, `69 pp.` illustrated booklet with `22` miniatures & `33` diagrams + `29 pp.` technical survey), all LaTeX sources (`tex/`), `10` standalone `Init`-only Lean `4.34.1` proof modules + reading-order index (`666` public theorems, `0` `Classical.choice`/`sorryAx`), and `8` exact integer/rational Python verification scripts.

---

## Where to Start (All 11 PDFs Side by Side)

### 1. Visual & Expository Guides (Best Entry Points)

| Document | Pages | Style & Audience |
| :--- | :---: | :--- |
| [**`Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`**](Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) | **69 pp.** | **Visual storybook** (*The Cost of Entropy*: `22` illustrated miniatures, `33` TikZ diagrams, dedicated to Jiří Matoušek) — hand-counted grid examples and blind alleys |
| [**`Guide_Field_Guide_Price_of_Discretization_2026.pdf`**](Guide_Field_Guide_Price_of_Discretization_2026.pdf) | **29 pp.** | **Technical survey** (`8` TikZ diagrams) — concise overview of obstructions and repair costs over $`\mathbb{Z}^r`$ for mathematicians |

### 2. Eight Self-Contained Single-Problem Papers (`11–17 pp.` Each)

| # | Standalone Paper PDF | Pages | Single Core Result |
| :---: | :--- | :---: | :--- |
| **1** | [**`01_Linear_Dimension_PFR_Integers_2026.pdf`**](01_Linear_Dimension_PFR_Integers_2026.pdf) | 15 pp. | Improves ambient dimension in Raghavan's quasipolynomial $`\mathrm{PFR}(\mathbb{Z})`$ from $`O(\log K\log\log K)`$ to linear $`d_{\mathbb{Z}} \le 2000k = O(\log(3K))`$ |
| **2** | [**`02_Fourier_Free_Lattice_Embeddings_2026.pdf`**](02_Fourier_Free_Lattice_Embeddings_2026.pdf) | 17 pp. | Fourier-free linear-rank universal Freiman $`O(k^2)`$ lattice embeddings ($`d' < 1050k`$), bounded-diameter covers, and sharp $`2^{\Omega(r\log r)}`$ hull barriers |
| **3** | [**`03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf`**](03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf) | 14 pp. | Sharp $`(2m-1)^r`$ lattice dilation, $`3^{-(r-1)}`$ slice log-concavity failure, $`64^r`$ recursive coordinate decomposition, and general $`(72r^2)^r`$ ellipsoid bounds |
| **4** | [**`04_Reverse_Minkowski_Barnes_Wall_2026.pdf`**](04_Reverse_Minkowski_Barnes_Wall_2026.pdf) | 17 pp. | Reverse Minkowski bounds without Gaussian theta functions ($`256^r(\prod k_m!)D_{\mathrm{covol}}^2`$, $`(35B_\sharp)^r D_{\mathrm{covol}}`$) and Barnes–Wall $`K^{\Omega(\log\log K)}`$ ambient cover barrier |
| **5** | [**`05_Sublattice_Recovery_From_Differences_2026.pdf`**](05_Sublattice_Recovery_From_Differences_2026.pdf) | 13 pp. | Sublattice recovery from difference multiplicities and additive neighborhoods up to $`\mathrm{BW}_{32}`$ under 75% random deletion |
| **6** | [**`06_Rational_Multiplicative_Entropy_2026.pdf`**](06_Rational_Multiplicative_Entropy_2026.pdf) | 16 pp. | Additive-combinatorial information theory without logarithms ($`\Psi_N = N^N/\prod c_x^{c_x}`$), algebraic Pinsker/Fannes, and the strict $`x \mapsto 2x`$ excess over $`\mathbb{Z}`$ |
| **7** | [**`07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf`**](07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf) | 11 pp. | Rational Padé tilts, sharp discrete fourth-moment bound $`\mathbb{E}[x^4] \le 6\sigma^4+\sigma^2`$, and thin-polytope obstructions to discrete slicing |
| **8** | [**`08_WrapFree_Compression_L2p_Bounds_2026.pdf`**](08_WrapFree_Compression_L2p_Bounds_2026.pdf) | 14 pp. | Wrap-free power-of-2 compression ($`Q=2^q`$), centered modular reduction, and lower bounds for non-entropic $`L^{2p}`$ methods over $`\mathbb{Z}`$ |

### 3. Complete Unified Monograph (`92 pp.`)

- [**`00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf`**](00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf) (`92 pp.`, Version 2.0 — the complete unified monograph assembling Papers 1–8 with full proofs, dependency diagram, and Appendix A verification tables; revised throughout for standard mathematical terminology with all theorems, constants, and bounds unchanged).

---

## Directory Layout

- `00_Complete_Monograph_...pdf`, `01_...pdf` through `08_...pdf`, `Guide_*.pdf` — All `11` compiled PDFs (`307 pp.` total) side by side.
- `tex/` — Complete LaTeX sources: the `14`-file unified monograph (`tex/*.tex`), all `8` standalone papers (`tex/papers/`), and both guides (`tex/guides/field-guide/`, `tex/guides/shapes-on-a-grid/`).
- `lean4/` — `10` standalone `Init`-only Lean `4.34.1` proof modules (`666` public theorems: `54` strictly axiom-free, `612` using at most `propext` and `Quot.sound`), the reading-order entrypoint `MonographReadingOrderIndex.lean` (`119` re-exports), `verify_lean4.py`, and `lean-toolchain` (`leanprover/lean4:v4.34.1`). *(Scope: the Lean modules machine-check core algebraic inequalities, discrete kernels, rational DFT/Bohr bounds, and explicit witness theorems; end-to-end existential combinatorics and asymptotic steps are proved in the prose manuscripts and detailed in Appendix A.)*
- `verifiers/` — `8` exact integer/rational Python 3 verification scripts covering Sections 4–8 (filenames retain their original release identifiers for exact Zenodo/SHA-256 continuity; full digests and scope are recorded in Appendix A of the complete monograph).

---

## Offline Reproduction (Matches Appendix A)

On any offline workstation with Lean `4.34.1` and Python `3.10+` (standard library only, no third-party packages):

```bash
# 1. Build all 10 standalone Init-only Lean 4.34.1 modules and check MonographReadingOrderIndex.lean:
python -I -B lean4/verify_lean4.py

# 2. Run all 8 exact-arithmetic verification scripts (isolated mode, no bytecode):
python -I -B -u verifiers/sec04_mary_universal_lift_klogk_verify.py
python -I -B -u verifiers/sec04_universal_lift_hull_walls_verify.py
python -I -B -u verifiers/sec05_rational_dft_bohr_closure_verify.py
python -I -B -u verifiers/sec06_general_symmetric_covlll_verify.py
python -I -B -u verifiers/sec07_zero_c2_reverse_minkowski_verify.py
python -I -B -u verifiers/sec08_bw_ambient_barrier_parity_verify.py
python -I -B -u verifiers/sec08_blind_plateau_hnf_coset_verify.py
python -I -B -u verifiers/sec08_adversarial_tie_deg2hop_audit.py
```

### Lean 4.34.1 Module Inventory (Appendix A, Table 13)

| # | Module (`lean4/`) | Scope | Theorems | Axiom-Free | `sorry`/`choice` |
|---:|---|---|---:|---:|---:|
| 1 | `FinitaryPrimitives.lean` | List Cauchy–Schwarz & discrete tent kernels (§2) | 34 | 3 | 0 |
| 2 | `SymmetryCenterZeroWrap.lean` | Centered quarter-interval rounding & wrap-free lift (§2) | 19 | 2 | 0 |
| 3 | `FreimanQuotientLift.lean` | Freiman $`k`$ quotient preservation & rigidity (§2) | 24 | 0 | 0 |
| 4 | `ZeroWrapAndReductionCore.lean` | Wrap-free cut witnesses, Ruzsa kernels & reductions (§2) | 211 | 22 | 0 |
| 5 | `TypeLikelihoodAndLift.lean` | Kelley–Meka all $`m`$, $`\Phi_N/\Psi_N`$, $`x \mapsto 2x`$ excess, $`L(n)`$, Fannes, Pinsker, $`M`$-ary lift (§2–§4) | 70 | 3 | 0 |
| 6 | `RationalDFTBohrPFRZ.lean` | Polynomial DFT, Bohr sets, rank-jump witnesses, $`d_{\mathbb{Z}} \le 2000k`$ (§5) | 59 | 1 | 0 |
| 7 | `StepConcavePeelVolume.lean` | Discretely log-concave variance & $`64^r`$ recursive cover (§6) | 34 | 5 | 0 |
| 8 | `DiscreteConvexRigidity.lean` | Hölder, Stirling, Faulhaber 1–4, Brunn–Minkowski, $`\mathbb{E}[x^4]`$, $`36^{2r}`$ $`\mathrm{LDL}^\top`$, Reverse Minkowski, cosets (§2, §6–§8) | 94 | 4 | 0 |
| 9 | `BarnesWallMinimalNorm.lean` | $`\mathrm{BW}_{16}`$ minimal norm 8 & discrete Rogers–Shephard shells (§8) | 62 | 10 | 0 |
| 10 | `SublatticePeeling.lean` | Sublattice coset counts, $`D_{\mathrm{covol}}`$, & parity-mesh cancellation (§8) | 59 | 4 | 0 |
| — | **Total (10 modules)** | **Sections 1–8** | **666** | **54** | **0** |
| Index | `MonographReadingOrderIndex.lean` | Reading-order re-export & live `#print axioms` check of 119 results | 119 | 4 | 0 |
