<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Polynomial Freiman–Ruzsa Structure over the Integers and Discrete Convex Geometry

**Author:** David Vostřák *(correspondence: GitHub Issues / Discussions, or via email listed in the standalone PDFs `01`–`05`)* · **Release:** `v5.1.1` · **Zenodo Preprint (v2):** [`10.5281/zenodo.25204723`](https://doi.org/10.5281/zenodo.25204723) *(v1: [`10.5281/zenodo.25159588`](https://doi.org/10.5281/zenodo.25159588))* · **License:** [Apache-2.0](../LICENSE)

This directory contains **five main standalone papers (`01`–`05`, `4–16 pp.` each)**, the unified monograph (`91 pp.`), **two expository guides** (*The Cost of Entropy*, `102 pp.` illustrated booklet with `33` miniatures, `46` TikZ diagrams, and a new bonus section on three open problems + `47 pp.` technical survey *Field Guide to the Price of Discretization*), **ten supporting technical notes** ([`supporting-notes/`](supporting-notes/)), the structural atlas [**`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`**](TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md), the reproducibility manifest [**`REPRODUCIBILITY.md`**](REPRODUCIBILITY.md), all LaTeX sources (`tex/`), **`14` standalone `Init`-only Lean `4.34.1` proof modules** (**`666` live-compiled** + **`348` static-audited** theorems, `0` `Classical.choice`/`sorryAx`), and **`15` exact integer/rational Python verification scripts**.

---

## 1. Main Standalone Papers (`01`–`05`)

1. **[`01_Polynomial_Freiman_Ruzsa_Arbitrary_GAP_Integers_2026.pdf`](01_Polynomial_Freiman_Ruzsa_Arbitrary_GAP_Integers_2026.pdf) (`9 pp.`, `163 KB`, [TeX](tex/papers/01_Polynomial_Freiman_Ruzsa_Arbitrary_GAP_Integers_2026.tex))** — *Polynomial Freiman–Ruzsa for Arbitrary Generalized Arithmetic Progressions over the Integers*
   Proves the full polynomial Freiman–Ruzsa covering bound whenever $A \subset \mathbb{Z}$ satisfies $|A+A| \le K|A|$, $|A+B| \le L|A|$, and $B$ is an arbitrary (possibly improper, arbitrarily high-rank) integer generalized arithmetic progression: $B$ is covered by $(KL)^{O(1)}$ translates of a symmetric convex progression of rank $O(\log(2KL))$ and size at most $(KL)^{O(1)}|A|$ (in particular, taking $A = B$ resolves the convex-progression PFR bound for arbitrary integer GAPs). The key step is an entropy-based carry analysis over randomized adjacent roundings whose overhead is completely independent of the ambient progression rank $q$, combined with Milman's M-ellipsoid covering. The general case of arbitrary small-doubling sets $A \subset \mathbb{Z}$ remains open.

2. **[`02_Improved_Rank_Constants_Weak_PFR_Torsion_Free_2026.pdf`](02_Improved_Rank_Constants_Weak_PFR_Torsion_Free_2026.pdf) (`5 pp.`, `120 KB`, [TeX](tex/papers/02_Improved_Rank_Constants_Weak_PFR_Torsion_Free_2026.tex))** — *Improved Rank and Density Constants for Weak PFR in Torsion-Free Abelian Groups*
   Sharpens the explicit constants in the weak Polynomial Freiman–Ruzsa theorem of Gowers–Green–Manners–Tao (`arXiv:2311.05762`, Thm 1.3) in torsion-free abelian groups from rank $O(\log K)$ and density $K^{-O(1)}$ to explicit rank at most $6.36\log_2 K$ and density at least $K^{-17}$ (and to rank at most $8\log_2 K$ with density $K^{-10}$ at the finite-descent endpoint), using Liao's sharp constant $C_{\mathrm{PFR}} = 10$ for Marton's conjecture over $\mathbb{F}_2^n$ (`arXiv:2404.09639v1`). The improvement comes from a single monotone-in-expectation density-increment potential on dyadic fibres combined with repeated entropic PFR in $\Lambda/2\Lambda$, avoiding any lossy union-bound restart across scales.

3. **[`03_Dimension_O_log2K_Quasipolynomial_FR_Covering_Integers_2026.pdf`](03_Dimension_O_log2K_Quasipolynomial_FR_Covering_Integers_2026.pdf) (`8 pp.`, `150 KB`, [TeX](tex/papers/03_Dimension_O_log2K_Quasipolynomial_FR_Covering_Integers_2026.tex))** — *Dimension* $`O(\log(2K))`$ *in Quasipolynomial Freiman–Ruzsa Covering over the Integers*
   Sharpens the ambient dimension in Raghavan's quasipolynomial Freiman–Ruzsa covering theorem over $\mathbb{Z}$ (`arXiv:2512.11217v2`, Thm 1.4) from $O(\log(3K)\log\log(3K))$ to linear $d \le C_2 \log_2(2K)$ while preserving the quasipolynomial covering bound $\exp(O(\log(2K)\log\log(2K)))$ and properness of the centered convex progression. The reduction replaces binary dilation shells by an $M$-ary packing of Bohr phase lattices, eliminating the $\log\log K$ rank factor from the multi-scale descent (asymptotically improving the binary bound for sufficiently large doubling).

4. **[`04_Polylogarithmic_Intrinsic_Freiman2_Dimension_Small_Doubling_2026.pdf`](04_Polylogarithmic_Intrinsic_Freiman2_Dimension_Small_Doubling_2026.pdf) (`16 pp.`, `254 KB`, [TeX](tex/papers/04_Polylogarithmic_Intrinsic_Freiman2_Dimension_Small_Doubling_2026.tex))** — *Polylogarithmic Intrinsic Freiman-2 Dimension for Sets of Small Doubling without Fourier Analysis*
   Constructs a purely combinatorial, Fourier-free, and entropy-free proof that every finite set $A \subset \mathbb{Z}$ with $|A+A| \le K|A|$ contains a dense subset $A' \subset A$ of size $|A'| \ge K^{-O(1)}|A|$ whose intrinsic Freiman-2 dimension is polylogarithmic, $O((\log 2K)^{2\log_6 3}) = O((\log 2K)^{1.2263})$. The proof analyzes an energy-weighted Freiman-2 Laplacian on the additive energy graph (establishing a dimension-free box spectral gap $\ge 169/54$), combines one-pass simultaneous rounding with a $\Phi_{\mathrm{I}}$-minimal conductance bound, and contrasts this intrinsic bound with the Lovett–Regev and Manners barriers for ambient Euclidean covers.

5. **[`05_Log_Concave_Scale_Fluctuation_Prekopa_Bochner_2026.pdf`](05_Log_Concave_Scale_Fluctuation_Prekopa_Bochner_2026.pdf) (`4 pp.`, `123 KB`, [TeX](tex/papers/05_Log_Concave_Scale_Fluctuation_Prekopa_Bochner_2026.tex))** — *Dimension-Free Constant-2 Matrix-Fisher Scale-Fluctuation Bound for Log-Concave Distributions*
   Gives a short, standalone proof of the universal dimension-free inequality $`\mathcal{V}_{\mathrm{fluct}}^{(t)}(Y) \le 2\,D_{\mathrm{dbl}}(Y)`$ for every non-degenerate $r$-dimensional log-concave distribution via Prékopa's theorem and the Bochner identity, completely independent of KLS or Poincaré constants.

---

## 2. Complete Unified Monograph & Expository Guides

| Document | Pages | Size | Scope |
| :--- | :---: | :---: | :--- |
| [**`00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf`**](00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf) | **91 pp.** | 975 KB | Complete unified monograph (Sections 1–9 + Appendix A, Theorems A–D): linear ambient dimension, Fourier-free Freiman embeddings, discrete convex geometry over $\mathbb{Z}^r$, pure $`(\mathbb{Z},\mathbb{Q})`$ Reverse Minkowski bounds, Barnes–Wall barriers, and sublattice recovery |
| [**`Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`**](Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) | **102 pp.** | 950 KB | Illustrated visual companion (*The Cost of Entropy*: `33` miniatures across Acts I–V, `46` TikZ diagrams, plus **Bonus: Three Open Problems**, dedicated to Jiří Matoušek) |
| [**`Guide_Field_Guide_Price_of_Discretization_2026.pdf`**](Guide_Field_Guide_Price_of_Discretization_2026.pdf) | **47 pp.** | 561 KB | Concise technical survey (Parts I–III, `11` TikZ diagrams) covering obstructions, soft-Bohr geometry, covering-radius Reverse Minkowski, post-porosity slicing, spectral bounds, and the `v5.0.0` papers `01`–`04` |
| [**`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`**](TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md) | Markdown | Reference | Structural family tree and diagnostic atlas of `40` small-doubling families over $\mathbb{Z}$, `15`-case obstruction map, and the open Strong $\mathrm{PFR}(\mathbb{Z})$ frontier |

---

## 3. Supporting Technical Notes ([`supporting-notes/`](supporting-notes/), `10` PDFs, `177 pp.`)

The ten companion technical notes underlying Sections 4–9 of the monograph and earlier intermediate results are organized in [`supporting-notes/`](supporting-notes/) (with LaTeX sources in [`tex/papers/supporting-notes/`](tex/papers/supporting-notes/)):

| Note | PDF | Pages | Size | Focus |
| :---: | :--- | :---: | :---: | :--- |
| **02** | [`02_Fourier_Free_Lattice_Embeddings_2026.pdf`](supporting-notes/02_Fourier_Free_Lattice_Embeddings_2026.pdf) | 17 pp. | 291 KB | Fourier-free linear-rank universal Freiman $O(k^2)$ lattice embeddings ($d' < 1050k$) and $2^{\Omega(r\log r)}$ hull barriers |
| **03** | [`03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf`](supporting-notes/03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf) | 14 pp. | 282 KB | Sharp $(2m-1)^r$ lattice dilation, $3^{-(r-1)}$ slice log-concavity failure, $64^r$ decomposition, and $(72r^2)^r$ ellipsoid bounds |
| **04** | [`04_Reverse_Minkowski_Barnes_Wall_2026.pdf`](supporting-notes/04_Reverse_Minkowski_Barnes_Wall_2026.pdf) | 18 pp. | 276 KB | Reverse Minkowski bounds without theta functions and Barnes–Wall $K^{\Omega(\log\log K)}$ ambient cover barrier |
| **05** | [`05_Sublattice_Recovery_From_Differences_2026.pdf`](supporting-notes/05_Sublattice_Recovery_From_Differences_2026.pdf) | 14 pp. | 260 KB | Sublattice recovery from difference multiplicities up to $\mathrm{BW}_{32}$ under 75% random deletion |
| **06** | [`06_Rational_Multiplicative_Entropy_2026.pdf`](supporting-notes/06_Rational_Multiplicative_Entropy_2026.pdf) | 16 pp. | 254 KB | Logarithm-free multiplicative entropy $\Psi_N = N^N/\prod c_x^{c_x}$ and algebraic Pinsker/Fannes bounds |
| **07** | [`07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf`](supporting-notes/07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf) | 12 pp. | 227 KB | Rational Padé tilts, sharp $\mathbb{E}[x^4] \le 6\sigma^4+\sigma^2$, and thin-polytope slicing obstructions |
| **08** | [`08_WrapFree_Compression_L2p_Bounds_2026.pdf`](supporting-notes/08_WrapFree_Compression_L2p_Bounds_2026.pdf) | 14 pp. | 249 KB | Wrap-free power-of-2 compression ($Q=2^q$) and lower bounds for non-entropic $L^{2p}$ methods |
| **09** | [`09_Polynomial_Freiman2_Lifts_Mod2_Rank_and_Properization_2026.pdf`](supporting-notes/09_Polynomial_Freiman2_Lifts_Mod2_Rank_and_Properization_2026.pdf) | 20 pp. | 338 KB | Fourier-free polynomial Freiman-2 lift ($r_A < 10.794k$), $10^r$ prime-avoidance properization, and covering-radius Reverse Minkowski |
| **10** | [`10_Pontryagin_Voronoi_Lifting_Cluster_Rectification_and_Basis_Free_HN_2026.pdf`](supporting-notes/10_Pontryagin_Voronoi_Lifting_Cluster_Rectification_and_Basis_Free_HN_2026.pdf) | 25 pp. | 415 KB | Basis-free Harder–Narasimhan reduction, $(14^r, 35^r)$ properization, $4^{-d}$ cluster rectification, and Pontryagin–Voronoi lifting |
| **11** | [`11_Spectral_F2_Laplacian_L4_Doubling_and_Matrix_Fisher_2026.pdf`](supporting-notes/11_Spectral_F2_Laplacian_L4_Doubling_and_Matrix_Fisher_2026.pdf) | 27 pp. | 420 KB | Energy-weighted Freiman-2 Laplacian cube gap $> 8/3$, shifted-autocorrelation collapse, and $L^4$ doubling bounds |

---

## Directory Layout & Offline Reproduction

- **Total in this directory:** `18` compiled PDFs (`459 pp.`, `6.16 MiB` / `6.46 MB`): `5` flagship papers (`01`–`05`), `1` unified monograph (`00`), `2` expository guides (`Guide_*.pdf`), and `10` supporting notes (`supporting-notes/`).
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Full `14`-module Lean `4.34.1` inventory (`666` live-compiled + `348` static-audited theorems, `0` `Classical.choice`/`sorryAx`) and `15`-script exact-arithmetic Python verifier table.
- `tex/` — Complete LaTeX sources (`tex/*.tex`, `tex/papers/`, `tex/papers/supporting-notes/`, `tex/guides/`).
- `lean4/` & `verifiers/` — Offline `Init`-only Lean `4.34.1` modules and stdlib-only Python 3 verifiers:

```bash
python -I -B lean4/verify_lean4.py
python -I -B -u verifiers/verify_12_approximate_freiman2_homomorphisms.py
```
