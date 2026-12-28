<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Additive Combinatorics, Information Theory, Discrete Geometry, and Lie-Type Fourier Analysis

**Author:** David Vostřák · **Release:** `v6.0.0` · **License:** [Apache-2.0](../LICENSE) · **TeX Sources:** [`tex/`](tex/) · **Python Verifiers:** [`verifiers/`](verifiers/)

This directory contains **17 standalone PDFs (`529 pp.` total)**: **16 self-contained research manuscripts (`427 pp.`)** in additive combinatorics, information theory, functional inequalities, discrete convex geometry, and finite groups of Lie type, accompanied by the **102-page illustrated expository companion *The Cost of Entropy*** (33 miniatures, 46 diagrams, and 3 open problems), full LaTeX sources in [`tex/`](tex/), and **7 companion Python 3 verification scripts** in [`verifiers/`](verifiers/).

Every manuscript is standalone and self-contained. In `v6.0.0`, the previous multi-part monograph and supporting-note layout in this directory was reorganized into these 16 independent papers plus *The Cost of Entropy*.

---

## Visual Expository Companion

- **[`Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`](Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) (`102 pp.`) — *The Cost of Entropy: Shapes on a Grid*** ([TeX sources](tex/guides/shapes-on-a-grid/)): An illustrated introduction to discrete convex geometry, entropy, lattice embeddings, and structural obstructions across 33 self-contained miniatures, 46 diagrams, and a closing bonus section on three open problems.

---

## Standalone Research Manuscripts (`16` Papers, `427 pp.`)

### I. Additive Combinatorics, Covering Bounds, and Small-Doubling Structure

| # | Manuscript (PDF) | Pages | Main Results | TeX / Verifier |
| :---: | :--- | :---: | :--- | :--- |
| 1 | **[`Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf`](Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf)** | 16 pp. | Explicit linear-dimension quasipolynomial Freiman–Ruzsa covering over $`\mathbb{Z}`$: reduces the ambient dimension from $`O(k\log k)`$ to linear $`O(k)`$ with fully explicit constants via $`M`$-ary Bohr phase-lattice packing and prime-index linear-hash properization. | [TeX](tex/Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.tex) · [`verify_linear_dim_qpfr_constants.py`](verifiers/verify_linear_dim_qpfr_constants.py) |
| 2 | **[`Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf`](Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf)** | 31 pp. | Proper ellipsoidal covers of small-doubling sets $`A \subset \mathbb{Z}`$ with rank $`r < 5.842\,k`$ and at most $`\exp(1.542\,k\ln(2+k) + O(k))`$ translates (and parametric threshold $`(1.54188 + 5.842\,\varepsilon)k\ln(2+k) + O_\varepsilon(k)`$) via nonlinearly priced entropic minimization, with an elementary hand-verifiable constant bound $`C_* < 130/69`$. | [TeX](tex/Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.tex) · [`verify_rational_certificates.py`](verifiers/verify_rational_certificates.py) |
| 3 | **[`Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf`](Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf)** | 26 pp. | Single-exponential proper convex coverings, Voronoi geometry over $`\mathbb{Z}^r`$, and basis-independent cube-smoothing barriers separating Euclidean smoothing surrogates from lattice covering geometry. | [TeX](tex/Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.tex) |
| 4 | **[`Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf`](Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf)** | 35 pp. | Sharp logarithmic bounds in bounded-torsion and mixed-torsion entropic polynomial Freiman–Ruzsa theory, establishing tight torsion-order dependence and lower-bound constructions across finite abelian groups. | [TeX](tex/Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.tex) |
| 5 | **[`Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf`](Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf)** | 30 pp. | Sharp abelian and universal non-abelian small-doubling stability, entropic quotient contraction, and exact analysis of the interval doubling threshold. | [TeX](tex/Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.tex) |
| 6 | **[`Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf`](Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf)** | 38 pp. | Additive Laplacians, logarithmic soft Freiman rank via energy-weighted spectral gaps, fourth-moment and Orlicz concentration bounds, and rigid interval obstructions. | [TeX](tex/Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.tex) · [`verify_additive_laplacians_rank.py`](verifiers/verify_additive_laplacians_rank.py) |

### II. Information Theory, Functional Inequalities, and Entropic Variational Theory

| # | Manuscript (PDF) | Pages | Main Results | TeX / Verifier |
| :---: | :--- | :---: | :--- | :--- |
| 7 | **[`Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf`](Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf)** | 24 pp. | Sharp quadratic transport inequalities, late-time logarithmic Sobolev inequalities, and exponential concentration under contractive Markov kernels. | [TeX](tex/Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.tex) · [`verify_contractive_transport.py`](verifiers/verify_contractive_transport.py) |
| 8 | **[`Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf`](Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf)** | 32 pp. | Reverse-channel strong data processing inequalities, universal abelian contraction bounds, and exact Freiman saturation phenomena across discrete additive channels. | [TeX](tex/Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.tex) |
| 9 | **[`Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf`](Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf)** | 9 pp. | A sharp reverse moment inequality for random coordinate insertion channels, quantifying information retention under random coordinate disclosure. | [TeX](tex/Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.tex) |
| 10 | **[`Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf`](Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf)** | 27 pp. | Scale-integrated zero–one concentration of Gaussian MMSE under small additive entropy growth: proves $`\int_1^S m_X(t)(1 - m_X(t))\,\frac{dt}{t} = O(1 + d)`$ via the I-MMSE relation, score projection identities, and shifted square-root density bounds, with conditional-coordinate multivariate extensions. | [TeX](tex/Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.tex) |
| 11 | **[`Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf`](Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf)** | 22 pp. | Universal conditional entropy amplification on $`\mathbb{Z}`$ and sharp small-entropy Skellam limits, certified by an exact rational lower bound above $`1.275`$. | [TeX](tex/Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.tex) · [`verify_skellam_minimum.py`](verifiers/verify_skellam_minimum.py) |
| 12 | **[`Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf`](Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf)** | 16 pp. | Anchored entropic doubling minimizers on $`\mathbb{Z}^d`$: establishes superquadratic shift-KL scaling, dyadic scaling limits, and product rigidity. | [TeX](tex/Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.tex) |
| 13 | **[`Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf`](Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf)** | 30 pp. | Reciprocal truncation, inverse Maassen–Uffink entropic uncertainty principles for the discrete Fourier transform, and universal transport bounds. | [TeX](tex/Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.tex) |

### III. Lattice Geometry, Discrete Boltzmann Dynamics, and Finite Groups of Lie Type

| # | Manuscript (PDF) | Pages | Main Results | TeX / Verifier |
| :---: | :--- | :---: | :--- | :--- |
| 14 | **[`Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf`](Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf)** | 31 pp. | Analytic covering radii, canonical Harder–Narasimhan Voronoi smoothing flows, and rank-three second-moment extremals of Euclidean lattices. | [TeX](tex/Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.tex) |
| 15 | **[`Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf`](Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf)** | 16 pp. | Hadamard-4 discrete Boltzmann dynamics on $`\mathbb{Z}^d`$: proves the discrete $`H`$-theorem, exact spectral gap bounds, and $`\chi^2`$-blowup regimes. | [TeX](tex/Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.tex) |
| 16 | **[`Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf`](Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf)** | 44 pp. | Elementary additive exponential-sum decay, constant-depth $`L^2`$-mixing, and $`\mathrm{Sp} + \mathrm{Sp}`$ structure across all 16 infinite families of finite simple groups of Lie type and the Tits group $`{}^2F_4(2)'`$, without Weil or Deligne cohomology. | [TeX](tex/Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.tex) · [`verify_2F4_V26.py`](verifiers/verify_2F4_V26.py), [`verify_classical_bounds.py`](verifiers/verify_classical_bounds.py) |

---

## Companion Verification Scripts (`verifiers/`)

Six scripts require only the Python 3 standard library (`python -I -B -u`) and are executed automatically by the repository root [`verify_quickstart.py`](../verify_quickstart.py) in under 6 seconds total. One numerical check (`verify_contractive_transport.py`) uses `numpy`.

| Script | Dependencies | Companion Paper | Scope |
| :--- | :--- | :--- | :--- |
| [`verify_linear_dim_qpfr_constants.py`](verifiers/verify_linear_dim_qpfr_constants.py) | Python 3 stdlib | Paper 1 (Linear-Dimension QPFR) | Exact rational / 60-digit Decimal constant checks and finite Bohr-set instances |
| [`verify_rational_certificates.py`](verifiers/verify_rational_certificates.py) | Python 3 stdlib | Paper 2 (Ellipsoidal Covers) | Exact `Fraction` certification of all displayed rational bounds and $`C_* < 130/69`$ |
| [`verify_additive_laplacians_rank.py`](verifiers/verify_additive_laplacians_rank.py) | Python 3 stdlib | Paper 6 (Additive Laplacians) | Explicit constant and interval-obstruction checks across Theorems and Appendix A |
| [`verify_skellam_minimum.py`](verifiers/verify_skellam_minimum.py) | Python 3 stdlib | Paper 11 (Skellam Limits) | Exact rational certification of the minimum margin above $`1.275`$ (SHA-256 matched to paper) |
| [`verify_2F4_V26.py`](verifiers/verify_2F4_V26.py) | Python 3 stdlib | Paper 16 (Lie Type, $`{}^2F_4`$) | Exact $`\mathbb{F}_2`$ / $`\mathbb{F}_4`$ matrix, cubic form, Coxeter, and rank checks (SHA-256 matched to paper) |
| [`verify_classical_bounds.py`](verifiers/verify_classical_bounds.py) | Python 3 stdlib | Paper 16 (Lie Type, Classical) | Exact rational $`q`$-product bounds and characteristic-2 low-rank checks (SHA-256 matched to paper) |
| [`verify_contractive_transport.py`](verifiers/verify_contractive_transport.py) | Python 3 + `numpy` | Paper 7 (Contractive Transport) | Numerical sanity checks for quadratic transport, late-time LSI, and contractive kernels |

```bash
# Run all 6 pure-stdlib verifiers offline (< 6 s total):
python -I -B -u verifiers/verify_linear_dim_qpfr_constants.py
python -I -B -u verifiers/verify_rational_certificates.py
python -I -B -u verifiers/verify_additive_laplacians_rank.py
python -I -B -u verifiers/verify_skellam_minimum.py
python -I -B -u verifiers/verify_2F4_V26.py
python -I -B -u verifiers/verify_classical_bounds.py

# Optional numerical check (requires numpy):
python verifiers/verify_contractive_transport.py
```
