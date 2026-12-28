<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Additive Combinatorics, Information Theory, Discrete Geometry, and Lie-Type Fourier Analysis

**Author:** David Vostřák ([ORCID `0009-0007-1519-031X`](https://orcid.org/0009-0007-1519-031X)) · **Release:** `v6.1.0` · **License:** [Apache-2.0](../LICENSE) · **13-Volume Treatise:** [`the-cost-of-entropy-treatise/`](the-cost-of-entropy-treatise/) ([DOI `10.5281/zenodo.25728395`](https://doi.org/10.5281/zenodo.25728395)) · **Visual Booklet:** [DOI `10.5281/zenodo.25728404`](https://doi.org/10.5281/zenodo.25728404) · **TeX Sources:** [`tex/`](tex/) · **Python Verifiers:** [`verifiers/`](verifiers/)

This directory contains **31 PDFs (`3,180 pp.` total)**:

1. **The Thirteen-Volume Treatise — *The Cost of Entropy* (Index + Volumes 0–XII, `14` PDFs, `2,651 pp.`):** Located in [`the-cost-of-entropy-treatise/`](the-cost-of-entropy-treatise/), opening with [`CoE_00_Master_Treatise_Index.pdf`](the-cost-of-entropy-treatise/CoE_00_Master_Treatise_Index.pdf) (`19 pp.`) and [`CoE_Vol00_Overture_Anti_CLT_and_Flagship_Results.pdf`](the-cost-of-entropy-treatise/CoE_Vol00_Overture_Anti_CLT_and_Flagship_Results.pdf) (`55 pp.`, placed before Volume I), followed by Volumes I–XII (`2,577 pp.`).
2. **Illustrated Visual Booklet (`00`, `102 pp.`):** [`00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`](00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) (*Shapes on a Grid* — 33 miniatures, 46 diagrams, and 3 open problems; [TeX sources](tex/guides/shapes-on-a-grid/)).
3. **16 Self-Contained Standalone Research Manuscripts (`01`–`16`, `427 pp.`):** Twelve primary papers (`01`–`12`, `313 pp.`) and four additional standalone papers (`13`–`16`, `114 pp.`) in additive combinatorics, information theory, functional inequalities, discrete convex geometry, and finite groups of Lie type, with full LaTeX sources in [`tex/`](tex/) and **7 companion Python 3 verification scripts** in [`verifiers/`](verifiers/).

---

## *The Cost of Entropy* — Thirteen-Volume Treatise & Visual Booklet

- **[`the-cost-of-entropy-treatise/`](the-cost-of-entropy-treatise/README.md) (`14` PDFs, `2,651 pp.`) — *The Cost of Entropy* (Master Treatise Index + Volumes 0–XII):** Full thirteen-volume treatise opening with [`CoE_00_Master_Treatise_Index.pdf`](the-cost-of-entropy-treatise/CoE_00_Master_Treatise_Index.pdf) (`19 pp.`) and [`CoE_Vol00_Overture_Anti_CLT_and_Flagship_Results.pdf`](the-cost-of-entropy-treatise/CoE_Vol00_Overture_Anti_CLT_and_Flagship_Results.pdf) (`55 pp.`), followed by Volumes I–XII (`CoE_Vol01.pdf` through `CoE_Vol12.pdf`).
- **[`00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`](00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) (`102 pp.`) — *The Cost of Entropy: Shapes on a Grid* (Visual Booklet)** ([TeX sources](tex/guides/shapes-on-a-grid/)): An illustrated introduction to discrete convex geometry, entropy, lattice embeddings, and structural obstructions across 33 self-contained miniatures, 46 diagrams, and a closing bonus section on three open problems.

---

## Primary Research Manuscripts (`01`–`12`, `313 pp.` — Individual Zenodo Preprint DOIs)

| # | Manuscript (PDF) | Pages | Zenodo DOI | Main Results | TeX / Verifier |
| :---: | :--- | :---: | :--- | :--- | :--- |
| 01 | **[`01_Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf`](01_Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf)** | 31 pp. | [`10.5281/zenodo.25727171`](https://doi.org/10.5281/zenodo.25727171) | Proper ellipsoidal covers of small-doubling sets $`A \subset \mathbb{Z}`$ with rank $`r < 5.842\,k`$ and at most $`\exp(1.542\,k\ln(2+k) + O(k))`$ translates (and parametric threshold $`(1.54188 + 5.842\,\varepsilon)k\ln(2+k) + O_\varepsilon(k)`$) via nonlinearly priced entropic minimization, with an elementary hand-verifiable constant bound $`C_* < 130/69`$. | [TeX](tex/01_Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.tex) · [`verify_rational_certificates.py`](verifiers/verify_rational_certificates.py) |
| 02 | **[`02_Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf`](02_Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf)** | 16 pp. | [`10.5281/zenodo.25726876`](https://doi.org/10.5281/zenodo.25726876) | Explicit linear-dimension quasipolynomial Freiman–Ruzsa covering over $`\mathbb{Z}`$: reduces the ambient dimension from $`O(k\log k)`$ to linear $`O(k)`$ with fully explicit constants via $`M`$-ary Bohr phase-lattice packing and prime-index linear-hash properization. | [TeX](tex/02_Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.tex) · [`verify_linear_dim_qpfr_constants.py`](verifiers/verify_linear_dim_qpfr_constants.py) |
| 03 | **[`03_Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf`](03_Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf)** | 27 pp. | [`10.5281/zenodo.25727211`](https://doi.org/10.5281/zenodo.25727211) | Scale-integrated zero–one concentration of Gaussian MMSE under small additive entropy growth: proves $`\int_1^S m_X(t)(1 - m_X(t))\,\frac{dt}{t} = O(1 + d)`$ via the I-MMSE relation, score projection identities, and shifted square-root density bounds, with conditional-coordinate multivariate extensions. | [TeX](tex/03_Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.tex) |
| 04 | **[`04_Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf`](04_Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf)** | 24 pp. | [`10.5281/zenodo.25727214`](https://doi.org/10.5281/zenodo.25727214) | Sharp quadratic transport inequalities, late-time logarithmic Sobolev inequalities, and exponential concentration under contractive Markov kernels. | [TeX](tex/04_Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.tex) · [`verify_contractive_transport.py`](verifiers/verify_contractive_transport.py) |
| 05 | **[`05_Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf`](05_Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf)** | 32 pp. | [`10.5281/zenodo.25727271`](https://doi.org/10.5281/zenodo.25727271) | Reverse-channel strong data processing inequalities, universal abelian contraction bounds, and exact Freiman saturation phenomena across discrete additive channels. | [TeX](tex/05_Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.tex) |
| 06 | **[`06_Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf`](06_Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf)** | 9 pp. | [`10.5281/zenodo.25727290`](https://doi.org/10.5281/zenodo.25727290) | A sharp reverse moment inequality for random coordinate insertion channels, quantifying information retention under random coordinate disclosure. | [TeX](tex/06_Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.tex) |
| 07 | **[`07_Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf`](07_Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf)** | 26 pp. | [`10.5281/zenodo.25727292`](https://doi.org/10.5281/zenodo.25727292) | Single-exponential proper convex coverings, Voronoi geometry over $`\mathbb{Z}^r`$, and basis-independent cube-smoothing barriers separating Euclidean smoothing surrogates from lattice covering geometry. | [TeX](tex/07_Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.tex) |
| 08 | **[`08_Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf`](08_Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf)** | 44 pp. | [`10.5281/zenodo.25727296`](https://doi.org/10.5281/zenodo.25727296) | Elementary additive exponential-sum decay, constant-depth $`L^2`$-mixing, and $`\mathrm{Sp} + \mathrm{Sp}`$ structure across all 16 infinite families of finite simple groups of Lie type and the Tits group $`{}^2F_4(2)'`$, without Weil or Deligne cohomology. | [TeX](tex/08_Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.tex) · [`verify_2F4_V26.py`](verifiers/verify_2F4_V26.py), [`verify_classical_bounds.py`](verifiers/verify_classical_bounds.py) |
| 09 | **[`09_Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf`](09_Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf)** | 35 pp. | [`10.5281/zenodo.25727303`](https://doi.org/10.5281/zenodo.25727303) | Sharp logarithmic bounds in bounded-torsion and mixed-torsion entropic polynomial Freiman–Ruzsa theory, establishing tight torsion-order dependence and lower-bound constructions across finite abelian groups. | [TeX](tex/09_Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.tex) |
| 10 | **[`10_Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf`](10_Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf)** | 31 pp. | [`10.5281/zenodo.25727311`](https://doi.org/10.5281/zenodo.25727311) | Analytic covering radii, canonical Harder–Narasimhan Voronoi smoothing flows, and rank-three second-moment extremals of Euclidean lattices. | [TeX](tex/10_Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.tex) |
| 11 | **[`11_Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf`](11_Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf)** | 22 pp. | [`10.5281/zenodo.25727314`](https://doi.org/10.5281/zenodo.25727314) | Universal conditional entropy amplification on $`\mathbb{Z}`$ and sharp small-entropy Skellam limits, certified by an exact rational lower bound above $`1.275`$. | [TeX](tex/11_Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.tex) · [`verify_skellam_minimum.py`](verifiers/verify_skellam_minimum.py) |
| 12 | **[`12_Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf`](12_Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf)** | 16 pp. | [`10.5281/zenodo.25727316`](https://doi.org/10.5281/zenodo.25727316) | Anchored entropic doubling minimizers on $`\mathbb{Z}^d`$: establishes superquadratic shift-KL scaling, dyadic scaling limits, and product rigidity. | [TeX](tex/12_Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.tex) |

---

## Additional Standalone Manuscripts (`13`–`16`, `114 pp.` — Individual Zenodo Preprint DOIs)

| # | Manuscript (PDF) | Pages | Zenodo DOI | Main Results | TeX / Verifier |
| :---: | :--- | :---: | :--- | :--- | :--- |
| 13 | **[`13_Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf`](13_Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf)** | 30 pp. | [`10.5281/zenodo.25727318`](https://doi.org/10.5281/zenodo.25727318) | Reciprocal truncation, inverse Maassen–Uffink entropic uncertainty principles for the discrete Fourier transform, and universal transport bounds. | [TeX](tex/13_Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.tex) |
| 14 | **[`14_Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf`](14_Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf)** | 30 pp. | [`10.5281/zenodo.25727324`](https://doi.org/10.5281/zenodo.25727324) | Sharp abelian and universal non-abelian small-doubling stability, entropic quotient contraction, and exact analysis of the interval doubling threshold. | [TeX](tex/14_Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.tex) |
| 15 | **[`15_Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf`](15_Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf)** | 16 pp. | [`10.5281/zenodo.25727328`](https://doi.org/10.5281/zenodo.25727328) | Hadamard-4 discrete Boltzmann dynamics on $`\mathbb{Z}^d`$: proves the discrete $`H`$-theorem, exact spectral gap bounds, and $`\chi^2`$-blowup regimes. | [TeX](tex/15_Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.tex) |
| 16 | **[`16_Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf`](16_Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf)** | 38 pp. | [`10.5281/zenodo.25727330`](https://doi.org/10.5281/zenodo.25727330) | Additive Laplacians, logarithmic soft Freiman rank via energy-weighted spectral gaps, fourth-moment and Orlicz concentration bounds, and rigid interval obstructions. | [TeX](tex/16_Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.tex) · [`verify_additive_laplacians_rank.py`](verifiers/verify_additive_laplacians_rank.py) |

---

## Companion Verification Scripts (`verifiers/`)

Six scripts require only the Python 3 standard library (`python -I -B -u`) and are executed automatically by the repository root [`verify_quickstart.py`](../verify_quickstart.py) in under 6 seconds total. One numerical check (`verify_contractive_transport.py`) uses `numpy`.

| Script | Dependencies | Companion Paper | Scope |
| :--- | :--- | :--- | :--- |
| [`verify_rational_certificates.py`](verifiers/verify_rational_certificates.py) | Python 3 stdlib | Paper 01 (Ellipsoidal Covers) | Exact `Fraction` certification of all displayed rational bounds, $`r < 5.842\,k`$, and $`C_* < 130/69`$ |
| [`verify_linear_dim_qpfr_constants.py`](verifiers/verify_linear_dim_qpfr_constants.py) | Python 3 stdlib | Paper 02 (Linear-Dimension QPFR) | Exact rational / 60-digit Decimal constant checks and finite Bohr-set instances |
| [`verify_contractive_transport.py`](verifiers/verify_contractive_transport.py) | Python 3 + `numpy` | Paper 04 (Contractive Transport) | Numerical sanity checks for quadratic transport, late-time LSI, and contractive kernels |
| [`verify_2F4_V26.py`](verifiers/verify_2F4_V26.py) | Python 3 stdlib | Paper 08 (Lie Type, $`{}^2F_4`$) | Exact $`\mathbb{F}_2`$ / $`\mathbb{F}_4`$ matrix, cubic form, Coxeter, and rank checks (SHA-256 matched to paper) |
| [`verify_classical_bounds.py`](verifiers/verify_classical_bounds.py) | Python 3 stdlib | Paper 08 (Lie Type, Classical) | Exact rational $`q`$-product bounds and characteristic-2 low-rank checks (SHA-256 matched to paper) |
| [`verify_skellam_minimum.py`](verifiers/verify_skellam_minimum.py) | Python 3 stdlib | Paper 11 (Skellam Limits) | Exact rational certification of the minimum margin above $`1.275`$ (SHA-256 matched to paper) |
| [`verify_additive_laplacians_rank.py`](verifiers/verify_additive_laplacians_rank.py) | Python 3 stdlib | Paper 16 (Additive Laplacians) | Explicit constant and interval-obstruction checks across Theorems and Appendix A |

```bash
# Run all 6 pure-stdlib verifiers offline (< 6 s total):
python -I -B -u verifiers/verify_rational_certificates.py
python -I -B -u verifiers/verify_linear_dim_qpfr_constants.py
python -I -B -u verifiers/verify_2F4_V26.py
python -I -B -u verifiers/verify_classical_bounds.py
python -I -B -u verifiers/verify_skellam_minimum.py
python -I -B -u verifiers/verify_additive_laplacians_rank.py

# Optional numerical check (requires numpy):
python verifiers/verify_contractive_transport.py
```
