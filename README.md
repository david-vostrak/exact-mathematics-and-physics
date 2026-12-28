<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Exact-Arithmetic Theorems in Additive Combinatorics, Discrete Geometry, and Mathematical Physics

**Author:** David Vostřák ([ORCID `0009-0007-1519-031X`](https://orcid.org/0009-0007-1519-031X) · [DataCite Commons](https://commons.datacite.org/orcid.org/0009-0007-1519-031X) · [Publications Web Catalogue](https://david-vostrak.github.io/exact-mathematics-and-physics/)) · **Release:** `v6.1.0` · **Zenodo Archive (Concept DOI):** [`10.5281/zenodo.25714719`](https://doi.org/10.5281/zenodo.25714719) ([`v6.1.0`](https://doi.org/10.5281/zenodo.25714720)) · **License:** [Apache-2.0](LICENSE) · **Quickstart:** [`verify_quickstart.py`](verify_quickstart.py) · **Checksums:** [`SHA256SUMS.txt`](SHA256SUMS.txt) ([OpenTimestamps `.ots`](OPENTIMESTAMPS/))

This unified repository collects **104 research manuscripts (`5,475 pp.` total)** — **70 self-contained single-problem standalone papers** (led by **16 standalone manuscripts** `01`–`16` in `00-pfr-integers-and-discrete-convex-geometry/`, `9–44 pp.` each, `427 pp.` total), the **thirteen-volume treatise *The Cost of Entropy*** (Master Index + Volumes 0–XII, **14 PDFs, `2,651 pp.`** in [`the-cost-of-entropy-treatise/`](00-pfr-integers-and-discrete-convex-geometry/the-cost-of-entropy-treatise/)), **1 illustrated visual booklet** (*The Cost of Entropy: Shapes on a Grid*, `102 pp.`, 33 miniatures, 46 diagrams, 3 open problems), and **19 complete unified monographs** (the 46-page finitary entropy monograph and the 18-volume 2026 monograph library) — together with their accompanying **Python 3 verification scripts** and **standalone Lean `4.34.1` (`Init`-only) proof suites**.

---

## 30-Second Offline Verification

All quickstart verifiers, physics certifiers, and Lean 4 suites run **completely offline** using only Python 3 (standard library `int`/`Fraction`, no third-party packages) and Lean `4.34.1` (core `Init` only, no external library downloads):

```bash
# 1. Single-command quickstart (< 15 s): SHA-256 checks on 00- suite + 6 stdlib verifiers + 8-domain physics (8/8)
python -I -B -u verify_quickstart.py

# 2. Core atomic Lean 4.34.1 libraries (6 packages, 406/406 axiom-free theorems, ~14 s)
python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only

# 3. Full cryptographic integrity check (historical .ots stamps commit 8b2dc54's SHA256SUMS.txt)
sha256sum -c SHA256SUMS.txt
(cd 01-monographs && sha256sum -c MONOGRAPHS_SHA256SUMS.txt)
git show 8b2dc54:SHA256SUMS.txt > SHA256SUMS.8b2dc54.txt && ots verify OPENTIMESTAMPS/SHA256SUMS.txt.ots -f SHA256SUMS.8b2dc54.txt
```

---

## Primary Research Suite (`00-pfr-integers-and-discrete-convex-geometry/`, `31` PDFs, `3,180 pp.`)

**Full Catalogue & Verifiers:** [`00-pfr-integers-and-discrete-convex-geometry/README.md`](00-pfr-integers-and-discrete-convex-geometry/README.md) · **13-Volume Treatise (*The Cost of Entropy*, `14` PDFs, `2,651 pp.`):** [`the-cost-of-entropy-treatise/`](00-pfr-integers-and-discrete-convex-geometry/the-cost-of-entropy-treatise/README.md) ([DOI `10.5281/zenodo.25728395`](https://doi.org/10.5281/zenodo.25728395) · [`Master Index`](00-pfr-integers-and-discrete-convex-geometry/the-cost-of-entropy-treatise/CoE_00_Master_Treatise_Index.pdf), [`Vol. 0 Overture`](00-pfr-integers-and-discrete-convex-geometry/the-cost-of-entropy-treatise/CoE_Vol00_Overture_Anti_CLT_and_Flagship_Results.pdf), Vols. I–XII) · **Visual Booklet (`102 pp.`):** [`00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) ([DOI `10.5281/zenodo.25728404`](https://doi.org/10.5281/zenodo.25728404) · `33` miniatures + 3 open problems, `46` diagrams) · **LaTeX Sources:** [`tex/`](00-pfr-integers-and-discrete-convex-geometry/tex/) · **Python Verifiers:** [`verifiers/`](00-pfr-integers-and-discrete-convex-geometry/verifiers/) (`6` pure-stdlib + `1` NumPy)

### 16 Standalone Research Manuscripts (`01`–`16`, `427 pp.` — Individual Zenodo Preprint DOIs)

1. **[`01_Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/01_Nonlinear_Entropy_Prices_and_Proper_Ellipsoidal_Covers_Over_Z_2026.pdf) (`31 pp.`)** · [DOI `10.5281/zenodo.25727171`](https://doi.org/10.5281/zenodo.25727171) — Proper ellipsoidal covers of small-doubling sets over $`\mathbb{Z}`$ with rank $`r < 5.842\,k`$ and at most $`\exp(1.542\,k\ln(2+k)+O(k))`$ translates via nonlinear entropy prices.
2. **[`02_Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/02_Linear_Dimension_Quasipolynomial_Freiman_Ruzsa_Covering_Over_Z_2026.pdf) (`16 pp.`)** · [DOI `10.5281/zenodo.25726876`](https://doi.org/10.5281/zenodo.25726876) — Linear-dimension $`O(k)`$ quasipolynomial Freiman–Ruzsa covering over $`\mathbb{Z}`$ with explicit constants via $`M`$-ary Bohr phase-lattice packing and prime-index linear-hash properization.
3. **[`03_Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/03_Scale_Integrated_MMSE_Concentration_Under_Small_Entropy_Growth_2026.pdf) (`27 pp.`)** · [DOI `10.5281/zenodo.25727211`](https://doi.org/10.5281/zenodo.25727211) — Scale-integrated zero–one concentration of Gaussian MMSE under small additive entropy growth ($`\int_1^S m_X(t)(1 - m_X(t))\,\frac{dt}{t} = O(1+d)`$) via I-MMSE and shifted square-root density bounds.
4. **[`04_Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/04_Sharp_Quadratic_Transport_Late_Time_LSI_and_Concentration_Under_Contractive_Kernels_2026.pdf) (`24 pp.`)** · [DOI `10.5281/zenodo.25727214`](https://doi.org/10.5281/zenodo.25727214) — Sharp quadratic transport, late-time log-Sobolev inequalities, and concentration under contractive Markov kernels.
5. **[`05_Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/05_Reverse_Channel_SDPI_Universal_Abelian_Contraction_and_Freiman_Saturation_2026.pdf) (`32 pp.`)** · [DOI `10.5281/zenodo.25727271`](https://doi.org/10.5281/zenodo.25727271) — Reverse-channel strong data processing, universal abelian contraction, and Freiman saturation.
6. **[`06_Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/06_Reverse_Moment_Inequality_for_Random_Coordinate_Insertion_2026.pdf) (`9 pp.`)** · [DOI `10.5281/zenodo.25727290`](https://doi.org/10.5281/zenodo.25727290) — A reverse moment inequality for random coordinate insertion channels.
7. **[`07_Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/07_Single_Exponential_Proper_Convex_Coverings_Voronoi_Geometry_and_Smoothing_Barriers_2026.pdf) (`26 pp.`)** · [DOI `10.5281/zenodo.25727292`](https://doi.org/10.5281/zenodo.25727292) — Single-exponential proper convex coverings, Voronoi geometry over $`\mathbb{Z}^r`$, and basis-independent cube-smoothing barriers.
8. **[`08_Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/08_Elementary_Additive_Fourier_Covering_All_16_Families_of_Lie_Type_2026.pdf) (`44 pp.`)** · [DOI `10.5281/zenodo.25727296`](https://doi.org/10.5281/zenodo.25727296) — Elementary additive exponential sums, constant-depth $`L^2`$-mixing, and $`\mathrm{Sp}+\mathrm{Sp}`$ structure across all 16 infinite families of finite simple groups of Lie type and the Tits group $`{}^2F_4(2)'`$.
9. **[`09_Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/09_Sharp_Bounded_and_Mixed_Torsion_Entropic_PFR_2026.pdf) (`35 pp.`)** · [DOI `10.5281/zenodo.25727303`](https://doi.org/10.5281/zenodo.25727303) — Sharp logarithmic bounds in bounded-torsion and mixed-torsion entropic polynomial Freiman–Ruzsa theory.
10. **[`10_Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/10_Analytic_Covering_Radii_Canonical_HN_Voronoi_Flows_and_Rank_Three_Extremals_2026.pdf) (`31 pp.`)** · [DOI `10.5281/zenodo.25727311`](https://doi.org/10.5281/zenodo.25727311) — Analytic covering radii, canonical Harder–Narasimhan Voronoi flows, and rank-three second-moment extremals of Euclidean lattices.
11. **[`11_Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/11_Universal_Conditional_Entropy_Amplification_and_Sharp_Skellam_Limits_2026.pdf) (`22 pp.`)** · [DOI `10.5281/zenodo.25727314`](https://doi.org/10.5281/zenodo.25727314) — Universal conditional entropy amplification on $`\mathbb{Z}`$ and sharp small-entropy Skellam limits.
12. **[`12_Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/12_Anchored_Entropic_Doubling_Minimizers_Superquadratic_Scaling_and_Product_Rigidity_2026.pdf) (`16 pp.`)** · [DOI `10.5281/zenodo.25727316`](https://doi.org/10.5281/zenodo.25727316) — Anchored entropic doubling minimizers on $`\mathbb{Z}^d`$: superquadratic scaling and product rigidity.
13. **[`13_Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/13_Inverse_Maassen_Uffink_DFT_Uncertainty_and_Universal_Transport_2026.pdf) (`30 pp.`)** · [DOI `10.5281/zenodo.25727318`](https://doi.org/10.5281/zenodo.25727318) — Reciprocal truncation, inverse Maassen–Uffink uncertainty for the discrete Fourier transform, and universal transport bounds.
14. **[`14_Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/14_Sharp_Abelian_and_Universal_Non_Abelian_Small_Doubling_Stability_2026.pdf) (`30 pp.`)** · [DOI `10.5281/zenodo.25727324`](https://doi.org/10.5281/zenodo.25727324) — Sharp abelian and universal non-abelian small-doubling stability, quotient contraction, and the interval doubling threshold.
15. **[`15_Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/15_Hadamard_Four_Discrete_Boltzmann_Dynamics_Spectral_Gap_and_Chi_Squared_Blowup_2026.pdf) (`16 pp.`)** · [DOI `10.5281/zenodo.25727328`](https://doi.org/10.5281/zenodo.25727328) — Hadamard-4 discrete Boltzmann dynamics on $`\mathbb{Z}^d`$: $`H`$-theorem, spectral gap, and $`\chi^2`$-blowup.
16. **[`16_Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/16_Additive_Laplacians_Soft_Freiman_Rank_and_Rigid_Obstructions_2026.pdf) (`38 pp.`)** · [DOI `10.5281/zenodo.25727330`](https://doi.org/10.5281/zenodo.25727330) — Additive Laplacians, logarithmic soft Freiman rank, fourth-moment/Orlicz bounds, and rigid interval obstructions.

---

## Selected Main Results Across All 104 Documents

| Area | Headline Result | Paper / Volume | Verification |
| :--- | :--- | :--- | :--- |
| **Additive Combinatorics, Information Theory & Lie-Type Fourier Analysis** | **16 standalone manuscripts (`427 pp.`)** covering proper ellipsoidal covers ($`r < 5.842\,k`$, $`\exp(1.542\,k\ln(2+k)+O(k))`$) and linear-dimension explicit quasipolynomial covering over $`\mathbb{Z}`$; single-exponential convex coverings & cube-smoothing barriers; sharp bounded/mixed-torsion entropic PFR; sharp abelian & universal non-abelian small-doubling stability; additive Laplacians & soft Freiman rank; sharp quadratic transport & late-time LSI; reverse-channel SDPI & random coordinate insertion; scale-integrated Gaussian MMSE concentration; Skellam limits & anchored doubling minimizers; inverse Maassen–Uffink DFT uncertainty; canonical HN Voronoi flows & rank-3 lattice extremals; Hadamard-4 discrete Boltzmann dynamics; and elementary additive Fourier covering across all 16 families of Lie type — accompanied by the **thirteen-volume treatise *The Cost of Entropy*** (Index + Volumes 0–XII, `2,651 pp.`) and the *Visual Booklet* (`102 pp.`). | [`16 Standalone Papers`](00-pfr-integers-and-discrete-convex-geometry/README.md) + [`The Cost of Entropy (Vols. 0–XII)`](00-pfr-integers-and-discrete-convex-geometry/the-cost-of-entropy-treatise/README.md) (`2,651 pp.`) + [`Visual Booklet`](00-pfr-integers-and-discrete-convex-geometry/00_Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) (`102 pp.`) | `6` stdlib Python verifiers + `1` NumPy check |
| **Coding Theory & Gowers Norms** | Complete codeword classification and exact weight enumerator of all $`q`$-ary Grassmann codes $`C(d,n;q)`$ ($`q \ge 3`$) across all symplectic Pfaffian levels below $`w_{\mathrm{sum}}(q) = 1 + q^{-2} + q^{-3} - q^{-5}`$, the sharp $`q=2`$ binary spectrum on $`[0, 357/256]`$, and uniqueness of $`p=2`$ for classical-cubic quartic $`U^4`$ correlation barriers via $`\mathbb{Z}[\zeta_9]`$. | [`Grassmann Codes`](08-additive-combinatorics-and-coding-papers/Grassmann_Codes_Weight_Spectrum_2026.pdf) (`26 pp.`) + [`Quartic U^4`](08-additive-combinatorics-and-coding-papers/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf) (`14 pp.`) | `4` Lean 4 modules (`60` thms) in `07-` |
| **Additive Combinatorics (PFR Barriers)** | Exact $`\mathbb{F}_2`$-linear $`\overline{\Gamma^*}`$ lower barrier $`L^* = \frac{7{,}368{,}615{,}726{,}427}{1{,}696{,}302{,}145{,}520} \approx 4.3439 > \frac{79}{20}`$ for four-input depth-1 Marton–PFR linear programs via the $`K_4`$ edge-star ray: no homogeneous linear information inequality of any finite arity (including Zhang–Yeung, DFZ, and Matúš families) can lower the unified optimum below $`L^*`$. | [`F_2-Linear PFR Barriers`](08-additive-combinatorics-and-coding-papers/F2_Linear_Information_Barriers_Marton_PFR_2026.pdf) (`24 pp.`) | Exact primal–dual rational proof + Lean 4 cores |
| **Non-Abelian Entropic PFR** | Universal finite-index subgroup transfer without normality or solvability (yielding class-independent $`O(\ell(m))`$ PFR on wreath products $`(\mathbb{Z}/p\mathbb{Z}) \wr (\mathbb{Z}/p\mathbb{Z})`$ of class $`p`$), universal small-doubling stability ($`\sigma(X) \le 2^{-11} \implies d_G(X,U_H) \le 2\sigma(X)`$) in every finite group, sharp $`C=1`$ modular-lattice invariance, and $`C_{\mathrm{tel}} \in [5/2, 5]`$. | [`Non-Abelian Entropic PFR`](08-additive-combinatorics-and-coding-papers/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf) (`25 pp.`) | Lean 4 modules in `07-` |
| **Entropy, Non-Shannon & $`\mathbb{Z}^d`$ PFR** | Finitary $`(\mathbb{Z},\mathbb{Q})`$ separation theorem for $`\overline{\Gamma}_4^*`$; minimiser-free Marton covering bounds $`2K^{8.528}`$ (4-copy) and $`2K^{8.3029}`$ (5-copy), surpassing $`4-\sqrt{15}`$ on 4 copies; logarithmic torsion lower bounds $`\mathrm{C}_{\mathrm{ent}}(\mathbb{F}_p^n) > \frac{1}{2}\log_2 p - 0.172`$ & $`\mathrm{C}_{\mathrm{ent}}(G) > \frac{1}{2}\log_2 m - 0.2702`$ ($`m \ge 5`$); linear entropic PFR ($`3710\,\sigma_+[X]`$, using published GGMT $`c=11/2`$) in finite 2-groups with $`\lvert \Phi(G) \rvert \le 2`$; and polynomial convex covering across 10 structured classes in $`\mathbb{Z}^d`$. | [`Complete Monograph`](05-choice-free-entropy-and-pfr/00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf) + [5 Papers](05-choice-free-entropy-and-pfr/) | `1,169` Lean 4 thms + `15/15` Python certifiers |
| **Optimization, Coding & HDX** | Negative answer to the second question of Bandeira's Open Problem 10.3 ($`\Omega(\sqrt{L}/\ln L)`$ pure-noise SDP gap); exact Berg–Nikolaev closure $`\gamma_{\mathrm{BN}}(X_{5,7}) = 281/56`$; negative coarse Ricci curvature on the discrete Heisenberg group ($`\le -93/4096`$); universal $`3/2`$ Hypermetric–SDP Grothendieck barrier and $`\mathrm{SoS}_4`$ incomparability; `[[288,12,18]]` bivariate-bicycle qLDPC distance; Duursma's RH for all 65 Type III ($`n \le 452`$, all $`n`$ cutoff) and 476 Type II ($`g \le 1309`$) extremal self-dual codes. | [`Expanders & Metric`](01-monographs/Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf) (`96 pp.`), [`Grothendieck & Coding`](01-monographs/Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf) (`63 pp.`) + [17 Papers](01-monographs/standalone-papers/README.md) | Lean 4 packages in `04-` & `07-` |
| **Combinatorics, Geometry & Knots** | Exact asymptotic Lubell constant $`\ell(D_5) = 13/4`$, Chain-Reversal flag bounds for $`D_6, D_{11}, D_{12}, D_{14}`$, Frankl union-closed ceiling $`\hat{c} > 0.382885`$; 12 of 15 open codegree Turán entries in Balogh–Clemen–Lidický Table 1 strictly improved; universal Sidorenko reflection-cut barriers (`RC = 0`); $`E_8`$/Leech $`\Lambda_{24}`$ modular positivity (`82/82 []`) and 24-cell refutation; integral $`E_6(\mathbb{Z})/E_7(\mathbb{Z})`$ and two-sided Brittenham–Hermiller unknotting non-additivity. | [`Hypergraphs`](01-monographs/Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf), [`Posets`](01-monographs/Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf), [`Discrete Geometry`](01-monographs/Exact_Algebraic_Discrete_Geometry_2026.pdf), [`Algebras & Knots`](01-monographs/Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf) + [17 Papers](01-monographs/standalone-papers/README.md) | Lean 4 packages in `04-` & `07-` |
| **Quantum Many-Body, Chemistry & Gauge Spectra** | 3D transverse-field Ising critical window $`h_c^{\mathrm{3D}} \in [5.0208, 5.4180]`$ on $`C_{33}`$ ($`2^{33}`$ states, conditional on named DLS/GKS bridges), Simon–Lieb upper bounds (`C_33 <= 5.4260 / 5.4180`), and GKS-free commutator-shifted lower bound $`h_c^{\mathrm{3D}} \ge 5.00`$; exact two-sided `v2RDM` molecular bounds (exposing a $`4.2 \times 10^{-8}\,\mathrm{Ha}`$ double-precision SDP bound inversion on square $`\mathrm{H}_4`$); 2D/3D Hubbard Mott brackets, kagome/pyrochlore spin bounds; 0+1D $`SU(2)/SU(3)`$ Yang–Mills matrix-model mass gaps; 1D/2D/3D exact conformal bootstrap; and eight additional certified physics benchmarks. | [`06-`](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf) (`20 pp.`), [`6 Physics Monographs`](01-monographs/README.md) + [10 Physics Papers](01-monographs/standalone-papers/README.md) | `10/10` + `8/8` exact Python certifiers + Lean 4 cores |

---

## Standalone Research Papers & Finitary Entropy Suite (`05-`, `06-`, `08-` — Individual Zenodo DOIs)

1. **Finitary Entropic Additive Combinatorics & PFR Suite (`6` PDFs, `154 pp.`):** [`05-choice-free-entropy-and-pfr/README.md`](05-choice-free-entropy-and-pfr/README.md) — [`Complete Monograph`](05-choice-free-entropy-and-pfr/00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf) (`46 pp.`, [DOI `10.5281/zenodo.25728408`](https://doi.org/10.5281/zenodo.25728408)) plus 5 disjoint single-problem papers: [`Gamma_4^* Non-Polyhedrality`](05-choice-free-entropy-and-pfr/01_Finitary_Shannon_Calculus_and_Nonpolyhedrality_of_Gamma4_2026.pdf) (`22 pp.`, [DOI `10.5281/zenodo.25728411`](https://doi.org/10.5281/zenodo.25728411)), [`Minimizer-Free Marton over F_2^n`](05-choice-free-entropy-and-pfr/02_Minimizer_Free_Marton_Conjecture_Over_F2_2026.pdf) (`20 pp.`, [DOI `10.5281/zenodo.25728415`](https://doi.org/10.5281/zenodo.25728415)), [`Torsion Barriers & Fiber Negativity`](05-choice-free-entropy-and-pfr/03_Torsion_Barriers_and_Fiber_Negativity_in_Entropic_PFR_2026.pdf) (`20 pp.`, [DOI `10.5281/zenodo.25728419`](https://doi.org/10.5281/zenodo.25728419)), [`Quotient Contraction & 2-Groups PFR`](05-choice-free-entropy-and-pfr/04_Entropic_Quotient_Contraction_and_Linear_PFR_in_Finite_2_Groups_2026.pdf) (`21 pp.`, [DOI `10.5281/zenodo.25728425`](https://doi.org/10.5281/zenodo.25728425)), and [`Max-Convolution & Z^d Convex Covering`](05-choice-free-entropy-and-pfr/05_Max_Convolution_and_Polynomial_Convex_Covering_in_Zd_2026.pdf) (`25 pp.`, [DOI `10.5281/zenodo.25728427`](https://doi.org/10.5281/zenodo.25728427)).
2. **Grassmann Codes Weight Spectrum (`26 pp.`):** [`Grassmann_Codes_Weight_Spectrum_2026.pdf`](08-additive-combinatorics-and-coding-papers/Grassmann_Codes_Weight_Spectrum_2026.pdf) · [DOI `10.5281/zenodo.25728435`](https://doi.org/10.5281/zenodo.25728435) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Grassmann_Codes_Weight_Spectrum_2026.tex))
3. **Quartic $`U^4`$ Uniformity Barriers in Characteristic Two (`14 pp.`):** [`Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf`](08-additive-combinatorics-and-coding-papers/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf) · [DOI `10.5281/zenodo.25728446`](https://doi.org/10.5281/zenodo.25728446) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.tex))
4. **Exact $`\mathbb{F}_2`$-Linear $`\Gamma^*`$ Barriers for Depth-1 Marton–PFR (`24 pp.`):** [`F2_Linear_Information_Barriers_Marton_PFR_2026.pdf`](08-additive-combinatorics-and-coding-papers/F2_Linear_Information_Barriers_Marton_PFR_2026.pdf) · [DOI `10.5281/zenodo.25728433`](https://doi.org/10.5281/zenodo.25728433) ([TeX](08-additive-combinatorics-and-coding-papers/tex/F2_Linear_Information_Barriers_Marton_PFR_2026.tex))
5. **Non-Abelian Entropic PFR Subgroup Transfer (`25 pp.`):** [`Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf`](08-additive-combinatorics-and-coding-papers/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf) · [DOI `10.5281/zenodo.25728440`](https://doi.org/10.5281/zenodo.25728440) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.tex))
6. **Exact Rational Certification Across Eight Problems in Physics & Physical Chemistry (`20 pp.`):** [`06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf`](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf) · [DOI `10.5281/zenodo.25728429`](https://doi.org/10.5281/zenodo.25728429) ([TeX](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.tex))

---

## Independent Verification (Full Offline Suites)

All core verification scripts and Lean 4 proofs run offline using only Lean `4.34.1` (core `Init`, no `Classical.choice` or `sorry`) and Python 3 (standard library `int`/`Fraction`), accompanied by negative unit tests verifying that perturbed certificates fail cleanly:

```bash
# 0. Quickstart (< 15 s): 00- SHA-256 + 6 stdlib verifiers + 8-domain physics (8/8)
python -I -B -u verify_quickstart.py

# 1. Optional NumPy numerical check for contractive transport & late-time LSI
python 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_contractive_transport.py

# 2. Core atomic Lean 4 libraries (6 packages, 406/406 axiom-free theorems, ~14 s)
python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only

# 3. Quantum many-body, 2-RDM chemistry, Hubbard & Yang–Mills certifiers (10/10 PASS)
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/verify_all_physics.py

# 4. Eight-domain exact physics certifiers (8/8 PASS, < 3 s)
python -I -X utf8 -B 06-eight-domain-exact-physics-certifiers/verifiers/verify_all_eight_physics.py

# 5. Entropic additive combinatorics & PFR suites (15/15 Python certifiers + 1,169 Lean 4 theorems)
python -I -X utf8 -B 05-choice-free-entropy-and-pfr/verifiers/verify_all_elementary_certificates.py
python -I -X utf8 -B 05-choice-free-entropy-and-pfr/lean4/verify_all_lean4.py

# 6. Cryptographic integrity verification
sha256sum -c SHA256SUMS.txt
(cd 01-monographs && sha256sum -c MONOGRAPHS_SHA256SUMS.txt)
```

For quick standalone checking of individual certificates, `lean 05-choice-free-entropy-and-pfr/lean4/MartonAndTorsionCertificates.lean` verifies 7/7 axiom-free Marton and torsion theorems in ~8 s, and all 20 standalone modules in [`07-additional-lean4-modules/`](07-additional-lean4-modules/MANIFEST.md) (`588` verified theorems) compile directly via `lean <file>`.

---

## Monograph Library & 44 Disjoint Single-Problem Papers (`01-monographs/`, `18` Volumes + `44` Papers, `2,032 pp.`)

For focused reading on any single problem from the literature, all 17 scientific monographs have been partitioned into **44 disjoint, self-contained `15–25 pp.` standalone papers (`954 pp.`)** in [`01-monographs/standalone-papers/README.md`](01-monographs/standalone-papers/README.md) (with full LaTeX sources in [`01-monographs/standalone-papers/tex/`](01-monographs/standalone-papers/tex/)). Every volume also ships with a reviewer service card in [`01-monographs/COMPANION_SERVICE_INDEX.md`](01-monographs/COMPANION_SERVICE_INDEX.md) and exact checksums in [`01-monographs/MONOGRAPHS_SHA256SUMS.txt`](01-monographs/MONOGRAPHS_SHA256SUMS.txt) and [`01-monographs/GOLD_18_VOLUMES_MANIFEST.json`](01-monographs/GOLD_18_VOLUMES_MANIFEST.json).

| Topic | PDF Monograph | Pages | Subject Scope |
| :--- | :--- | :---: | :--- |
| **Series Index** | [`00_Series_Index_and_Architectural_Guide_2026.pdf`](01-monographs/00_Series_Index_and_Architectural_Guide_2026.pdf) | 42 pp. | Master Index, Architectural Guide, and Series Catalogue |
| **Algebraic Foundations** | [`Choice_Free_Algebraic_Foundations_of_Mathematical_Physics_2026.pdf`](01-monographs/Choice_Free_Algebraic_Foundations_of_Mathematical_Physics_2026.pdf) | 52 pp. | Algebraic Foundations of Mathematical Physics, Finite Thermodynamics, and Quantum Nonlocality |
| **Extremal Hypergraphs** | [`Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf`](01-monographs/Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf) | 63 pp. | Extremal Hypergraphs, Codegree Turán Densities, and Hypercube Bounds |
| **Sidorenko & Ramsey** | [`Sidorenko_Reflection_Cut_Obstructions_and_Ramsey_Multiplicity_2026.pdf`](01-monographs/Sidorenko_Reflection_Cut_Obstructions_and_Ramsey_Multiplicity_2026.pdf) | 43 pp. | Sidorenko Reflection-Cut Obstructions and Exact Ramsey Multiplicity |
| **Extremal Posets** | [`Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf`](01-monographs/Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf) | 74 pp. | Extremal Posets, Boolean Lattices, Chain-Reversal Flag Algebras, and Union-Closed Entropy |
| **Discrete Geometry** | [`Exact_Algebraic_Discrete_Geometry_2026.pdf`](01-monographs/Exact_Algebraic_Discrete_Geometry_2026.pdf) | 61 pp. | Kissing Numbers, Sphere Packing, Equiangular Lines, and Legendre Pairs |
| **Additive & Spencer** | [`Entropic_Additive_Combinatorics_and_Group_Matrix_Spencer_2026.pdf`](01-monographs/Entropic_Additive_Combinatorics_and_Group_Matrix_Spencer_2026.pdf) | 60 pp. | Entropic Additive Combinatorics, Non-Abelian Extensions, and Group-Matrix Spencer Discrepancy |
| **Polynomial Method** | [`Orthogonality_Graph_Spectra_Polynomial_Method_and_Graph_Regularity_2026.pdf`](01-monographs/Orthogonality_Graph_Spectra_Polynomial_Method_and_Graph_Regularity_2026.pdf) | 65 pp. | Orthogonality Graph Spectra, Polynomial Method, Haemers Minrank, and Graph Regularity |
| **Nonlocality & Galois** | [`Quantum_Nonlocality_Galois_Obstructions_and_NonShannon_Information_2026.pdf`](01-monographs/Quantum_Nonlocality_Galois_Obstructions_and_NonShannon_Information_2026.pdf) | 56 pp. | Quantum Nonlocality, Galois Obstructions, and Non-Shannon Information Inequalities |
| **Grothendieck & Coding** | [`Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf`](01-monographs/Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf) | 63 pp. | Grothendieck Inequalities, Degree-4 SoS Barriers, Bivariate Bicycle qLDPC Codes, and Duursma's RH |
| **Expanders & Metric** | [`Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf`](01-monographs/Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf) | 96 pp. | Nonlinear Spectral Gaps, Algebraic Boolean Analysis, Circulant Synchronization, and Metric Geometry |
| **Control & PQC** | [`Exact_Algebraic_Control_Positivity_and_Post_Quantum_Arithmetic_2026.pdf`](01-monographs/Exact_Algebraic_Control_Positivity_and_Post_Quantum_Arithmetic_2026.pdf) | 57 pp. | Exact Algebraic Positivity for Nonlinear Control, Neural Robustness, and NIST PQC Arithmetic |
| **Algebras & Knots** | [`Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf`](01-monographs/Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf) | 69 pp. | Integral Exceptional Algebras, Knot Invariants, and Algebraic Graph Determinants |
| **Quantum Ising** | [`Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf`](01-monographs/Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf) | 67 pp. | Rigorous Critical-Field Enclosures and Spectral Bounds for 2D and 3D Quantum Ising Models |
| **2-RDM Chemistry** | [`Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf`](01-monographs/Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf) | 48 pp. | Exact Rational Two-Electron Reduced-Density-Matrix Bounds in Molecular Quantum Chemistry |
| **Hubbard & Spins** | [`Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf`](01-monographs/Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf) | 65 pp. | Exact Rational Bounds for Fermi–Hubbard Lattices and Frustrated Quantum Antiferromagnets |
| **Yang–Mills & Spectra** | [`Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf`](01-monographs/Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf) | 67 pp. | Exact Spectral Enclosures for 0+1D Yang–Mills Matrix Mechanics, Matrix Models, and Atomic Spectra |
| **Conformal Bootstrap** | [`Exact_Rational_Conformal_Bootstrap_for_1D_2D_and_3D_CFT_2026.pdf`](01-monographs/Exact_Rational_Conformal_Bootstrap_for_1D_2D_and_3D_CFT_2026.pdf) | 30 pp. | Exact Rational Conformal Bootstrap for 1D $`\mathrm{SL}(2,\mathbb{R})`$, 2D Ising, and 3D Ising Benchmarks |

---

## Repository Structure

```text
exact-mathematics-and-physics/
├── 00-pfr-integers-and-discrete-convex-geometry/  Primary research suite (31 PDFs / 3,180 pp.: 16 standalone papers 01-16, 13-volume treatise The Cost of Entropy Vols. 0-XII in the-cost-of-entropy-treatise/ [14 PDFs / 2,651 pp.], Visual Booklet 00 [102 pp.], tex/, 7 companion .py verifiers)
├── 01-monographs/                             18 research monographs (1,078 pp.) + 44 disjoint standalone papers (954 pp., standalone-papers/) + service index
├── 02-atomic-lean4/                           6 standalone Lean 4.34.1 libraries (406/406 axiom-free theorems)
├── 03-quantum-physics-certifiers/             10 exact-rational physics & chemistry certifiers (verify_all_physics.py)
├── 04-discrete-math-lean4/                    61 standalone Lean 4.34.1 packages (445 files)
│   ├── choice-free-foundations/               49 packages (45 discrete-math pillars + 4 discrete-physics bundles)
│   ├── extremal-combinatorics/                7 packages (Fano, hypercubes, diamond/D5/D6, kissing 8/24, pretzel)
│   ├── discrete-geometry-and-sdp/             3 packages (Energy LP, Unified Kissing, exact rational MRA SDP)
│   └── topology-pqc-and-qldpc/                2 packages (Integral E6/E7 over Z, two-sided unknotting)
├── 05-choice-free-entropy-and-pfr/            Finitary entropy, Matúš/DFZ & PFR suite (6 PDFs / 154 pp., tex/, 1,169 Lean 4 thms, 15/15 verifiers)
├── 06-eight-domain-exact-physics-certifiers/  8 exact-rational physics certifiers (20 pp. PDF, 8/8 PASS)
├── 07-additional-lean4-modules/               20 standalone Init-only Lean 4.34.1 modules (588 verified theorems; MANIFEST.md)
│   ├── additive-entropy-and-grassmann/        11 modules (235 thms: Grassmann Pfaffian/U^4, non-abelian PFR, graph AM-GM, thermo)
│   └── physics-and-monographs/                9 modules (353 thms: Vol I, M1b/M2/M3, M7b, M8/M10a, M12–M15, Paper 06)
├── 08-additive-combinatorics-and-coding-papers/ 4 standalone manuscripts (89 pp.): Grassmann codes, U^4 barriers, Γ* PFR barriers, non-abelian PFR
├── OPENTIMESTAMPS/                            OpenTimestamps (.ots) cryptographic timestamp proofs for SHA256SUMS.txt
├── .github/workflows/verify.yml               Automated CI: checksums, quickstart, atomic Lean 4 audit, 10/10 physics suite
├── verify_quickstart.py                       Single-command (< 15 s) offline quickstart verifier (stdlib Python 3)
├── CITATION.cff                               Machine-readable citation metadata (v6.1.0)
├── .zenodo.json                               Zenodo archive metadata (v6.1.0)
├── LICENSE                                    Apache-2.0
├── extended-certificates-archive-v1.1.2.zip.sha256     SHA-256 sidecar for GitHub Release archive asset
├── extended-certificates-supplement-v1.1.2.zip.sha256  SHA-256 sidecar for GitHub Release supplement asset
└── SHA256SUMS.txt                             SHA-256 manifest of all tracked repository files
```

The 61 standalone packages in [`04-discrete-math-lean4/`](04-discrete-math-lean4/README.md) cover $`E_8`$/Leech $`\Lambda_{24}`$ modular-forms positivity (`82/82` axiom-free), high-dimensional expanders (`72/72`), Hoffman–Delsarte bounds (`45/45`), discrete variational/field-theory/thermodynamics theorems (`1,652` theorems), integral Freudenthal–Tits $`E_6/E_7`$ over $`\mathbb{Z}`$, and two-sided Brittenham–Hermiller unknotting verification. The root `SHA256SUMS.txt` covers every tracked file in the repository, while `01-monographs/MONOGRAPHS_SHA256SUMS.txt` provides an independent manifest for the monograph library.

---

## Extended Certificates Archives (GitHub Release Assets)

To keep this Git repository fast to clone, the extended raw JSON, SDP, binary witness, and archival Lean 4 certificate collections (`1,292` files across two archives) are distributed as companion GitHub Release assets alongside their `.sha256` sidecars:

| Release Asset | Files | Compressed Size | Uncompressed Size | SHA-256 Digest |
| :--- | ---: | ---: | ---: | :--- |
| `extended-certificates-archive-v1.1.2.zip` | 806 | `167.49 MB` (`167,491,014 B`) | `387.50 MB` (`387,504,594 B`) | `cfd5ca223866ef1ff4440b43008920e61d69f7f9343fd11d701dddd51db037f5` |
| `extended-certificates-supplement-v1.1.2.zip` | 486 | `4.36 MB` (`4,362,854 B`) | `20.47 MB` (`20,471,751 B`) | `0d922f68657dcbbaea234ca813369a15eb5686b60fc63b7bc4ef39d69f7e5cac` |

Verify after download using the committed sidecars:

```bash
sha256sum -c extended-certificates-archive-v1.1.2.zip.sha256
sha256sum -c extended-certificates-supplement-v1.1.2.zip.sha256
```

The primary archive (`806` files) contains raw JSON/Seidel/binary flag-algebra and packing certificate tables, extended 2D/3D lattice and QFT certificate folders, standalone Python verifiers, and additional quantum-physics Lean 4 packages. The supplement archive (`486` files) contains archival Lean 4 packages (`M7b` BB qLDPC & Duursma Type III, `M8` Ollivier–Ricci & Vershik, `M10a` control/PQC, `M10b` exceptional algebras & knots, `M13`–`M14` physics bundles) and additional witness tables referenced in `01-monographs/COMPANION_SERVICE_INDEX.md`.
