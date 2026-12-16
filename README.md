<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Exact-Arithmetic Theorems in Additive Combinatorics, Discrete Geometry, and Mathematical Physics

**Author:** David Vostřák · **Release:** `v5.0.0` · **Zenodo Preprint (v2):** [`10.5281/zenodo.25204723`](https://doi.org/10.5281/zenodo.25204723) · **License:** [Apache-2.0](LICENSE) · **Quickstart:** [`verify_quickstart.py`](verify_quickstart.py) · **Checksums:** [`SHA256SUMS.txt`](SHA256SUMS.txt) ([Bitcoin `.ots`](OPENTIMESTAMPS/SHA256SUMS.txt.ots))

This unified repository collects **89 research manuscripts (`2,749 pp.` total)** — **67 self-contained `4–27 pp.` single-problem standalone papers** (each targeting one concrete problem from the mathematics or mathematical-physics literature), **2 expository guides** (including the 101-page illustrated storybook *The Cost of Entropy* with 33 miniatures and 46 diagrams, and the 47-page technical survey *Field Guide to the Price of Discretization*), and **20 complete unified monographs** (including the 91-page flagship $`\mathrm{PFR}(\mathbb{Z})`$ monograph, the 46-page finitary entropy monograph, and the 18-volume 2026 monograph library) — together with their accompanying **exact integer/rational Python 3 verifiers** and **standalone Lean `4.34.1` (`Init`-only) proof suites**.

Every quantitative inequality in the positive core is certified in exact integer or rational arithmetic with strict outward decimal rounding — eliminating floating-point drift and non-constructive choice — while explicitly separating finite algebraic theorems from external analytic, Euclidean-limit, or thermodynamic models and from remaining open problems.

---

## 30-Second Offline Verification

All verifiers and Lean 4 modules run **completely offline** using only Python 3 (standard library `int`/`Fraction`, no third-party packages) and Lean `4.34.1` (core `Init` only, no external library downloads):

```bash
# 1. Single-command quickstart (< 20 s): SHA-256 checks on flagship + fast exact verifiers
python -I -B -u verify_quickstart.py

# 2. Flagship PFR(Z) & Convex Geometry Lean 4.34.1 build + index check (14 modules, 1,014 theorems, Init-only)
python -I -B 00-pfr-integers-and-discrete-convex-geometry/lean4/verify_lean4.py

# 3. Core atomic Lean 4.34.1 libraries (6 packages, 406/406 axiom-free theorems, ~14 s)
python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only

# 4. Full cryptographic integrity & Bitcoin OpenTimestamps check
sha256sum -c SHA256SUMS.txt
(cd 01-monographs && sha256sum -c MONOGRAPHS_SHA256SUMS.txt)
ots verify OPENTIMESTAMPS/SHA256SUMS.txt.ots
```

---

## Flagship Suite (`00-pfr-integers-and-discrete-convex-geometry/`, `16` PDFs, `456 pp.`)

**Reading Guide:** [`00-pfr-integers-and-discrete-convex-geometry/README.md`](00-pfr-integers-and-discrete-convex-geometry/README.md) · **Reproducibility Manifest:** [`REPRODUCIBILITY.md`](00-pfr-integers-and-discrete-convex-geometry/REPRODUCIBILITY.md) · **Complete Monograph (`91 pp.`):** [`00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf) · **Visual Storybook (*The Cost of Entropy*):** [`Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) (`101 pp.`, `33` miniatures, `46` diagrams) · **Technical Survey:** [`Guide_Field_Guide_Price_of_Discretization_2026.pdf`](00-pfr-integers-and-discrete-convex-geometry/Guide_Field_Guide_Price_of_Discretization_2026.pdf) (`47 pp.`, `11` diagrams) · **Structural Atlas:** [`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`](00-pfr-integers-and-discrete-convex-geometry/TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md) (`40` classified families) · **Lean 4:** `14` modules + index (`666` live-compiled + `348` static-audited theorems, `0` `Classical.choice`/`sorryAx`) · **Verifiers:** `15/15` exact Python scripts

For fast reading, the results of the complete unified monograph and its `v5.0.0` extensions are available side by side inside [`00-pfr-integers-and-discrete-convex-geometry/`](00-pfr-integers-and-discrete-convex-geometry/) as **thirteen self-contained single-problem papers (`4–27 pp.` each)**:

- **Paper 1 ([`17 pp.`](00-pfr-integers-and-discrete-convex-geometry/01_Linear_Dimension_PFR_Integers_2026.pdf)) — Linear-Dimension $`\mathrm{PFR}(\mathbb{Z})`$ (Theorem A):** Improves ambient dimension in Raghavan's quasipolynomial $`\mathrm{PFR}(\mathbb{Z})`$ theorem (Thm 1.4) from $`O(\log K\log\log K)`$ to linear $`d_{\mathbb{Z}} \le 2000k = O(\log(3K))`$, covering $`A`$ by $`2^{O(k\log(2k))}`$ translates of a proper centered convex progression of size $`2^{O(k\log(2k))}\lvert A \rvert`$.
- **Paper 2 ([`17 pp.`](00-pfr-integers-and-discrete-convex-geometry/02_Fourier_Free_Lattice_Embeddings_2026.pdf)) — Fourier-Free Linear-Rank Lattice Embeddings (Theorem B):** Constructs a universal Freiman $`O(k^2)`$ lattice embedding of rank $`d' < 1050k`$ without Fourier analysis or Bohr sets, covers bounded-quotient-diameter and dense-subset cases, and proves $`2^{\Omega(r\log r)}`$ convex-hull lower bounds.
- **Paper 3 ([`14 pp.`](00-pfr-integers-and-discrete-convex-geometry/03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf)) & Paper 7 ([`11 pp.`](00-pfr-integers-and-discrete-convex-geometry/07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf)) — Discrete Convex Geometry over $`\mathbb{Z}^r`$ (Theorem C(i)–(ii)):** Sharp $`(2m-1)^r`$ lattice dilation, sharp $`3^{-(r-1)}`$ failure of discrete slice log-concavity, rational Padé tilts and thin-polytope obstructions, sharp $`\mathbb{E}[x^4] \le 6\sigma^4+\sigma^2`$, $`64^r \lvert S \rvert`$ recursive coordinate decomposition, and unconditional $`(72r^2)^r`$ covariance-ellipsoid bounds for arbitrary 0-symmetric convex bodies.
- **Paper 4 ([`17 pp.`](00-pfr-integers-and-discrete-convex-geometry/04_Reverse_Minkowski_Barnes_Wall_2026.pdf)) & Paper 5 ([`13 pp.`](00-pfr-integers-and-discrete-convex-geometry/05_Sublattice_Recovery_From_Differences_2026.pdf)) — Reverse Minkowski & Barnes–Wall (Theorem C(iii)–(iv), D(i)):** Reverse Minkowski bounds without Gaussian theta functions ($`256^r(\prod k_m!) D_{\mathrm{covol}}^2`$ and $`(35 B_\sharp)^r D_{\mathrm{covol}}`$), Barnes–Wall subsets equidistributed modulo 2 forcing $`K^{\Omega(\log\log K)}`$ overhead on every ambient 0-symmetric convex cover (vs. exact 1 in $`\mathrm{BW}_m`$), and sublattice recovery from differences up to $`\mathrm{BW}_{32}`$ under 75% deletion.
- **Paper 6 ([`16 pp.`](00-pfr-integers-and-discrete-convex-geometry/06_Rational_Multiplicative_Entropy_2026.pdf)) & Paper 8 ([`14 pp.`](00-pfr-integers-and-discrete-convex-geometry/08_WrapFree_Compression_L2p_Bounds_2026.pdf)) — Rational Entropy & Non-Entropic $`L^{2p}`$ Bounds:** Logarithm-free multiplicative entropy $`\Psi_N = N^N/\prod c_x^{c_x}`$ with exact $`x \mapsto 2x`$ excess over $`\mathbb{Z}`$, plus wrap-free power-of-2 compression ($`Q=2^q`$) and $`\Omega(h^2 k^2)`$ template lower bounds for $`L^{2p}`$ methods.
- **Paper 9 ([`20 pp.`](00-pfr-integers-and-discrete-convex-geometry/09_Polynomial_Freiman2_Lifts_Mod2_Rank_and_Properization_2026.pdf)) & Paper 10 ([`25 pp.`](00-pfr-integers-and-discrete-convex-geometry/10_Pontryagin_Voronoi_Lifting_Cluster_Rectification_and_Basis_Free_HN_2026.pdf)) — Polynomial Freiman-2 Lifts, Properization, Basis-Free HN & Cluster Rectification:** Full $`K^{O(1)}`$ Fourier-free universal Freiman-2 lift ($`r_A < 10.794k`$), $`10^r`$ / $`(14^r, 35^r)`$ prime-avoidance properization, basis-free Harder–Narasimhan reduction, universal $`\mathrm{LDL}^\top`$ & separation-free $`4^{-d}`$ cluster rectification (Part I, exact $`(\mathbb{Z}, \mathbb{Q})`$), plus Pontryagin–Voronoi lifting, exact four-case carry-coupled Cantor Freiman-2 rank classification, and heuristic multi-crystal case studies (Part II, continuous model).
- **Paper 11 ([`27 pp.`](00-pfr-integers-and-discrete-convex-geometry/11_Spectral_F2_Laplacian_L4_Doubling_and_Matrix_Fisher_2026.pdf)) — Spectral Freiman-2 Laplacian & $`L^4`$ Doubling:** Energy-weighted Freiman-2 Laplacian $`\mathcal{L}_{\mathrm{F2}}^{\mathrm{norm}}`$ with dimension-free cube gap $`> 8/3`$ (and exact unweighted 1D spectrum $`\frac{6n(n+1)}{2n^2+1} > 3`$), approx-to-exact rounding, shifted-autocorrelation collapse, dual Rényi-2 log-convexity, fixed-lattice covariance-determinant budget & Markov Toeplitz Cholesky bounds (Part I, exact $`(\mathbb{Z}, \mathbb{Q})`$), plus $`O(k)`$ Shannon doubling of $`\mu_A^{(4)}`$ and matrix-Fisher scale-fluctuation bounds (Part II, continuous model).
- **Paper 12 ([`22 pp.`](00-pfr-integers-and-discrete-convex-geometry/12_Strong_PFR_Integers_Approximate_Freiman2_Homomorphisms_2026.pdf)) — Spectral Unfolding, Four Lift Obstructions & Sharp $`\frac{8}{3}`$ Horizon:** Self-contained spectral unfolding reduction, four-stage refutation of parity-lift and pointwise-retention criteria ($`W_{5,M}`$, mod-$`p`$/CRT $`W_{R,M}`$/$`W_{\mathcal{P},R,M}`$, Freiman-2-rigid $`W_{s,R}`$, and pole-carry $`W_{s,R}^{(A_1/A_3)}`$ for $`\theta > \frac{1}{4}`$); unconditional post-porosity linear-rank slicing ($`r^* \le 56.381k + 67`$ via Schoen; $`169.143k + 191`$ via Tao–Vu), exact operator tightening $`0 \preceq A \preceq I - R \preceq I`$, Move-I conductance $`\ge \frac{1}{5}`$ / $`|W-W| \le n\exp(O(k\log 2k))`$, Freiman rank $`O((\log K)^{2\log_6 3})`$ & ternary-cube instability at $`r = 7`$, universal Bohr $`\frac{3}{2}`$ / variance-weighted $`\frac{9}{7}`$ lifts, external stable-lattice polynomial closure for wide box sections ($`s_i \ge k^c`$), and **sharp $`\frac{8}{3}`$ Hypothesis $`(\mathrm{G})`$** as the surviving Strong $`\mathrm{PFR}(\mathbb{Z})`$ open frontier.
- **Paper 13 ([`4 pp.`](00-pfr-integers-and-discrete-convex-geometry/13_Log_Concave_Scale_Fluctuation_Prekopa_Bochner_2026.pdf)) — Log-Concave Universal Constant-$`2`$ Scale-Fluctuation Bound:** Standalone proof of $`\mathcal{V}_{\mathrm{fluct}}^{(t)}(Y) \le 2\, D_{\mathrm{dbl}}(Y)`$ for every non-degenerate $`r`$-dimensional log-concave distribution via Prékopa's theorem and the Bochner identity, without KLS or Poincaré constants.

---

## Selected Main Results Across All 89 Documents

| Area | Headline Result | Paper / Volume | Verification |
| :--- | :--- | :--- | :--- |
| **PFR($`\mathbb{Z}`$) & Discrete Convex Geometry** | **Unconditional** exact $`(\mathbb{Z},\mathbb{Q})`$ quasipolynomial $`\mathrm{PFR}(\mathbb{Z})`$ at **linear dimension** $`d_{\mathbb{Z}} \le 2000k`$, Fourier-free Freiman $`O(k^2)`$ & polynomial Freiman-2 lifts ($`r_A < 10.794k`$), $`(14^r, 35^r)`$ properization, Reverse Minkowski without theta functions, Barnes–Wall ambient barrier, four-stage parity/pointwise-lift obstructions, post-porosity linear-rank slicing ($`r^* \le 56.381k+67`$), Move-I conductance/rank/Bohr-lift theorems, wide-section polynomial closure ($`s_i \ge k^c`$), standalone log-concave $`C=2`$ bound, and reduction of Strong $`\mathrm{PFR}(\mathbb{Z})`$ to sharp $`\frac{8}{3}`$ Hypothesis $`(\mathrm{G})`$. | [`Complete Monograph`](00-pfr-integers-and-discrete-convex-geometry/00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf) (`91 pp.`) + [13 Papers](00-pfr-integers-and-discrete-convex-geometry/) | `14` Lean 4 modules + index (`666` live + `348` static) + `15` Python verifiers |
| **Coding Theory & Gowers Norms** | Complete codeword classification and exact weight enumerator of all $`q`$-ary Grassmann codes $`C(d,n;q)`$ ($`q \ge 3`$) across all symplectic Pfaffian levels below $`w_{\mathrm{sum}}(q) = 1 + q^{-2} + q^{-3} - q^{-5}`$, the sharp $`q=2`$ binary spectrum on $`[0, 357/256]`$, and uniqueness of $`p=2`$ for classical-cubic quartic $`U^4`$ correlation barriers via $`\mathbb{Z}[\zeta_9]`$. | [`Grassmann Codes`](08-additive-combinatorics-and-coding-papers/Grassmann_Codes_Weight_Spectrum_2026.pdf) (`26 pp.`) + [`Quartic U^4`](08-additive-combinatorics-and-coding-papers/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf) (`14 pp.`) | `4` Lean 4 modules (`60` thms) in `07-` |
| **Additive Combinatorics (PFR Barriers)** | Exact $`\mathbb{F}_2`$-linear $`\overline{\Gamma^*}`$ lower barrier $`L^* = \frac{7{,}368{,}615{,}726{,}427}{1{,}696{,}302{,}145{,}520} \approx 4.3439 > \frac{79}{20}`$ for four-input depth-1 Marton–PFR linear programs via the $`K_4`$ edge-star ray: no homogeneous linear information inequality of any finite arity (including Zhang–Yeung, DFZ, and Matúš families) can lower the unified optimum below $`L^*`$. | [`F_2-Linear PFR Barriers`](08-additive-combinatorics-and-coding-papers/F2_Linear_Information_Barriers_Marton_PFR_2026.pdf) (`24 pp.`) | Exact primal–dual rational proof + Lean 4 cores |
| **Non-Abelian Entropic PFR** | Universal finite-index subgroup transfer without normality or solvability (yielding class-independent $`O(\ell(m))`$ PFR on wreath products $`(\mathbb{Z}/p\mathbb{Z}) \wr (\mathbb{Z}/p\mathbb{Z})`$ of class $`p`$), universal small-doubling stability ($`\sigma(X) \le 2^{-11} \implies d_G(X,U_H) \le 2\sigma(X)`$) in every finite group, sharp $`C=1`$ modular-lattice invariance, and $`C_{\mathrm{tel}} \in [5/2, 5]`$. | [`Non-Abelian Entropic PFR`](08-additive-combinatorics-and-coding-papers/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf) (`25 pp.`) | Lean 4 modules in `07-` |
| **Entropy, Non-Shannon & $`\mathbb{Z}^d`$ PFR** | Constructive real-facet non-polyhedrality of $`\overline{\Gamma}_4^*`$; minimiser-free Marton covering bounds $`2K^{8.528}`$ (4-copy) and $`2K^{8.3029}`$ (5-copy), refuting $`4-\sqrt{15}`$ as the 4-copy ceiling; logarithmic torsion lower bounds $`\mathrm{C}_{\mathrm{ent}}(\mathbb{F}_p^n) > \frac{1}{2}\log_2 p - 0.172`$ & $`\mathrm{C}_{\mathrm{ent}}(G) > \frac{1}{2}\log_2 m - 0.2702`$ ($`m \ge 5`$); linear PFR in finite 2-groups with $`\lvert \Phi(G) \rvert \le 2`$; and polynomial convex covering across 10 classes in $`\mathbb{Z}^d`$. | [`Complete Monograph`](05-choice-free-entropy-and-pfr/00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf) (`46 pp.`) + [5 Papers](05-choice-free-entropy-and-pfr/) (`20–23 pp.`) | `1,169` Lean 4 thms + `14/14` Python certifiers |
| **Optimization, Coding & HDX** | Negative answer to the second question of Bandeira's Open Problem 10.3 ($`\Omega(\sqrt{L}/\ln L)`$ pure-noise SDP gap); exact Berg–Nikolaev closure $`\gamma_{\mathrm{BN}}(X_{5,7}) = 281/56`$; negative coarse Ricci curvature on the discrete Heisenberg group ($`\le -93/4096`$); universal $`3/2`$ Hypermetric–SDP Grothendieck barrier and $`\mathrm{SoS}_4`$ incomparability; `[[288,12,18]]` bivariate-bicycle qLDPC distance; Duursma's RH for all 65 Type III ($`n \le 452`$, all $`n`$ cutoff) and 476 Type II ($`g \le 1309`$) extremal self-dual codes. | [`Expanders & Metric`](01-monographs/Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf) (`96 pp.`), [`Grothendieck & Coding`](01-monographs/Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf) (`63 pp.`) + [17 Papers](01-monographs/standalone-papers/README.md) | Lean 4 packages in `04-` & `07-` |
| **Combinatorics, Geometry & Knots** | Exact asymptotic Lubell constant $`\ell(D_5) = 13/4`$, Chain-Reversal flag bounds for $`D_6, D_{11}, D_{12}, D_{14}`$, Frankl union-closed ceiling $`\hat{c} > 0.382885`$; 12 of 15 open codegree Turán entries in Balogh–Clemen–Lidický Table 1 strictly improved; universal Sidorenko reflection-cut barriers (`RC = 0`); $`E_8`$/Leech $`\Lambda_{24}`$ modular positivity (`82/82 []`) and 24-cell refutation; integral $`E_6(\mathbb{Z})/E_7(\mathbb{Z})`$ and two-sided Brittenham–Hermiller unknotting non-additivity. | [`Hypergraphs`](01-monographs/Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf), [`Posets`](01-monographs/Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf), [`Discrete Geometry`](01-monographs/Exact_Algebraic_Discrete_Geometry_2026.pdf), [`Algebras & Knots`](01-monographs/Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf) + [17 Papers](01-monographs/standalone-papers/README.md) | Lean 4 packages in `04-` & `07-` |
| **Quantum Many-Body, Chemistry & Gauge Spectra** | 3D transverse-field Ising critical window $`h_c^{\mathrm{3D}} \in [5.0208, 5.4180]`$ on $`C_{33}`$ ($`2^{33}`$ states, conditional on named DLS/GKS bridges), Simon–Lieb upper bounds (`C_33 <= 5.4260 / 5.4180`), and GKS-free commutator-shifted lower bound $`h_c^{\mathrm{3D}} \ge 5.00`$; exact two-sided `v2RDM` molecular bounds (exposing a $`4.2 \times 10^{-8}\,\mathrm{Ha}`$ double-precision SDP bound inversion on square $`\mathrm{H}_4`$); 2D/3D Hubbard Mott brackets, kagome/pyrochlore spin bounds; 0+1D $`SU(2)/SU(3)`$ Yang–Mills matrix-model mass gaps; 1D/2D/3D exact conformal bootstrap; and eight additional certified physics benchmarks. | [`06-`](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf) (`20 pp.`), [`6 Physics Monographs`](01-monographs/README.md) + [10 Physics Papers](01-monographs/standalone-papers/README.md) | `10/10` + `8/8` exact Python certifiers + Lean 4 cores |

---

## Standalone Research Papers & Finitary Entropy Suite (`05-`, `06-`, `08-`)

1. **Finitary Entropic Additive Combinatorics & PFR Suite (`6` PDFs, `152 pp.`):** [`05-choice-free-entropy-and-pfr/README.md`](05-choice-free-entropy-and-pfr/README.md) — [`Complete Monograph`](05-choice-free-entropy-and-pfr/00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf) (`46 pp.`) plus 5 disjoint single-problem papers: [`Gamma_4^* Non-Polyhedrality`](05-choice-free-entropy-and-pfr/01_Finitary_Shannon_Calculus_and_Nonpolyhedrality_of_Gamma4_2026.pdf) (`22 pp.`), [`Minimizer-Free Marton over F_2^n`](05-choice-free-entropy-and-pfr/02_Minimizer_Free_Marton_Conjecture_Over_F2_2026.pdf) (`20 pp.`), [`Torsion Barriers & Fiber Negativity`](05-choice-free-entropy-and-pfr/03_Torsion_Barriers_and_Fiber_Negativity_in_Entropic_PFR_2026.pdf) (`20 pp.`), [`Quotient Contraction & 2-Groups PFR`](05-choice-free-entropy-and-pfr/04_Entropic_Quotient_Contraction_and_Linear_PFR_in_Finite_2_Groups_2026.pdf) (`21 pp.`), and [`Max-Convolution & Z^d Convex Covering`](05-choice-free-entropy-and-pfr/05_Max_Convolution_and_Polynomial_Convex_Covering_in_Zd_2026.pdf) (`23 pp.`).
2. **Grassmann Codes Weight Spectrum (`26 pp.`):** [`Grassmann_Codes_Weight_Spectrum_2026.pdf`](08-additive-combinatorics-and-coding-papers/Grassmann_Codes_Weight_Spectrum_2026.pdf) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Grassmann_Codes_Weight_Spectrum_2026.tex))
3. **Quartic $`U^4`$ Uniformity Barriers in Characteristic Two (`14 pp.`):** [`Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf`](08-additive-combinatorics-and-coding-papers/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.pdf) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Quartic_U4_Uniformity_Barriers_Characteristic_Two_2026.tex))
4. **Exact $`\mathbb{F}_2`$-Linear $`\Gamma^*`$ Barriers for Depth-1 Marton–PFR (`24 pp.`):** [`F2_Linear_Information_Barriers_Marton_PFR_2026.pdf`](08-additive-combinatorics-and-coding-papers/F2_Linear_Information_Barriers_Marton_PFR_2026.pdf) ([TeX](08-additive-combinatorics-and-coding-papers/tex/F2_Linear_Information_Barriers_Marton_PFR_2026.tex))
5. **Non-Abelian Entropic PFR Subgroup Transfer (`25 pp.`):** [`Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf`](08-additive-combinatorics-and-coding-papers/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.pdf) ([TeX](08-additive-combinatorics-and-coding-papers/tex/Non_Abelian_Entropic_PFR_Subgroup_Transfer_2026.tex))
6. **Exact Rational Certification Across Eight Problems in Physics & Physical Chemistry (`20 pp.`):** [`06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf`](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.pdf) ([TeX](06-eight-domain-exact-physics-certifiers/paper/Exact_Rational_Certification_Eight_Physics_Benchmarks_2026.tex))

---

## Independent Verification (Full Offline Suites)

All verification scripts and Lean 4 proofs run offline using only Lean `4.34.1` (core `Init`, no `Classical.choice` or `sorry`) and Python 3 (standard library `int`/`Fraction`), accompanied by negative unit tests verifying that perturbed certificates fail cleanly:

```bash
# 0. Quickstart (< 20 s): flagship SHA-256 + flagship exact verifiers + 8-domain physics (8/8)
python -I -B -u verify_quickstart.py

# 1. Flagship PFR(Z) & Discrete Convex Geometry full Python suite (15/15 scripts) & Lean 4 index (1,014 theorems)
python -I -B 00-pfr-integers-and-discrete-convex-geometry/lean4/verify_lean4.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/sec04_universal_lift_hull_walls_verify.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/sec08_blind_plateau_hnf_coset_verify.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/sec08_adversarial_tie_deg2hop_audit.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_09_polynomial_freiman2_lifts.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_10_pontryagin_lifting_and_rectification.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_11_spectral_f2_and_l4_doubling.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_approximate_freiman2_homomorphisms.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_strong_pfr_interleaved_lyapunov.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_halfspace_w_le_1_and_noncomm.py
python -I -B -u 00-pfr-integers-and-discrete-convex-geometry/verifiers/verify_12_holonomy_and_odd_srank.py

# 2. Core atomic Lean 4 libraries (6 packages, 406/406 axiom-free theorems, ~14 s)
python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only

# 3. Quantum many-body, 2-RDM chemistry, Hubbard & Yang–Mills certifiers (10/10 PASS)
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/verify_all_physics.py

# 4. Eight-domain exact physics certifiers (8/8 PASS, < 3 s)
python -I -X utf8 -B 06-eight-domain-exact-physics-certifiers/verifiers/verify_all_eight_physics.py

# 5. Entropic additive combinatorics & PFR suites (14/14 Python certifiers + 1,169 Lean 4 theorems)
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
├── 00-pfr-integers-and-discrete-convex-geometry/  Flagship PFR(Z) & Discrete Convex Geometry suite (16 PDFs / 456 pp., TAXONOMY, REPRODUCIBILITY, tex/, 14 .lean + index / 666 live + 348 static thms, 15 .py)
├── 01-monographs/                             18 research monographs (1,078 pp.) + 44 disjoint standalone papers (954 pp., standalone-papers/) + service index
├── 02-atomic-lean4/                           6 standalone Lean 4.34.1 libraries (406/406 axiom-free theorems)
├── 03-quantum-physics-certifiers/             10 exact-rational physics & chemistry certifiers (verify_all_physics.py)
├── 04-discrete-math-lean4/                    61 standalone Lean 4.34.1 packages (445 files)
│   ├── choice-free-foundations/               49 packages (45 discrete-math pillars + 4 discrete-physics bundles)
│   ├── extremal-combinatorics/                7 packages (Fano, hypercubes, diamond/D5/D6, kissing 8/24, pretzel)
│   ├── discrete-geometry-and-sdp/             3 packages (Energy LP, Unified Kissing, exact rational MRA SDP)
│   └── topology-pqc-and-qldpc/                2 packages (Integral E6/E7 over Z, two-sided unknotting)
├── 05-choice-free-entropy-and-pfr/            Finitary entropy, Matúš/DFZ & PFR suite (6 PDFs / 152 pp., tex/, 1,169 Lean 4 thms, 14/14 verifiers)
├── 06-eight-domain-exact-physics-certifiers/  8 exact-rational physics certifiers (20 pp. PDF, 8/8 PASS)
├── 07-additional-lean4-modules/               20 standalone Init-only Lean 4.34.1 modules (588 verified theorems; MANIFEST.md)
│   ├── additive-entropy-and-grassmann/        11 modules (235 thms: Grassmann Pfaffian/U^4, non-abelian PFR, graph AM-GM, thermo)
│   └── physics-and-monographs/                9 modules (353 thms: Vol I, M1b/M2/M3, M7b, M8/M10a, M12–M15, Paper 06)
├── 08-additive-combinatorics-and-coding-papers/ 4 standalone manuscripts (89 pp.): Grassmann codes, U^4 barriers, Γ* PFR barriers, non-abelian PFR
├── OPENTIMESTAMPS/                            OpenTimestamps (.ots) cryptographic timestamp proofs for SHA256SUMS.txt
├── .github/workflows/verify.yml               Automated CI: checksums, quickstart, atomic Lean 4 audit, 10/10 physics suite
├── verify_quickstart.py                       Single-command (< 20 s) offline quickstart verifier (stdlib Python 3, zero floats)
├── CITATION.cff                               Machine-readable citation metadata (v5.0.0)
├── .zenodo.json                               Zenodo archive metadata (v5.0.0)
├── LICENSE                                    Apache-2.0
├── extended-certificates-archive-v1.1.2.zip.sha256     SHA-256 sidecar for GitHub Release archive asset
├── extended-certificates-supplement-v1.1.2.zip.sha256  SHA-256 sidecar for GitHub Release supplement asset
└── SHA256SUMS.txt                             SHA-256 manifest of all tracked repository files
```

The 61 standalone packages in [`04-discrete-math-lean4/`](04-discrete-math-lean4/README.md) cover $`E_8`$/Leech $`\Lambda_{24}`$ modular-forms positivity (`82/82` axiom-free), high-dimensional expanders (`72/72`), Hoffman–Delsarte bounds (`45/45`), discrete variational/field-theory/thermodynamics theorems (`1,652` theorems), integral Freudenthal–Tits $`E_6/E_7`$ over $`\mathbb{Z}`$, and two-sided Brittenham–Hermiller unknotting verification. The root `SHA256SUMS.txt` covers every tracked file in the repository (sealed under `OPENTIMESTAMPS/`), while `01-monographs/MONOGRAPHS_SHA256SUMS.txt` provides an independent manifest for the monograph library.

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
