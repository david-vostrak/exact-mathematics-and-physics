<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Linear-Dimension Freiman–Ruzsa Structure over the Integers and Discrete Convex Geometry

**Author:** David Vostřák · **Release:** `v5.0.0` · **Zenodo Preprint (v2):** [`10.5281/zenodo.25204723`](https://doi.org/10.5281/zenodo.25204723) *(v1: [`10.5281/zenodo.25159588`](https://doi.org/10.5281/zenodo.25159588))* · **License:** [Apache-2.0](../LICENSE)

This directory contains the complete unified monograph (`101 pp.`), **twelve self-contained single-problem papers (`11–32 pp.` each)**, **two visual and expository guides** (*The Cost of Entropy*, `100 pp.` illustrated booklet across Acts I–V with `33` miniatures & `46` TikZ diagrams + `46 pp.` technical survey with Parts I–III & `11` TikZ diagrams), the companion structural reference [**`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`**](TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md) (organizing all `40` structural classes and the surviving Strong $`\mathrm{PFR}(\mathbb{Z})`$ open frontier), all LaTeX sources (`tex/`), **`14` standalone `Init`-only Lean `4.34.1` proof modules** (`1,014` public theorems total: `10` live-compiled modules + reading-order index covering `666` public theorems with `0` `Classical.choice`/`sorryAx`, alongside `4` companion `Init`-only modules `Mod2RankAndProperization.lean` (`2,150` lines, `90` public theorems), `ClusterRectificationAndMatrixFisher.lean` (`1,620` lines, `89` public theorems), `SpectralF2LaplacianAndL4Doubling.lean` (`1,808` lines, `92` public theorems), and `StrongPFRInterleavedLyapunov.lean` (`1,316` lines, `77` public theorems, `34` `#print axioms` declarations), all four static pre-flight audited awaiting a live Lean `4.34.1` compiler pass), and **`15` exact integer/rational Python verification scripts** (`0` floats; including `verify_12_strong_pfr_interleaved_lyapunov.py` `8/8` suites, `verify_12_halfspace_w_le_1_and_noncomm.py` `6/6` suites, and `verify_12_holonomy_and_odd_srank.py` `6/6` suites).

---

## Where to Start (All 15 PDFs Side by Side — `467 pp.` Total)

### 1. Visual & Expository Guides (Best Entry Points)

| Document | Pages | Size | Style & Audience |
| :--- | :---: | :---: | :--- |
| [**`Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf`**](Guide_The_Cost_of_Entropy_Visual_Booklet_2026.pdf) | **100 pp.** | 941 KB | **Visual storybook** (*The Cost of Entropy*: `33` illustrated miniatures across Acts I–V including Act V Miniatures 23–33 ending with *Four Lift Obstructions, Three Grid Curiosities, and the Sharp 8/3 Horizon*, `46` TikZ diagrams, dedicated to Jiří Matoušek) — hand-counted grid examples, blind alleys, and multi-scale unfolding |
| [**`Guide_Field_Guide_Price_of_Discretization_2026.pdf`**](Guide_Field_Guide_Price_of_Discretization_2026.pdf) | **46 pp.** | 541 KB | **Technical survey** (Parts I–III, `11` TikZ diagrams) — concise overview of obstructions, non-convex covariance collapse, soft-Bohr geometry, $`q`$-th-root descent, covering-radius Reverse Minkowski, four-stage parity/pointwise-lift obstructions, post-porosity linear-rank slicing, unconditional Move-I and spectral bounds, sharp $`\frac{8}{3}`$ Hypothesis $`(\mathrm{G})`$, and repair costs over $`\mathbb{Z}^r`$ |
| [**`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`**](TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md) | Markdown | Reference | **Structural family tree & diagnostic atlas** — `40` classified families of small-doubling sets over $`\mathbb{Z}`$ (each with explicit examples and resolving mechanisms), `15`-case diagnostic map of standard detection obstructions, and the two-branch Strong $`\mathrm{PFR}(\mathbb{Z})`$ open frontier |

### 2. Twelve Self-Contained Single-Problem Papers (`11–32 pp.` Each)

| # | Standalone Paper PDF | Pages | Size | Single Core Result |
| :---: | :--- | :---: | :---: | :--- |
| **1** | [**`01_Linear_Dimension_PFR_Integers_2026.pdf`**](01_Linear_Dimension_PFR_Integers_2026.pdf) | **16 pp.** | 266 KB | Improves ambient dimension in Raghavan's quasipolynomial $`\mathrm{PFR}(\mathbb{Z})`$ from $`O(\log K\log\log K)`$ to linear $`d_{\mathbb{Z}} \le 2000k = O(\log(3K))`$, with sharpened linear dyadic-shell horizon $`\ell = 1536k - 1`$ ($`N_{\max} = 2^{97} k^6 b_k`$) |
| **2** | [**`02_Fourier_Free_Lattice_Embeddings_2026.pdf`**](02_Fourier_Free_Lattice_Embeddings_2026.pdf) | 17 pp. | 291 KB | Fourier-free linear-rank universal Freiman $`O(k^2)`$ lattice embeddings ($`d' < 1050k`$), bounded-diameter covers, and sharp $`2^{\Omega(r\log r)}`$ hull barriers |
| **3** | [**`03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf`**](03_Discrete_Convex_Geometry_Lattice_Bounds_2026.pdf) | 14 pp. | 285 KB | Sharp $`(2m-1)^r`$ lattice dilation, $`3^{-(r-1)}`$ slice log-concavity failure, $`64^r`$ recursive coordinate decomposition, and general $`(72r^2)^r`$ ellipsoid bounds |
| **4** | [**`04_Reverse_Minkowski_Barnes_Wall_2026.pdf`**](04_Reverse_Minkowski_Barnes_Wall_2026.pdf) | 17 pp. | 272 KB | Reverse Minkowski bounds without Gaussian theta functions ($`256^r(\prod k_m!)D_{\mathrm{covol}}^2`$, $`(35B_\sharp)^r D_{\mathrm{covol}}`$) and Barnes–Wall $`K^{\Omega(\log\log K)}`$ ambient cover barrier |
| **5** | [**`05_Sublattice_Recovery_From_Differences_2026.pdf`**](05_Sublattice_Recovery_From_Differences_2026.pdf) | 13 pp. | 257 KB | Sublattice recovery from difference multiplicities and additive neighborhoods up to $`\mathrm{BW}_{32}`$ under 75% random deletion |
| **6** | [**`06_Rational_Multiplicative_Entropy_2026.pdf`**](06_Rational_Multiplicative_Entropy_2026.pdf) | 16 pp. | 256 KB | Additive-combinatorial information theory without logarithms ($`\Psi_N = N^N/\prod c_x^{c_x}`$), algebraic Pinsker/Fannes, and the strict $`x \mapsto 2x`$ excess over $`\mathbb{Z}`$ |
| **7** | [**`07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf`**](07_Pade_Tilts_Fourth_Moment_Discrete_Slicing_2026.pdf) | 11 pp. | 226 KB | Rational Padé tilts, sharp discrete fourth-moment bound $`\mathbb{E}[x^4] \le 6\sigma^4+\sigma^2`$, and thin-polytope obstructions to discrete slicing |
| **8** | [**`08_WrapFree_Compression_L2p_Bounds_2026.pdf`**](08_WrapFree_Compression_L2p_Bounds_2026.pdf) | 14 pp. | 264 KB | Wrap-free power-of-2 compression ($`Q=2^q`$), centered modular reduction, and lower bounds for non-entropic $`L^{2p}`$ methods over $`\mathbb{Z}`$ |
| **9** | [**`09_Polynomial_Freiman2_Lifts_Mod2_Rank_and_Properization_2026.pdf`**](09_Polynomial_Freiman2_Lifts_Mod2_Rank_and_Properization_2026.pdf) | **20 pp.** | 356 KB | Full $`K^{O(1)}`$ Fourier-free universal Freiman-$`2`$ lift ($`\lvert A^* \rvert \ge 2^{-130k-1}\lvert A \rvert`$, linear rank $`r_A < 10.572k`$) & $`10^r`$ prime-avoidance properization, covering-radius Reverse Minkowski ($`r=181, 759`$), multi-scale unfolding, and basis-free ellipsoidal-rank reduction of full PFR($`\mathbb{Z}`$) |
| **10** | [**`10_Pontryagin_Voronoi_Lifting_Cluster_Rectification_and_Basis_Free_HN_2026.pdf`**](10_Pontryagin_Voronoi_Lifting_Cluster_Rectification_and_Basis_Free_HN_2026.pdf) | **26 pp.** | 431 KB | Basis-free Harder–Narasimhan reduction, sharpened $`(14^r, 35^r)`$ properization, $`q(x) < r + 4`$ support containment & $`\frac{3125}{4096}`$ monotonicity, universal $`\mathrm{LDL}^\top`$ & separation-free $`4^{-d}`$ cluster rectification (Part I, exact $`(\mathbb{Z}, \mathbb{Q})`$), plus quantitative Pontryagin–Voronoi lifting, universal ellipsoidal covering, Depth-$`1`$ Voronoi unfolding of crystal trees ($`2\sqrt{\pi m}`$, ambient-$`Q`$ Schur), and anisotropy-free Matrix-Fisher identities (Part II, continuous Gaussian-smoothing model) |
| **11** | [**`11_Spectral_F2_Laplacian_L4_Doubling_and_Matrix_Fisher_2026.pdf`**](11_Spectral_F2_Laplacian_L4_Doubling_and_Matrix_Fisher_2026.pdf) | **24 pp.** | 386 KB | Energy-weighted Freiman-$`2`$ Laplacian $`\mathcal{L}_{\mathrm{F2}}^{\mathrm{norm}}`$ with exact one-dimensional spectrum $`\frac{6n(n+1)}{2n^2+1} > 3`$ & dimension-free cube gap $`> 8/3`$ for all $`N, d \ge 1`$, approx-to-exact rounding, shifted-autocorrelation collapse, dual Rényi-$`2`$ log-convexity, fixed-lattice conservation & Markov Toeplitz Cholesky bounds (Part I, exact $`(\mathbb{Z}, \mathbb{Q})`$), plus unconditional $`O(k)`$ Shannon doubling of $`\mu_A^{(4)}`$, Bézout-dispersed dual flatness obstruction, anisotropic Gaussian $`C=1`$, global log-concave, arbitrary-dependent binary base-$`b \ge 3`$ ($`C=2`$), and full-carry base-$`2`$ Markov closures (Part II, continuous Gaussian-smoothing model) |
| **12** | [**`12_Strong_PFR_Integers_Approximate_Freiman2_Homomorphisms_2026.pdf`**](12_Strong_PFR_Integers_Approximate_Freiman2_Homomorphisms_2026.pdf) | **32 pp.** | 511 KB | Spectral unfolding sufficiency, exact converse necessity, and $`|W| \le 2^{O(k\log k)}`$ window via the energy-weighted Freiman-$`2`$ Laplacian $`\mathcal{L}_{\mathrm{F2}}^{\mathrm{norm}}`$ (universal box gap $`> 8/3`$, exact operator tightening $`0 \preceq A = \frac{1}{4}\mathcal{L}_{\mathrm{F2}}^{\mathrm{norm}} \preceq I - R \preceq I`$ with $`\kappa = \frac{3}{2}`$, one-pass simultaneous $`t`$-vector rounding); complete **four-stage refutation of parity-lift and pointwise-retention criteria** ($`W_{5,M}`$, residue-tensor $`W_{R,M}`$/$`W_{\mathcal{P},R,M}`$ with $`\frac{50}{279} < \frac{5}{17}`$, Freiman-$`2`$-rigid $`W_{s,R}`$ with ball boundary degree $`\frac{3}{4} > \frac{2}{3}`$ and margins $`\frac{545}{4743}`$/$`\frac{137}{4743}`$, and pole-carry $`W_{s,R}^{(A_1/A_3)}`$ with $`50\%/25\%`$ pole veto for all $`\theta > \frac{1}{4}`$, explicitly marked as external Euclidean ball-limit barriers where ball limits enter) plus four-part Lyapunov impossibility, coordinate cross $`W_{r,2r}`$ ($`\varepsilon \le \frac{16}{15}`$), rank-$`1`$ $`W_d(R)`$, prime-cyclic linear-test countermodel ($`P = 2^{31} - 1`$, $`49{,}780`$ pts), and $`T_8/T_{10}/W_j`$ descent barriers; **unconditional post-porosity linear-rank slicing** ($`r^* \le 56.381k + 67`$, $`C_{\mathrm{size}}(20) \le 285`$, $`C_{\mathrm{cov}}(20) \le 3{,}505`$ via Schoen; $`169.143k + 191`$, $`784`$, $`10{,}138`$ via set-version BSG of Tao–Vu, independently of terminal rank $`r_T`$) and intrinsic $`2\Lambda_W`$ parity descent ($`\gamma_0 \in (1, 2)`$, $`M_2^{\mathrm{par}} \le 2`$); unconditional pure-$`(\mathbb{Z}, \mathbb{Q})`$ Move-I conductance $`\ge \frac{1}{5}`$ / Cheeger $`\ge \frac{1}{50}`$ / $`\frac{1}{2}`$-hypercontractivity giving $`|W - W| \le n\exp(O(k\log 2k))`$ ($`\alpha_c = 2`$) + Edge-Ratio Lemma, Freiman rank $`\le 1{,}252{,}161(\lceil\log_2 8K\rceil)^{2\log_6 3}`$ & $`\dim(V_{<8/3}) \le O(k^{2\log_2 3})`$ + ternary-cube instability at $`r = 7`$ ($`U_6`$ vs. $`\{-1,0,1\}^7`$), width $`\ge 2`$ + $`c_0 = \frac{9261}{134261} > \frac{1}{15}`$ + slice gain $`> 1 + \frac{1}{40500}`$, odd-harmonic integral lattice count $`2(\frac{27}{4})^d`$ + multi-slot Rankin–Welch $`\lambda_1 \ge \frac{8}{5}\sqrt{d}`$, $`1`$D finiteness $`\exp(\exp(O(k)))`$ + rational rounding inverse ($`e \le 2^{-60}`$) + $`r = 1`$ hyperplane mass $`> 0.836`$ + universal Bohr ($`\frac{3}{2}`$, variance-weighted $`\frac{9}{7}`$) and simultaneous-mask ($`\frac{9}{7}`$) lifts; hollow-shell $`(3/5)^r`$ decay, four-channel $`\mu_E`$-collapse ($`\delta_0 = \Omega(1/K^3)`$), and prime holonomy; external stable-lattice polynomial wide-section closure ($`\min s_i \ge k^c`$) and all-sides $`V_\varepsilon`$/$`v_i`$ criteria; and **sharp $`\frac{8}{3}`$ Hypothesis $`(\mathrm{G})`$ / $`(\mathrm{G}_\varepsilon\text{-MoveI})`$** as the sole undefeated Strong $`\mathrm{PFR}(\mathbb{Z})`$ frontier (Part I, exact $`(\mathbb{Z}, \mathbb{Q})`$ core), plus independent continuous-analytic closures in Part II (Prékopa–Bochner $`C = 2`$ log-concave, half-space $`w \le 1`$, centered $`m \ge 3`$ cubic Bregman, $`m = 2`$ punctured-ball gluing through $`r \le 10^{20}`$, and $`1`$D–$`10`$D / $`\mathrm{BW}_2 \dots \mathrm{BW}_{1024}`$ lattice moduli) |

### 3. Complete Unified Monograph (`101 pp.`)

- [**`00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf`**](00_Complete_Monograph_PFR_Integers_and_Discrete_Convex_Geometry_2026.pdf) (`101 pp.`, `1,082 KB`, `v5.0.0` — the complete unified monograph assembling Sections 1–9 and Appendices A–B with full proofs of Theorems A–D, dependency diagram, Section 1 & Section 9 synthesis of Papers 9–12 covering polynomial Freiman-2 lifting, $`10^r`$ / $`(14^r, 35^r)`$ properization, basis-free Harder–Narasimhan reduction, universal & separation-free $`4^{-d}`$ cluster rectification, Pontryagin–Voronoi lifting, single-step Depth-1 Voronoi unfolding, energy-weighted spectral Freiman-2 Laplacians, the four-stage parity/pointwise-lift obstructions, unconditional post-porosity linear-rank slicing, unconditional Move-I/spectral/lattice/$`1`$D theorems, wide-section polynomial closure, and sharp $`\frac{8}{3}`$ Hypothesis $`(\mathrm{G})`$ as the sole surviving Strong $`\mathrm{PFR}(\mathbb{Z})`$ frontier, plus updated Appendix A `14`-module Lean 4 & `15`-script Python verification tables).

---

## Directory Layout

- `00_Complete_Monograph_...pdf`, `01_...pdf` through `12_...pdf`, `Guide_*.pdf` — All **`15` compiled PDFs (`467 pp.` total, `6.22 MiB` / `6.52 MB`)** side by side.
- [`TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md`](TAXONOMY_OF_SMALL_DOUBLING_SETS_Z.md) — Complete structural taxonomy of `40` small-doubling families over $`\mathbb{Z}`$, `15`-row diagnostic obstruction map, and two-branch Strong $`\mathrm{PFR}(\mathbb{Z})`$ open frontier.
- `tex/` — Complete LaTeX sources: the `14`-file unified monograph (`tex/*.tex`), all `12` standalone papers (`tex/papers/`), and both expanded guides (`tex/guides/field-guide/`, `tex/guides/shapes-on-a-grid/`).
- `lean4/` — **`14` standalone `Init`-only Lean `4.34.1` proof modules** (`1,014` public theorems total): `10` live-compiled modules (`666` public theorems: `54` strictly axiom-free, `612` using at most `propext` and `Quot.sound`), the reading-order entrypoint `MonographReadingOrderIndex.lean` (`119` re-exports), and `4` companion `Init`-only modules — `Mod2RankAndProperization.lean` (`2,150` lines, `90` public theorems), `ClusterRectificationAndMatrixFisher.lean` (`1,620` lines, `89` public theorems, `54` `#print axioms` declarations), `SpectralF2LaplacianAndL4Doubling.lean` (`1,808` lines, `92` public theorems, `80` `#print axioms` declarations), and `StrongPFRInterleavedLyapunov.lean` (`1,316` lines, `77` public theorems, `34` `#print axioms` declarations) — all four static pre-flight audited with `0` Mathlib imports, `0` `Classical.choice`/`sorry`/`native_decide`/`Float`, awaiting a live Lean `4.34.1` compiler pass; plus `verify_lean4.py` and `lean-toolchain` (`leanprover/lean4:v4.34.1`). *(Scope: the Lean modules machine-check core algebraic inequalities, discrete kernels, rational DFT/Bohr bounds, modulo-2 rank induction, prime-avoidance properization, finite-index monotonicity, separation-free rounding, `SL_2(Z)` shear invariance, discrete Matrix-Fisher identities, energy-weighted Freiman-2 Laplacian bounds, dual Rényi-2 log-convexity, fixed-lattice conservation, Markov Toeplitz Cholesky identities, fiber doubling, block Schur determinants, intrinsic `2 Lambda_W` parity Lyapunov descent (`gamma_0 in (1, 2)`), post-porosity linear-rank slicing inequalities, cubic AM–GM sum-of-squares parity bounds, coordinate-cross spectral floors, boundary-shell `(3/5)^r` decay, half-space `w <= 1` rational gates, and explicit witness theorems; end-to-end existential combinatorics and asymptotic steps are proved in the prose manuscripts and detailed in Appendix A.)*
- `verifiers/` — **`15` exact integer/rational Python 3 verification scripts** covering Sections 4–9 and Papers 9–12 (`0` floats, AST-audited; Paper 12 suites: `verify_12_approximate_freiman2_homomorphisms.py` `7/7`, `verify_12_strong_pfr_interleaved_lyapunov.py` `8/8`, `verify_12_halfspace_w_le_1_and_noncomm.py` `6/6`, `verify_12_holonomy_and_odd_srank.py` `6/6`; full SHA-256 digests and scope are recorded in Appendix A of the complete monograph).

---

## Offline Reproduction (Matches Appendix A)

On any offline workstation with Lean `4.34.1` and Python `3.10+` (standard library only, no third-party packages):

```bash
# 1. Build all 14 standalone Init-only Lean 4.34.1 modules (10 monograph-core modules +
#    4 companion Init-only modules) and check MonographReadingOrderIndex.lean (15 steps total):
python -I -B lean4/verify_lean4.py

# Optional single-module compilation of the 4 companion Init-only modules:
lean lean4/Mod2RankAndProperization.lean
lean lean4/ClusterRectificationAndMatrixFisher.lean
lean lean4/SpectralF2LaplacianAndL4Doubling.lean
lean lean4/StrongPFRInterleavedLyapunov.lean

# 2. Run all 15 exact-arithmetic verification scripts (isolated mode, no bytecode):
python -I -B -u verifiers/sec04_mary_universal_lift_klogk_verify.py
python -I -B -u verifiers/sec04_universal_lift_hull_walls_verify.py
python -I -B -u verifiers/sec05_rational_dft_bohr_closure_verify.py
python -I -B -u verifiers/sec06_general_symmetric_covlll_verify.py
python -I -B -u verifiers/sec07_zero_c2_reverse_minkowski_verify.py
python -I -B -u verifiers/sec08_bw_ambient_barrier_parity_verify.py
python -I -B -u verifiers/sec08_blind_plateau_hnf_coset_verify.py
python -I -B -u verifiers/sec08_adversarial_tie_deg2hop_audit.py
python -I -B -u verifiers/verify_09_polynomial_freiman2_lifts.py
python -I -B -u verifiers/verify_10_pontryagin_lifting_and_rectification.py
python -I -B -u verifiers/verify_11_spectral_f2_and_l4_doubling.py
python -I -B -u verifiers/verify_12_approximate_freiman2_homomorphisms.py
python -I -B -u verifiers/verify_12_strong_pfr_interleaved_lyapunov.py
python -I -B -u verifiers/verify_12_halfspace_w_le_1_and_noncomm.py
python -I -B -u verifiers/verify_12_holonomy_and_odd_srank.py
```

### Lean 4.34.1 Module Inventory (Appendix A, Table 13)

| # | Module (`lean4/`) | Scope | Theorems | Axiom-Free | `sorry`/`choice` | Status |
|---:|---|---|---:|---:|---:|---|
| 1 | `FinitaryPrimitives.lean` | List Cauchy–Schwarz & discrete tent kernels (§2) | 34 | 3 | 0 | Live-compiled |
| 2 | `SymmetryCenterZeroWrap.lean` | Centered quarter-interval rounding & wrap-free lift (§2) | 19 | 2 | 0 | Live-compiled |
| 3 | `FreimanQuotientLift.lean` | Freiman $`k`$ quotient preservation & rigidity (§2) | 24 | 0 | 0 | Live-compiled |
| 4 | `ZeroWrapAndReductionCore.lean` | Wrap-free cut witnesses, Ruzsa kernels & reductions (§2) | 211 | 22 | 0 | Live-compiled |
| 5 | `TypeLikelihoodAndLift.lean` | Kelley–Meka all $`m`$, $`\Phi_N/\Psi_N`$, $`x \mapsto 2x`$ excess, $`L(n)`$, Fannes, Pinsker, $`M`$-ary lift (§2–§4) | 70 | 3 | 0 | Live-compiled |
| 6 | `RationalDFTBohrPFRZ.lean` | Polynomial DFT, Bohr sets, rank-jump witnesses, $`d_{\mathbb{Z}} \le 2000k`$ (§5) | 59 | 1 | 0 | Live-compiled |
| 7 | `StepConcavePeelVolume.lean` | Discretely log-concave variance & $`64^r`$ recursive cover (§6) | 34 | 5 | 0 | Live-compiled |
| 8 | `DiscreteConvexRigidity.lean` | Hölder, Stirling, Faulhaber 1–4, Brunn–Minkowski, $`\mathbb{E}[x^4]`$, $`36^{2r}`$ $`\mathrm{LDL}^\top`$, Reverse Minkowski, cosets (§2, §6–§8) | 94 | 4 | 0 | Live-compiled |
| 9 | `BarnesWallMinimalNorm.lean` | $`\mathrm{BW}_{16}`$ minimal norm 8 & discrete Rogers–Shephard shells (§8) | 62 | 10 | 0 | Live-compiled |
| 10 | `SublatticePeeling.lean` | Sublattice coset counts, $`D_{\mathrm{covol}}`$, & parity-mesh cancellation (§8) | 59 | 4 | 0 | Live-compiled |
| — | **Total (10 live-compiled modules)** | **Sections 1–8** | **666** | **54** | **0** | **Live-compiled** |
| Index | `MonographReadingOrderIndex.lean` | Reading-order re-export & live `#print axioms` check of 119 results | 119 | 4 | 0 | Live-compiled |
| 11 | `Mod2RankAndProperization.lean` | Paper 9 & §9.1: $`\mathbb{F}_2^m`$ rank induction ($`r_A < 10.572k`$), $`10^r`$ prime-avoidance properization, Bernoulli soft-Bohr, regularized packing (`2,150` lines) | 90 | — | 0 | Static pre-flight audited (awaiting live compiler pass) |
| 12 | `ClusterRectificationAndMatrixFisher.lean` | Paper 10 & §9.1: finite-index $`\frac{3125}{4096}`$ monotonicity & $`q(x) < r + 4`$, $`(14^r, 35^r)`$ packing, $`4^{-d}`$ separation-free rounding, $`\mathrm{SL}_2(\mathbb{Z})`$ shear, discrete Matrix-Fisher, fiber doubling, block Schur determinants, CRT (`1,620` lines) | 89 | — | 0 | Static pre-flight audited (awaiting live compiler pass) |
| 13 | `SpectralF2LaplacianAndL4Doubling.lean` | Paper 11: energy-weighted Freiman-$`2`$ Laplacian ($`> 3`$, $`> 8/3`$), corner collapse, $`4`$-bucket/bounded/periodic rounding, dual Rényi-$`2`$ log-convexity, fixed-lattice conservation, binary collision-entropy SOS, Markov Toeplitz Cholesky, anisotropic Hermite modes, $`\Delta_s`$ identity (`1,808` lines) | 92 | — | 0 | Static pre-flight audited (awaiting live compiler pass) |
| 14 | `StrongPFRInterleavedLyapunov.lean` | Paper 12 & §9.2: intrinsic $`2\Lambda_W`$ exponent-$`12`$ Rényi-$`2`$ parity Lyapunov ($`\gamma_0 \in (1, 2)`$), post-porosity linear-rank slicing bounds, cubic AM–GM sum-of-squares parity bound, automatic $`\gamma(W_T) < 2`$, coordinate-cross spectral floor $`\frac{16}{15}`$, $`4^r`$ $`2`$-dilation bound, boundary-shell $`(3/5)^r`$ decay, half-space $`w \le 1`$ rational gates, even-sublattice saturation refutation (`1,316` lines) | 77 | — | 0 | Static pre-flight audited (awaiting live compiler pass) |
| — | **Total (all 14 `Init`-only modules)** | **Sections 1–9 & Papers 9–12** | **1,014** | **54+** | **0** | **666 live-compiled + 348 static pre-flight audited** |
