# Atomic Choice-Free Lean 4 Seed — DAG Manifest & Cryptographic Inventory

- **Toolchain:** `Lean (version 4.34.1, x86_64-w64-windows-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` | `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`
- **Audit Driver:** [`audit_all_atomic_packages.py`](audit_all_atomic_packages.py)
- **Full Compiler Axiom Log:** [`AXIOM_AUDIT_LOG.txt`](AXIOM_AUDIT_LOG.txt)
- **Machine-Readable Audit Summary:** [`audit_summary.json`](audit_summary.json)

---

## 1. Dependency DAG Specification (Strict Acyclic Zero-Duplication Topology)

| Topological Layer | Package | Library Module | Direct Lake Dependencies | Clean Build Time | Audit Time | Public Theorems | Literal-`[]` Theorems | Public Defs / Types |
| :---: | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **Layer 0 (Root)** | `atomic-rat` | `AtomicRat` | *(none)* | `2.679 s` | `0.535 s` | 256 | **256 / 256** | 44 |
| **Layer 1** | `atomic-matrix` | `AtomicMatrix` | `atomic-rat` | `1.774 s` | `0.545 s` | 50 | **50 / 50** | 32 |
| **Layer 1** | `atomic-poly` | `AtomicPoly` | `atomic-rat` | `1.754 s` | `0.544 s` | 27 | **27 / 27** | 22 |
| **Layer 1** | `atomic-transcendental` | `AtomicTranscendental` | `atomic-rat` | `2.087 s` | `0.554 s` | 39 | **39 / 39** | 52 |
| **Layer 2** | `atomic-dynamics` | `AtomicDynamics` | `atomic-rat`, `atomic-matrix` | `1.128 s` | `0.561 s` | 12 | **12 / 12** | 3 |
| **Layer 2** | `atomic-discrete` | `AtomicDiscrete` | `atomic-rat`, `atomic-matrix` | `1.349 s` | `0.597 s` | 22 | **22 / 22** | 13 |
| **Total** | **6 packages** | **6 libraries** | **0 cycles, 0 duplicates** | **10.771 s** | **3.336 s** | **406** | **406 / 406** | **166** |

### Verified Invariants (`audit_all_atomic_packages.py`)
- `source_violations = 0` (`0` `import Mathlib`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`)
- `duplicate_declarations = 0` (no public definition or theorem name appears in more than one package)
- `axiom_violations = 0` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `propext`, `0` `Quot.sound`)

---

## 2. Rosetta Stone (`9 + 9` Pillars of Volume I) Cross-Reference

| Volume I Pillar | Classical Transcendental / Choice-Dependent Tool Replaced | Choice-Free Atomic Package & Module | Certified Flagship Theorems (`#print axioms = []`) |
| :--- | :--- | :--- | :--- |
| **Pillar 1** | Logarithm `ln(x)` over `ℝ` | `atomic-transcendental` (`LogEnvelope.lean`) | `logLower_le_padeLog`, `padeLog_le_logUpper`, `logEnvelope_ordered`, `padeLog_antisymm`, `mercator_even_monotone`, `mercator_odd_antitone`, `mercator_bracket_ordered` |
| **Pillar 2** | Trigonometric rotations `sin`/`cos`, `SO(2, ℝ)`, `O(3, ℝ)` | `atomic-transcendental` (`CayleyOrtho.lean`) | `cayley_pythagorean`, `cayleyO2_orthogonal_left`, `cayleyO2_orthogonal_right`, `cayleyO2_det_one`, `cayleyO2_preserves_normSq`, `cayleySO3_z_axis_orthogonal`, `householderO3_orthogonal` |
| **Pillar 3** | Square roots `√x`, spectral eigenvalues, Cholesky/Perron–Frobenius | `atomic-rat` (`Interval.lean`) + `atomic-matrix` (`Certificates.lean`) | `isqrt_sq_le`, `lt_succ_isqrt_sq`, `qsqrtInterval_sound`, `sdd_quadForm_pos`, `rump_congruence_lowerTri_pd`, `rump_congruence_rightInv_pd`, `collatz_wielandt_rayleigh_lb`, `collatz_wielandt_spectral_lb` |
| **Pillar 4** | Lebesgue / Riemann integrals over `ℝ` | `atomic-transcendental` (`RiemannSum.lean`) | `riemann_inc_sandwich`, `riemann_dec_sandwich`, `riemann_telescoping_gap`, `riemann_endpoint_gap` |
| **Pillar 5** | Infimum attainment / infinite thermodynamic limits | `atomic-poly` (`Certificates.lean`) + `atomic-dynamics` (`AndersonCluster.lean`) | `sos_positivity_cert`, `sos_lower_bound_cert`, `anderson_quadForm_decomp`, `anderson_ground_energy_lb`, `anderson_dd_cluster_lb` |
| **Pillar 6** | Continuous ODEs & Picard–Lindelöf flows | `atomic-dynamics` (`Lyapunov.lean`) | `lyapunov_invariant_sublevel`, `quadLyapunov_drift_nonpos`, `lyapunov_quadratic_sdd_invariant`, `lyapunov_geometric_decay` |
| **Pillar 7** | Infinite operator resolvents / Neumann series | `atomic-dynamics` (`SimonLieb.lean`) | `geomSeries_mul_one_sub`, `geomSeries_le_inv`, `simon_lieb_iter_decay`, `simon_lieb_neumann_bound`, `simon_lieb_source_bound` |
| **Pillar 8** | Continuous `L²(ℝ^d)` Fourier / Plancherel theory | `atomic-discrete` (`WalshHadamard.lean`) | `HFunc.wht_involution`, `HFunc.wht_plancherel`, `HFunc.wht_parseval`, `HFunc.energy_nonneg` |
| **Pillar 9** | Complex numbers `ℂ` & holomorphic norm structure | `atomic-transcendental` (`GaussianInt.lean`) | `Block2Z.J2_sq_eq_neg_I2`, `toBlock_add`, `toBlock_mul`, `toBlock_injective`, `det_toBlock_eq_normSq`, `GaussInt.normSq_mul`, `toBlockQ_mul` |
| **Pillar 10** | Heine–Borel / Tychonoff compactness | `atomic-poly` (`Certificates.lean`) | `bernstein_partition_of_unity`, `bernstein_positivity_cert`, `bernstein_lower_bound_cert`, `bernstein_upper_bound_cert`, `poly_bernstein_positivity_cert`, `bernstein_interval_lower_bound`, `sos_putinar_interval_cert` |
| **Pillar 11** | Hahn–Banach separation & spectral positivity | `atomic-matrix` (`Certificates.lean`) + `atomic-discrete` (`Farkas.lean`) | `rump_congruence_lowerTri_pd`, `rump_congruence_rightInv_pd`, `farkas_weak_duality`, `farkas_infeasibility_cert`, `lp_strong_duality_cert` |
| **Pillar 13** | Perron–Frobenius spectral radius via Brouwer / compactness | `atomic-matrix` (`Certificates.lean`) | `collatz_wielandt_weighted_lb`, `collatz_wielandt_rayleigh_lb`, `collatz_wielandt_iter_lb`, `collatz_wielandt_spectral_lb` |
| **Pillar 14** | Measure-theoretic / Hahn–Banach convex duality | `atomic-discrete` (`Farkas.lean`) | `farkas_duality_eq`, `farkas_weak_duality`, `farkas_infeasibility_cert`, `lp_strong_duality_cert` |
| **Pillar 15** | Geodesic `CAT(0)` spaces & Alexandrov curvature | `atomic-discrete` (`CurvatureSchatten.lean`) | `cat0_midpoint_unique`, `euclidean_cat0_reshetnyak` |
| **Pillar 16** | Schatten `p`-norm / singular-value trace inequalities | `atomic-discrete` (`CurvatureSchatten.lean`) | `schatten2_trace_nonneg`, `schatten2_symm_trace_nonneg`, `schatten2_pos_of_nonzero`, `schatten4_trace_nonneg`, `schatten_even_trace_nonneg` |
| **Pillar 18** | Phase transitions & thermodynamic-limit stability | `atomic-dynamics` (`AndersonCluster.lean`, `SimonLieb.lean`) | `anderson_ground_energy_lb`, `anderson_dd_cluster_lb`, `simon_lieb_neumann_bound`, `simon_lieb_source_bound` |

---

## 3. Complete `.lean` File Inventory & SHA-256 Digests

| Package | File Path | LOC | Public Theorems | Public Defs | SHA-256 Digest |
| :--- | :--- | ---: | ---: | ---: | :--- |
| `atomic-rat` | `atomic-rat/AtomicRat.lean` | 3 | 0 | 0 | `9ed772e096f98278f5165b5a168111f3a93d3179ed449c4b1facdb9aa1180d99` |
| `atomic-rat` | `atomic-rat/AtomicRat/IntCore.lean` | 1069 | 128 | 7 | `d9ebc9f1d775ac2b34b6dd9f0a7569224a5fc3c2b4bf14a7be09996c25bcaf03` |
| `atomic-rat` | `atomic-rat/AtomicRat/Basic.lean` | 883 | 112 | 24 | `30aa83a2b10ec72e93d673a77ec8fa31e3c93c328dfd60fe40c945ac6b00916d` |
| `atomic-rat` | `atomic-rat/AtomicRat/Interval.lean` | 220 | 16 | 13 | `95af5e23948c64ef3fa847efe681c2ccd164af92b47605d23abf0c32dcc25d9f` |
| `atomic-matrix` | `atomic-matrix/AtomicMatrix.lean` | 2 | 0 | 0 | `457c668ff7e223dc88e28b8d6eb6b83ade629d90e228b7049b348bb2913cef0a` |
| `atomic-matrix` | `atomic-matrix/AtomicMatrix/Basic.lean` | 411 | 38 | 26 | `ad988c6b24582f6d94af60b228645a35ebc9f2969fd5508c86ca1e157d713694` |
| `atomic-matrix` | `atomic-matrix/AtomicMatrix/Certificates.lean` | 522 | 12 | 6 | `e8d300d0acc00ee307eabd3e1d07a8f4793129bc3149e7c7339110e525f7c9f8` |
| `atomic-poly` | `atomic-poly/AtomicPoly.lean` | 2 | 0 | 0 | `259a4b27b46f5447e355ce76a56c2635cf8d6569ccab9834377f7541c7f6daf1` |
| `atomic-poly` | `atomic-poly/AtomicPoly/Basic.lean` | 138 | 11 | 13 | `330ca2c7efd6a99d1f7728be609b7ede147018b0b479b1f3b12356b6c4189222` |
| `atomic-poly` | `atomic-poly/AtomicPoly/Certificates.lean` | 397 | 16 | 9 | `fa01c1c42605a230760d4ea956900eb35d4ae91c02a37e6e2da20da7924479af` |
| `atomic-transcendental` | `atomic-transcendental/AtomicTranscendental.lean` | 4 | 0 | 0 | `a0673e851073239d33451d8f576f6d7fb2924cc0e89f6e0ecdbba8e3aaff349e` |
| `atomic-transcendental` | `atomic-transcendental/AtomicTranscendental/LogEnvelope.lean` | 304 | 11 | 6 | `7a571b08506f7461fa265a1ee7b4e9d1fd7e7fb5ce9a682346de892b138fb068` |
| `atomic-transcendental` | `atomic-transcendental/AtomicTranscendental/CayleyOrtho.lean` | 651 | 9 | 17 | `00ca4550e847cbe42cd67dbc3602db6ce4113f7d14d60f78d44c2e92c26fe64f` |
| `atomic-transcendental` | `atomic-transcendental/AtomicTranscendental/GaussianInt.lean` | 192 | 10 | 21 | `2f53ccd751570d282039ceb32f3d5d673f2c4f9683c12999ab58f9f259ea4477` |
| `atomic-transcendental` | `atomic-transcendental/AtomicTranscendental/RiemannSum.lean` | 150 | 9 | 8 | `8e57c1e9c94a2ffd18576cfe314b520b9f44af1477563afe779389404f6afa85` |
| `atomic-dynamics` | `atomic-dynamics/AtomicDynamics.lean` | 3 | 0 | 0 | `9dfe234893a6fe6ca3f226f9f4e743da32f444f10ad1a4e16a08d1c11b13bde3` |
| `atomic-dynamics` | `atomic-dynamics/AtomicDynamics/Lyapunov.lean` | 106 | 4 | 1 | `b2f9a9fc821829db8f2077d7b0530c99a80b508d03fbfbade35fe729f1990bfb` |
| `atomic-dynamics` | `atomic-dynamics/AtomicDynamics/AndersonCluster.lean` | 96 | 3 | 1 | `3ef4c1b9093262e8e174b6a9693078d719ee789113d51837f49058034249e453` |
| `atomic-dynamics` | `atomic-dynamics/AtomicDynamics/SimonLieb.lean` | 161 | 5 | 1 | `541570736e8e6e1d76408454ce167cc1cfef3a9c55f8fdbc92eedda07ef09320` |
| `atomic-discrete` | `atomic-discrete/AtomicDiscrete.lean` | 3 | 0 | 0 | `1661c406f7380ca0740dd55f1dd0cb6a5854987c4a2dcbeb409b21193c154dfc` |
| `atomic-discrete` | `atomic-discrete/AtomicDiscrete/Farkas.lean` | 79 | 4 | 0 | `c0c394cd0fbe37339b791f0d043b8e32f5205504410cd1bfa2383172de4236d7` |
| `atomic-discrete` | `atomic-discrete/AtomicDiscrete/WalshHadamard.lean` | 269 | 11 | 8 | `5c623304bb94cb0afe8f86e5b4640b79da54054faba15e1d3bf4d49092bed726` |
| `atomic-discrete` | `atomic-discrete/AtomicDiscrete/CurvatureSchatten.lean` | 300 | 7 | 5 | `d568ccde586d36439785ef9155184257bedbbdaf027da5f492d65fa6fc52efa1` |
| **Total** | **23 `.lean` files** | **5,965** | **406** | **166** | *All 406/406 verified `#print axioms = []`* |
