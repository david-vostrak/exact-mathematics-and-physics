# Atomic Choice-Free Lean 4 Seed Suite

**Self-contained Lean 4.34.1 micro-libraries (`Init`-only, 406/406 axiom-free theorems with `#print axioms = []`) backing the `9 + 9` Rosetta Stone of Volume I (*Do Physical Laws Require Real or Complex Number Types?*).**

---

## Executive Summary

| Metric | Verified Result |
| :--- | :--- |
| **Toolchain** | Lean `4.34.1` (`x86_64-w64-windows-gnu`, `Release`) / Lake `5.0.0` |
| **External Dependencies** | **None** — Pure Lean 4 `Init` only (zero Mathlib) |
| **Standalone Packages** | **6** (`atomic-rat`, `atomic-matrix`, `atomic-poly`, `atomic-transcendental`, `atomic-dynamics`, `atomic-discrete`) |
| **Lean Source Files** | **23** files, **5,965 LOC** |
| **Public Theorems** | **406 / 406** (`100%`) verified with **literal empty axiom set `[]`** |
| **Public Definitions & Types** | **166** (zero cross-package duplicates) |
| **Forbidden Axioms / Tactics** | `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `native_decide` |
| **Clean Build Time per Package** | **1.13 s – 2.68 s** (`< 3 s` each) |

Every single public theorem across all six packages compiles to a proof term for which Lean 4's kernel reports:

```text
'<TheoremName>' does not depend on any axioms
```

Not even propositional extensionality (`propext`) or quotient soundness (`Quot.sound`) is used anywhere in the suite.

---

## Topological Dependency DAG

Users can depend on any single package or small subset (1, 2, or 3 micro-libraries) without pulling in a monolithic dependency tree:

```text
                       +--------------------+
                       |     atomic-rat     |
                       | (0 dependencies)   |
                       | 256 theorems, 2.68s|
                       +---------+----------+
                                 |
          +----------------------+----------------------+
          |                      |                      |
          v                      v                      v
+-------------------+  +-------------------+  +-----------------------+
|   atomic-matrix   |  |    atomic-poly    |  | atomic-transcendental |
|  (dep: rat)       |  |    (dep: rat)     |  |      (dep: rat)       |
| 50 thms, 1.77s    |  |  27 thms, 1.75s   |  |    39 thms, 2.09s     |
+---------+---------+  +-------------------+  +-----------------------+
          |
     +----+----+
     |         |
     v         v
+-----------------+  +-----------------+
| atomic-dynamics |  | atomic-discrete |
| (rat, matrix)   |  | (rat, matrix)   |
| 12 thms, 1.13s  |  | 22 thms, 1.35s  |
+-----------------+  +-----------------+
```

---

## Package Overview & Mapping to Volume I's `9 + 9` Rosetta Stone

| Package | Dependencies | Clean Build | Public Theorems (`#print axioms = []`) | Rosetta Stone Pillars Covered | Key Certified Results |
| :--- | :--- | ---: | ---: | :--- | :--- |
| **`atomic-rat`** | *None* | `2.68 s` | **256 / 256** | **Pillar 3** (`√` without reals), universal exact arithmetic foundation | Literal-`[]` `Nat`/`Int` kernel (`IntCore`), constructive exact rationals `Q` without `Quotient`, finite sums `sumRange` with Fubini exchange & telescoping, sound `QInterval` arithmetic, exact `isqrt_sq_le` / `lt_succ_isqrt_sq`, arbitrary-precision rational square-root enclosure `qsqrtInterval_sound`, directed rounding `roundDown_le` / `le_roundUp` / `round_width` |
| **`atomic-matrix`** | `atomic-rat` | `1.77 s` | **50 / 50** | **Pillars 3, 11, 13** (PD / Gershgorin / Rump congruence / Perron–Frobenius) | Finite rational linear algebra & congruence, master Gershgorin margin `quadForm_ge_sdd_margin`, `dd_quadForm_nonneg`, `sdd_quadForm_pos`, constructive forward substitution `matVec_fwdSolve`, `rump_congruence_lowerTri_pd`, `rump_congruence_rightInv_pd`, Collatz–Wielandt Rayleigh/iterate/spectral lower bounds (`collatz_wielandt_rayleigh_lb`, `collatz_wielandt_iter_lb`, `collatz_wielandt_spectral_lb`) |
| **`atomic-poly`** | `atomic-rat` | `1.75 s` | **27 / 27** | **Pillars 5, 10** (Compactness without Heine–Borel / Tychonoff; SOS positivity) | Exact univariate polynomials & Horner homomorphisms, `bernstein_partition_of_unity`, `bernstein_positivity_cert`, `bernstein_lower_bound_cert`, `bernstein_upper_bound_cert`, `poly_bernstein_positivity_cert`, `bernstein_interval_lower_bound`, global `sos_positivity_cert`, `sos_lower_bound_cert`, univariate Putinar interval certificate `sos_putinar_interval_cert` |
| **`atomic-transcendental`** | `atomic-rat` | `2.09 s` | **39 / 39** | **Pillars 1, 2, 4, 9** (`ln`, `sin`/`cos`, integrals, complex analysis without `ℂ`) | Zero-log envelope `1 - 1/x ≤ 2(x-1)/(x+1) ≤ x - 1` (`logLower_le_padeLog`, `padeLog_le_logUpper`, `logEnvelope_ordered`, `padeLog_antisymm`), alternating Mercator rational brackets (`mercator_even_monotone`, `mercator_odd_antitone`, `mercator_bracket_ordered`), Cayley `O(2, ℚ)` & `SO(3, ℚ)` + general 3D Householder `O(3, ℚ)` (`cayley_pythagorean`, `cayleyO2_orthogonal_left`, `cayleyO2_preserves_normSq`, `cayleySO3_z_axis_orthogonal`, `householderO3_orthogonal`), Gaussian integers `ℤ[i]` as `2×2` blocks (`J2_sq_eq_neg_I2`, `toBlock_mul`, `det_toBlock_eq_normSq`, `normSq_mul`), monotone Riemann sum enclosures (`riemann_inc_sandwich`, `riemann_dec_sandwich`, `riemann_endpoint_gap`) |
| **`atomic-dynamics`** | `atomic-rat`, `atomic-matrix` | `1.13 s` | **12 / 12** | **Pillars 5, 6, 7, 18** (ODEs/flows, limits, phase transitions, `M`-matrix decay) | Static algebraic Lyapunov sublevel invariance (`lyapunov_invariant_sublevel`, `lyapunov_quadratic_sdd_invariant`, `lyapunov_geometric_decay`), Anderson finite-cluster superadditivity (`anderson_quadForm_decomp`, `anderson_ground_energy_lb`, `anderson_dd_cluster_lb`), Simon–Lieb `M`-matrix contraction & finite Neumann partial-sum bounds (`geomSeries_le_inv`, `simon_lieb_iter_decay`, `simon_lieb_neumann_bound`, `simon_lieb_source_bound`) |
| **`atomic-discrete`** | `atomic-rat`, `atomic-matrix` | `1.35 s` | **22 / 22** | **Pillars 8, 11, 14, 15, 16** (Fourier, Farkas/LP duality, `CAT(0)`, Schatten traces) | Rational Farkas weak duality, constructive infeasibility refutation, & LP strong duality (`farkas_weak_duality`, `farkas_infeasibility_cert`, `lp_strong_duality_cert`), exact integer Fast Walsh–Hadamard Transform (`HFunc.wht_involution`, `HFunc.wht_plancherel`, `HFunc.wht_parseval`), 4-point `CAT(0)` Reshetnyak & Bruhat–Tits `CN` midpoint uniqueness (`cat0_midpoint_unique`, `euclidean_cat0_reshetnyak`), arbitrary even Schatten trace positivity (`schatten2_trace_nonneg`, `schatten4_trace_nonneg`, `schatten_even_trace_nonneg`) |

---

## Quick Verification

To clean-build all 6 packages in topological order, run `#print axioms` on 100% of public theorems, check for duplicate declarations and forbidden constructs, and regenerate `AXIOM_AUDIT_LOG.txt` and `audit_summary.json`:

```bash
python audit_all_atomic_packages.py --check-only   # read-only; omit the flag to regenerate the log
```

Or build any single standalone package directly:

```bash
cd atomic-rat && lake build
cd ../atomic-poly && lake build
```

See [`DAG_MANIFEST.md`](DAG_MANIFEST.md) for the complete file inventory, SHA-256 digests, and detailed Rosetta Stone theorem index, and [`AXIOM_AUDIT_LOG.txt`](AXIOM_AUDIT_LOG.txt) for the verbatim compiler output of `#print axioms` across all 406 public theorems.
