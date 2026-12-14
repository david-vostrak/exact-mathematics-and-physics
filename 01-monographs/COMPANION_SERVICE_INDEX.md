<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Companion Service Index — 2026 Monograph Series (18 volumes)

One card per volume. Each card lists the exact PDF and its SHA-256, every Python verifier and Lean 4 package in this repository that certifies the volume, with copy-paste commands run from the repository root, the main kernel-checked theorems with their recorded axiom status, and every artefact the volume cites that is **not** packaged in this repository.

**Integrity.** cd 01-monographs && sha256sum -c MONOGRAPHS_SHA256SUMS.txt checks the 18 PDFs, GOLD_18_VOLUMES_MANIFEST.json, and COMPANION_SERVICE_INDEX.md; sha256sum -c SHA256SUMS.txt at the root checks all tracked repository files.

**Whole-repository commands.**

```bash
python -I -X utf8 -B 02-atomic-lean4/audit_all_atomic_packages.py --check-only   # 6 packages, 406/406 theorems with axiom footprint []; writes nothing
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/verify_all_physics.py   # 10 zero-float certifiers
```

`--check-only` (alias `--no-write`) rebuilds all six packages, re-runs `#print axioms`, and fails unless the committed `02-atomic-lean4/AXIOM_AUDIT_LOG.txt` matches the fresh output (build timings and toolchain banner excluded); it modifies no file. Without the flag the script regenerates the log and `audit_summary.json`.

**Axiom-status legend.** `[]` means `#print axioms` output is stored in the repository and is empty. "Not recorded" means the package builds with Lean `v4.34.1` and ships its axiom-check script, but its output is not stored here; no claim is made beyond that. **Packaging legend for gaps:** *release asset* = inside `extended-certificates-archive-v1.1.2.zip` (GitHub Release v3.0.0, 806 files, 167,491,014 B, SHA-256 `cfd5ca223866ef1ff4440b43008920e61d69f7f9343fd11d701dddd51db037f5`); *supplement* = inside `extended-certificates-supplement-v1.1.2.zip` (GitHub Release v3.0.0, 486 files, 4,362,854 B, SHA-256 `0d922f68657dcbbaea234ca813369a15eb5686b60fc63b7bc4ef39d69f7e5cac`; every Lean package in it builds with Lean `v4.34.1` and its axiom-check script reports only `propext` and `Quot.sound` or no axioms); *not packaged* = cited by the volume but not distributed with this release. Verify a downloaded asset with `sha256sum -c <asset>.sha256`.

| Volume | Pages | Python verifiers | Lean packages | Cited artefacts outside the repository (release asset / supplement / not packaged) |
| :---: | ---: | ---: | ---: | :---: |
| [M0](#m0) | 42 | 10 | 6 | 4 / 4 / 0 |
| [Vol I](#vol1) | 52 | 10 | 10 | 9 / 1 / 0 |
| [M1a](#m1a) | 63 | 0 | 7 | 2 / 0 / 0 |
| [M1b](#m1b) | 43 | 0 | 3 | 1 / 0 / 0 |
| [M2](#m2) | 74 | 0 | 4 | 1 / 0 / 0 |
| [M3](#m3) | 61 | 0 | 9 | 1 / 0 / 0 |
| [M6a](#m6a) | 60 | 0 | 5 | 2 / 0 / 0 |
| [M6b](#m6b) | 65 | 0 | 5 | 0 / 1 / 0 |
| [M7a](#m7a) | 56 | 0 | 8 | 2 / 0 / 0 |
| [M7b](#m7b) | 63 | 0 | 7 | 0 / 2 / 0 |
| [M8](#m8) | 96 | 0 | 17 | 0 / 2 / 1 |
| [M10a](#m10a) | 57 | 0 | 3 | 15 / 4 / 3 |
| [M10b](#m10b) | 69 | 0 | 3 | 0 / 4 / 0 |
| [M12](#m12) | 67 | 4 | 3 | 1 / 0 / 0 |
| [M13a](#m13a) | 48 | 3 | 2 | 7 / 2 / 1 |
| [M13b](#m13b) | 65 | 2 | 7 | 7 / 5 / 0 |
| [M14](#m14) | 67 | 2 | 6 | 15 / 4 / 1 |
| [M15](#m15) | 30 | 0 | 3 | 12 / 0 / 0 |

<a id="m0"></a>
## M0 — Master Index, Architectural Overview, and Cross-Volume Reference Atlas

- **PDF:** [`00_Series_Index_and_Architectural_Guide_2026.pdf`](00_Series_Index_and_Architectural_Guide_2026.pdf) — 42 pp., 411,892 B
- **SHA-256:** `44e8115fb5c605ecbaf9226146ff7180918e5b87a5f3e56a29255555cbcc770c`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ising-5p0208-5p4180/verify_wallbreaker_r2_zero_float.py   # PASS 34.53 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-lambda-simon-lieb/verify_wallbreaker_r2_zero_float.py   # PASS 18.09 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ehrenfest-5plus/verify_tfim3d_5plus_zero_float.py   # PASS 8.71 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6_zero_float.py   # PASS 5.47 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6b_zero_float.py   # PASS 14.63 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6c_zero_float.py   # PASS 34.15 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/hubbard-2d-3d/verify_vt_phys1_hubbard.py   # PASS 10.26 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/reduced-support-energy-witness/verify_reduced_support_energy_witness.py   # PASS 3.36 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt5_zero_float.py   # PASS 5.56 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt_phys2_ym.py   # PASS 6.41 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 02-atomic-lean4/atomic-dynamics && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `isqrt_spec` | `02-atomic-lean4/atomic-rat/AtomicRat/Interval.lean:95` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `rump_congruence_lowerTri_pd` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:411` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `bernstein_positivity_cert` | `02-atomic-lean4/atomic-poly/AtomicPoly/Certificates.lean:245` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `det_toBlock_eq_normSq` | `02-atomic-lean4/atomic-transcendental/AtomicTranscendental/GaussianInt.lean:162` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `simon_lieb_neumann_bound` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/SimonLieb.lean:106` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `anderson_ground_energy_lb` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/AndersonCluster.lean:56` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `farkas_weak_duality` | `02-atomic-lean4/atomic-discrete/AtomicDiscrete/Farkas.lean:31` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `ConformalBootstrapZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/` |
| `Chem2RDM` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/` |
| `YangMillsAndChemZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/YangMillsAndChemZeroAxiom/` |
| `DoubleWellAndSimonZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/DoubleWellAndSimonZeroAxiom/` |
| `Hubbard2DZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/Hubbard2DZeroAxiom/` |
| `Hubbard3DCubicZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Hubbard3DCubicZeroAxiom/` |
| `Pyrochlore3DZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Pyrochlore3DZeroAxiom/` |
| `Kagome2DZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/Kagome2DZeroAxiom/` |

<a id="vol1"></a>
## Vol I — Do Physical Laws Require Real or Complex Number Types? Foundations Without Choice

- **PDF:** [`Choice_Free_Algebraic_Foundations_of_Mathematical_Physics_2026.pdf`](Choice_Free_Algebraic_Foundations_of_Mathematical_Physics_2026.pdf) — 52 pp., 517,839 B
- **SHA-256:** `a11fe170d1b796a043abcb6fa2280239499a838c564db82a5af9b0755e0da512`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ising-5p0208-5p4180/verify_wallbreaker_r2_zero_float.py   # PASS 34.53 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-lambda-simon-lieb/verify_wallbreaker_r2_zero_float.py   # PASS 18.09 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ehrenfest-5plus/verify_tfim3d_5plus_zero_float.py   # PASS 8.71 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6_zero_float.py   # PASS 5.47 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6b_zero_float.py   # PASS 14.63 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6c_zero_float.py   # PASS 34.15 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/hubbard-2d-3d/verify_vt_phys1_hubbard.py   # PASS 10.26 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/reduced-support-energy-witness/verify_reduced_support_energy_witness.py   # PASS 3.36 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt5_zero_float.py   # PASS 5.56 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt_phys2_ym.py   # PASS 6.41 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 02-atomic-lean4/atomic-dynamics && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
cd 04-discrete-math-lean4/choice-free-foundations/83_discrete_euler_lagrange_noether && lake build
cd 04-discrete-math-lean4/choice-free-foundations/82_discrete_algebraic_physics_cores && lake build
cd 04-discrete-math-lean4/choice-free-foundations/84_d4_triality_cartan_automorphisms && lake build
cd 04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `stationary_action_iff_discrete_euler_lagrange` | `04-discrete-math-lean4/choice-free-foundations/83_discrete_euler_lagrange_noether/DiscreteMath/VariationalEulerLagrangeNoetherCert.lean:93` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `discrete_noether_momentum_conservation` | `04-discrete-math-lean4/choice-free-foundations/83_discrete_euler_lagrange_noether/DiscreteMath/VariationalEulerLagrangeNoetherCert.lean:128` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `dirac_clifford_square_is_dalembertian_free_field_majorana_lattice` | `04-discrete-math-lean4/choice-free-foundations/82_discrete_algebraic_physics_cores/DiscreteMath/DiscreteAlgebraicPhysicsCoresCert.lean:847` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `maxwell_lattice_field_strength_gauge_invariance_all_A_chi` | `04-discrete-math-lean4/choice-free-foundations/82_discrete_algebraic_physics_cores/DiscreteMath/DiscreteAlgebraicPhysicsCoresCert.lean:705` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `triality_is_order_three_automorphism` | `04-discrete-math-lean4/choice-free-foundations/84_d4_triality_cartan_automorphisms/DiscreteMath/D4TrialityCert.lean:48` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `half_spinor_equals_vector_only_in_dimension_eight` | `04-discrete-math-lean4/choice-free-foundations/84_d4_triality_cartan_automorphisms/DiscreteMath/D4TrialityCert.lean:85` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `carnot_bound` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Thermo/AdiabaticAccessibilityCut.lean:821` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `exact_jarzynski_implies_second_law` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Thermo/BoltzmannSanovFluctuation.lean:2296` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `QuantumNetworkAndThermoZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/lean4/QuantumNetworkAndThermoZeroAxiom/` |
| `ZeroAxiomDiscreteLib` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/` |
| `QuantumBootstrapZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/QuantumBootstrapZeroAxiom/` |
| `Ising3DPeierls` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Ising3DPeierlsZeroAxiom/` |
| `QuantumTFIM3D` | release asset: `quantum-phase-transitions-and-chemistry/lean4/QuantumTFIM3DZeroAxiom/` |
| `Pyrochlore3D` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Pyrochlore3DZeroAxiom/` |
| `Hubbard3DCubic` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Hubbard3DCubicZeroAxiom/` |
| `renou_qi_real_npa` | release asset: `quantum-phase-transitions-and-chemistry/certs_quantum_foundations/renou_qi_real_npa/` |
| `NonHurwitzMoufangCounterexamples.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Engines/GroupConvSpencer/NonHurwitzMoufangCounterexamples.lean` |
| `GroupSpencerCertificates.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Engines/GroupConvSpencer/GroupSpencerCertificates.lean` |

<a id="m1a"></a>
## M1a — Extremal Hypergraphs, Flag Algebras, and Hypercube Turán Bounds

- **PDF:** [`Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf`](Extremal_Hypergraphs_Codegree_Turan_and_Hypercube_Bounds_2026.pdf) — 63 pp., 618,627 B
- **SHA-256:** `52746200be5693dd79c6f1ab7ff7059b50fa21b25d98f0ff94c8977780051ec3`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/choice-free-foundations/19_turan_flag_algebra && lake build
cd 04-discrete-math-lean4/choice-free-foundations/33_even5_ramsey_multiplicity && lake build
cd 04-discrete-math-lean4/choice-free-foundations/34_zykov_2covered_master && lake build
cd 04-discrete-math-lean4/choice-free-foundations/37_hypercube_turan_inducibility && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/fano_plane && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/theta3_hypercube && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/vertex_q3_hypercube && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `mantel_theorem_all_n` | `04-discrete-math-lean4/choice-free-foundations/19_turan_flag_algebra/TuranFlag/Mantel.lean:96` | not recorded in the repository — run the package's `#print axioms` script |
| `goodman_ramsey_multiplicity_all_n` | `04-discrete-math-lean4/choice-free-foundations/19_turan_flag_algebra/TuranFlag/Goodman.lean:269` | not recorded in the repository — run the package's `#print axioms` script |
| `delta_is_even5_and_k54_free` | `04-discrete-math-lean4/choice-free-foundations/33_even5_ramsey_multiplicity/Even5RamseyCert.lean:169` | not recorded in the repository — run the package's `#print axioms` script |
| `hom_injective_of_2Covered` | `04-discrete-math-lean4/choice-free-foundations/34_zykov_2covered_master/ZykovMaster/Zykov3Graph.lean:83` | not recorded in the repository — run the package's `#print axioms` script |
| `c6_simplex_seidel_sq` | `04-discrete-math-lean4/choice-free-foundations/37_hypercube_turan_inducibility/HypercubeRecordsCert.lean:181` | not recorded in the repository — run the package's `#print axioms` script |
| `fano_plane_turan_density_three_quarters` | `04-discrete-math-lean4/extremal-combinatorics/fano_plane/DiscreteMath/HypergraphTuran/FanoTuranUpperBound.lean:1365` | not recorded in the repository — run the package's `#print axioms` script |
| `k4_all_n_of_cert` | `04-discrete-math-lean4/extremal-combinatorics/fano_plane/DiscreteMath/HypergraphTuran/FlagAlgebra3Eval.lean:1200` | not recorded in the repository — run the package's `#print axioms` script |
| `theta3_exact_limit` | `04-discrete-math-lean4/extremal-combinatorics/theta3_hypercube/ThetaC10/Theta3Exact.lean:977` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `rational proof-data bundles and 128/256-bit Rust scanners (Category 2/3, marked *)` | release asset |
| `standalone Lean files for Prop. k54m and cross-EKR theorems (archival supplements)` | release asset |

<a id="m1b"></a>
## M1b — Sidorenko Reflection-Cut Obstructions and Exact Ramsey Multiplicity

- **PDF:** [`Sidorenko_Reflection_Cut_Obstructions_and_Ramsey_Multiplicity_2026.pdf`](Sidorenko_Reflection_Cut_Obstructions_and_Ramsey_Multiplicity_2026.pdf) — 43 pp., 418,743 B
- **SHA-256:** `142e840e620e2799c60f9b3fff6f597b2b59b459ce1f9fb741eb3eeb2d91d435`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/choice-free-foundations/04_sidorenko_reflection_obstruction && lake build
cd 04-discrete-math-lean4/choice-free-foundations/04b_sidorenko_generalized_polygons && lake build
cd 04-discrete-math-lean4/choice-free-foundations/25_ramsey_barrier_certificates && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `reflection_cut_hom_cauchy_schwarz` | `04-discrete-math-lean4/choice-free-foundations/04_sidorenko_reflection_obstruction/Theory4/CauchySchwarz.lean:435` | not recorded in the repository — run the package's `#print axioms` script |
| `mobius_complement_no_reflection_cut_all_m` | `04-discrete-math-lean4/choice-free-foundations/04_sidorenko_reflection_obstruction/Theory4/MobiusComplement.lean:438` | not recorded in the repository — run the package's `#print axioms` script |
| `gp_no_reflection_cut` | `04-discrete-math-lean4/choice-free-foundations/04b_sidorenko_generalized_polygons/Paper48/GeneralizedPolygon.lean:871` | not recorded in the repository — run the package's `#print axioms` script |
| `thm34_even4_breaks_quarter` | `04-discrete-math-lean4/choice-free-foundations/25_ramsey_barrier_certificates/RamseyBarrierBreak/BarrierBreakTransfer.lean:126` | not recorded in the repository — run the package's `#print axioms` script |
| `blowup13_exact_recursion` | `04-discrete-math-lean4/choice-free-foundations/25_ramsey_barrier_certificates/RamseyBarrierBreak/BarrierBreakTransfer.lean:604` | not recorded in the repository — run the package's `#print axioms` script |
| `paley17_k4_free` | `04-discrete-math-lean4/choice-free-foundations/25_ramsey_barrier_certificates/RamseyBarrierBreak/BarrierBreakTransfer.lean:535` | not recorded in the repository — run the package's `#print axioms` script |
| `paley17_beats_009793` | `04-discrete-math-lean4/choice-free-foundations/25_ramsey_barrier_certificates/RamseyBarrierBreak/BarrierBreakTransfer.lean:581` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `32 zero-float flag-algebra / algebraic Ramsey artefacts (JSON duals, product tensors) and their Python checkers` | release asset |

<a id="m2"></a>
## M2 — Extremal Posets, Chain-Reversal Flag Algebras, LYM/EKR, and Frankl's Union-Closed Ceiling

- **PDF:** [`Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf`](Extremal_Posets_Boolean_Lattices_and_Union_Closed_Entropy_2026.pdf) — 74 pp., 742,573 B
- **SHA-256:** `dad0da81f6b75ebd7924272c1a030bed99045fcdbde72aeb3cc3321c80ab00a1`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/choice-free-foundations/18_extremal_set_theory_lym_ekr && lake build
cd 04-discrete-math-lean4/choice-free-foundations/36_d6_poset_bound && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/alllayer_d5_d6 && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/alllayer_diamond && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `lym_inequality_all_n` | `04-discrete-math-lean4/choice-free-foundations/18_extremal_set_theory_lym_ekr/ExtremalSetTheory/LymSperner.lean:71` | not recorded in the repository — run the package's `#print axioms` script |
| `erdos_ko_rado_katona_all_nk` | `04-discrete-math-lean4/choice-free-foundations/18_extremal_set_theory_lym_ekr/ExtremalSetTheory/ErdosKoRado.lean:429` | not recorded in the repository — run the package's `#print axioms` script |
| `diamond_free_lubell_le_five_halves` | `04-discrete-math-lean4/choice-free-foundations/18_extremal_set_theory_lym_ekr/ExtremalSetTheory/PosetLubell.lean:876` | not recorded in the repository — run the package's `#print axioms` script |
| `matQ48_exact_sos_psd` | `04-discrete-math-lean4/choice-free-foundations/36_d6_poset_bound/D6PosetBound.lean:20` | not recorded in the repository — run the package's `#print axioms` script |
| `all_544_orbits_le_201_80` | `04-discrete-math-lean4/choice-free-foundations/36_d6_poset_bound/D6PosetBound.lean:93` | not recorded in the repository — run the package's `#print axioms` script |
| `alllayer_d5_free_card_bound` | `04-discrete-math-lean4/extremal-combinatorics/alllayer_d5_d6/AllLayerDk/MainTheorems.lean:1053` | not recorded in the repository — run the package's `#print axioms` script |
| `alllayer_d6_free_card_bound` | `04-discrete-math-lean4/extremal-combinatorics/alllayer_d5_d6/AllLayerDk/MainTheorems.lean:1129` | not recorded in the repository — run the package's `#print axioms` script |
| `alllayer_q2_free_card_bound` | `04-discrete-math-lean4/extremal-combinatorics/alllayer_diamond/AllLayerDiamond/MainTheorem.lean:2243` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `zero-float verifiers: D7-D14 SOS tables, Katona m0=6 suite, 22-block antisymmetric Gram, M_{6,2} DP verifier, Hahn Bareiss, RREF quotient-matroid, 542-box Frankl interval verifier` | release asset |

<a id="m3"></a>
## M3 — Exact Algebraic Discrete Geometry: Kissing Numbers, Sphere Packing, Equiangular Lines, and Legendre Pairs

- **PDF:** [`Exact_Algebraic_Discrete_Geometry_2026.pdf`](Exact_Algebraic_Discrete_Geometry_2026.pdf) — 61 pp., 613,821 B
- **SHA-256:** `6d06371889cebb3a2e9aae85f90091fddd470e60ea94dbddd7204565d845c79f`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/discrete-geometry-and-sdp/UnifiedKissing && lake build
cd 04-discrete-math-lean4/discrete-geometry-and-sdp/EnergyLPCertificates && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/kissing_8_24 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/20_ramanujan_viazovska_modular_e8 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/38_leech_e8_zero_axiom_master && lake build
cd 04-discrete-math-lean4/choice-free-foundations/21_hoffman_delsarte && lake build
cd 04-discrete-math-lean4/choice-free-foundations/24_cat0_moore_cages && lake build
cd 04-discrete-math-lean4/choice-free-foundations/26_equiangular_parity_certificates && lake build
cd 04-discrete-math-lean4/choice-free-foundations/42_unified_clifford_legendre && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `kissing8_eq_240_ofield` | `04-discrete-math-lean4/extremal-combinatorics/kissing_8_24/Kissing8E8.lean:668` | not recorded in the repository — run the package's `#print axioms` script |
| `kissing24_eq_196560_ofield` | `04-discrete-math-lean4/extremal-combinatorics/kissing_8_24/Kissing24Leech.lean:2187` | not recorded in the repository — run the package's `#print axioms` script |
| `bannai_sloane_e8_attained_rat` | `04-discrete-math-lean4/discrete-geometry-and-sdp/UnifiedKissing/VerifyAxioms.lean:573` | not recorded in the repository — run the package's `#print axioms` script |
| `viazovska_Phi0_eq_9_DE4_sq` | `04-discrete-math-lean4/choice-free-foundations/20_ramanujan_viazovska_modular_e8/ViazovskaCohnModularE8.lean:327` | not recorded in the repository — run the package's `#print axioms` script |
| `leech_d24_all_four_quadrants_master` | `04-discrete-math-lean4/choice-free-foundations/38_leech_e8_zero_axiom_master/LeechOrder2PoleCancel.lean:684` | not recorded in the repository — run the package's `#print axioms` script |
| `hoffman_srg_universal` | `04-discrete-math-lean4/choice-free-foundations/21_hoffman_delsarte/HoffmanDelsarte/CoreTheorems.lean:567` | not recorded in the repository — run the package's `#print axioms` script |
| `no_equiangular_1_7_d33_N99` | `04-discrete-math-lean4/choice-free-foundations/26_equiangular_parity_certificates/EquiangularParity/Mod2ParityBounds.lean:608` | not recorded in the repository — run the package's `#print axioms` script |
| `full_p_kernel_legendre_impossible` | `04-discrete-math-lean4/choice-free-foundations/42_unified_clifford_legendre/UnifiedCliffordLegendre/LegendreImpossibility.lean:262` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `Category-2 witness files: 72 Riesz + 24 Gaussian sharp-design proofs, 25 Cohn-Elkies Sturm proofs, D4 refutations, three-point SDP proofs, Taylor(7) witnesses, Legendre-195 / H_392 / Hadamard files` | release asset |

<a id="m6a"></a>
## M6a — Entropic Additive Combinatorics, Non-Abelian PFR, and Matrix Spencer

- **PDF:** [`Entropic_Additive_Combinatorics_and_Group_Matrix_Spencer_2026.pdf`](Entropic_Additive_Combinatorics_and_Group_Matrix_Spencer_2026.pdf) — 60 pp., 542,080 B
- **SHA-256:** `90235e04eb0f5830444916ccfae0c0d27b9b870e8f718ea51c40e389e59f0966`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-discrete && lake build
cd 04-discrete-math-lean4/choice-free-foundations/06_petridis_ruzsa_renyi && lake build
cd 04-discrete-math-lean4/choice-free-foundations/06b_general_tsallis2_ruzsa && lake build
cd 04-discrete-math-lean4/choice-free-foundations/35_hurwitz_entropic_ruzsa && lake build
cd 04-discrete-math-lean4/choice-free-foundations/40_cosh2_pythagorean_hypercontractivity && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `ruzsa_triangle_inequality` | `04-discrete-math-lean4/choice-free-foundations/06_petridis_ruzsa_renyi/AdditiveCombinatorics/RuzsaPetridis.lean:52` | not recorded in the repository — run the package's `#print axioms` script |
| `petridis_lemma` | `04-discrete-math-lean4/choice-free-foundations/06_petridis_ruzsa_renyi/AdditiveCombinatorics/RuzsaPetridis.lean:106` | not recorded in the repository — run the package's `#print axioms` script |
| `plunnecke_ruzsa_k_B` | `04-discrete-math-lean4/choice-free-foundations/06_petridis_ruzsa_renyi/AdditiveCombinatorics/RuzsaPetridis.lean:297` | not recorded in the repository — run the package's `#print axioms` script |
| `tsallis2_ruzsa_triangle_general` | `04-discrete-math-lean4/choice-free-foundations/06b_general_tsallis2_ruzsa/GeneralTsallis2.lean:1099` | not recorded in the repository — run the package's `#print axioms` script |
| `tsallis2_submodularity_general` | `04-discrete-math-lean4/choice-free-foundations/06b_general_tsallis2_ruzsa/GeneralTsallis2.lean:1668` | not recorded in the repository — run the package's `#print axioms` script |
| `oct16_universal_classic_tsallis2_ruzsa` | `04-discrete-math-lean4/choice-free-foundations/35_hurwitz_entropic_ruzsa/HurwitzEntropicMaster.lean:1306` | not recorded in the repository — run the package's `#print axioms` script |
| `group_matrix_spencer_q8_lt_d4` | `04-discrete-math-lean4/choice-free-foundations/35_hurwitz_entropic_ruzsa/HurwitzEntropicMaster.lean:1808` | not recorded in the repository — run the package's `#print axioms` script |
| `tsallis2_submod_to_cosh2_bridge` | `04-discrete-math-lean4/choice-free-foundations/40_cosh2_pythagorean_hypercontractivity/Cosh2EscortBridge.lean:154` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `extended zero-axiom Lean packages (finite-group P2 SOS, order-16 Moufang dichotomy, cleared-exponent fibring, Dic3/M27/2O Bareiss)` | release asset |
| `exact rational Python verifiers: 6-copy S6 Farkas dual/primal, 4-copy Zhang-Yeung primal, 71-group Spencer census, 124 fibring checks` | release asset |

<a id="m6b"></a>
## M6b — Choice-Free Polynomial Method, Slice-Rank, Haemers Minrank, and Szemeredi Regularity

- **PDF:** [`Orthogonality_Graph_Spectra_Polynomial_Method_and_Graph_Regularity_2026.pdf`](Orthogonality_Graph_Spectra_Polynomial_Method_and_Graph_Regularity_2026.pdf) — 65 pp., 638,360 B
- **SHA-256:** `20dc0c244899611b900d3d7a9b233aeb8c0bfc8e2f34458618f8c4d526edc705`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/choice-free-foundations/07a_polynomial_method_kakeya && lake build
cd 04-discrete-math-lean4/choice-free-foundations/07b_chevalley_egz_alontarsi && lake build
cd 04-discrete-math-lean4/choice-free-foundations/17_capset_slicerank && lake build
cd 04-discrete-math-lean4/choice-free-foundations/03_minrank_slicerank_spectrum && lake build
cd 04-discrete-math-lean4/choice-free-foundations/12_szemeredi_removal_roth && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `alon_combinatorial_nullstellensatz` | `04-discrete-math-lean4/choice-free-foundations/07a_polynomial_method_kakeya/PolyMethod/Nullstellensatz.lean:378` | not recorded in the repository — run the package's `#print axioms` script |
| `cauchy_davenport_all_p` | `04-discrete-math-lean4/choice-free-foundations/07a_polynomial_method_kakeya/PolyMethod/Sumsets.lean:249` | not recorded in the repository — run the package's `#print axioms` script |
| `dvir_kakeya_bound_all_n_q` | `04-discrete-math-lean4/choice-free-foundations/07a_polynomial_method_kakeya/PolyMethod/Kakeya.lean:148` | not recorded in the repository — run the package's `#print axioms` script |
| `chevalley_warning_nontrivial_zero` | `04-discrete-math-lean4/choice-free-foundations/07b_chevalley_egz_alontarsi/PolyExt/ChevalleyWarning.lean:347` | not recorded in the repository — run the package's `#print axioms` script |
| `alon_tarsi_coloring_criterion` | `04-discrete-math-lean4/choice-free-foundations/07b_chevalley_egz_alontarsi/PolyExt/OlsonAlonTarsi.lean:463` | not recorded in the repository — run the package's `#print axioms` script |
| `ellenberg_gijswijt_cap_bound` | `04-discrete-math-lean4/choice-free-foundations/17_capset_slicerank/SliceRank/EllenbergGijswijt.lean:534` | not recorded in the repository — run the package's `#print axioms` script |
| `haemers_via_tao_slice_rank` | `04-discrete-math-lean4/choice-free-foundations/03_minrank_slicerank_spectrum/Spectrum/TaoSliceRankBridge.lean:619` | not recorded in the repository — run the package's `#print axioms` script |
| `roth_3ap_theorem` | `04-discrete-math-lean4/choice-free-foundations/12_szemeredi_removal_roth/Regularity/Roth3AP.lean:996` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `computed witness lists: admissible sets A(8,5)-A(15,10), 464-cap in F_3^8, Edel triples` | supplement: `extended-certificates-supplement-v1.1/data/M6b_witnesses/` |

<a id="m7a"></a>
## M7a — Quantum Nonlocality, Galois Obstructions, and Non-Shannon Secret Sharing

- **PDF:** [`Quantum_Nonlocality_Galois_Obstructions_and_NonShannon_Information_2026.pdf`](Quantum_Nonlocality_Galois_Obstructions_and_NonShannon_Information_2026.pdf) — 56 pp., 539,934 B
- **SHA-256:** `3bfa723d0c9a7a925028825d16af127693c2a7b2cf4ff409cf11c9d42ac7abe7`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 04-discrete-math-lean4/choice-free-foundations/27_universal_matroid_theory && lake build
cd 04-discrete-math-lean4/choice-free-foundations/31_convex_geometry_radon_helly && lake build
cd 04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `lp_strong_duality_cert` | `02-atomic-lean4/atomic-discrete/AtomicDiscrete/Farkas.lean:59` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `schatten_even_trace_nonneg` | `02-atomic-lean4/atomic-discrete/AtomicDiscrete/CurvatureSchatten.lean:295` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `normSq_mul` | `02-atomic-lean4/atomic-transcendental/AtomicTranscendental/GaussianInt.lean:49` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `rado_edmonds_greedy_iff_matroid` | `04-discrete-math-lean4/choice-free-foundations/27_universal_matroid_theory/UniversalMatroid/RadoEdmonds.lean:993` | not recorded in the repository — run the package's `#print axioms` script |
| `dual_rank_formula` | `04-discrete-math-lean4/choice-free-foundations/27_universal_matroid_theory/UniversalMatroid/Duality.lean:169` | not recorded in the repository — run the package's `#print axioms` script |
| `lp_strong_duality_all_mn` | `04-discrete-math-lean4/choice-free-foundations/31_convex_geometry_radon_helly/ConvexGeom/FarkasLPDuality.lean:704` | not recorded in the repository — run the package's `#print axioms` script |
| `helly_theorem_all_d` | `04-discrete-math-lean4/choice-free-foundations/31_convex_geometry_radon_helly/ConvexGeom/Helly.lean:19` | not recorded in the repository — run the package's `#print axioms` script |
| `threshold_majorization_all_n` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Quantum/DephasingMajorization.lean:289` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `307-word Renou real-NPA matrix (renou_qi_real_npa)` | release asset: `quantum-phase-transitions-and-chemistry/certs_quantum_foundations/renou_qi_real_npa/` |
| `Lean/Python archives: S8/S6 Bregman proofs, 88x88 I3322 Bareiss, Dedekind/Sturm Galois verifiers, Vamos Farkas duals, 19 secret-sharing Farkas files, G6 Ingleton witness` | release asset |

<a id="m7b"></a>
## M7b — Grothendieck Constants, Hypermetric vs. Degree-4 Sum-of-Squares Barriers, Bivariate Bicycle qLDPC Codes, and Duursma's Riemann Hypothesis

- **PDF:** [`Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf`](Grothendieck_Relaxations_qLDPC_Codes_and_Duursma_Zeta_Polynomials_2026.pdf) — 63 pp., 635,313 B
- **SHA-256:** `99e93a1b3fa32c0a24661e759ebdd89377a2d134fc7f1dea5e42de19bd17634e`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
cd 04-discrete-math-lean4/choice-free-foundations/02_grothendieck_barrier_sos4 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/39_ncsos_gerzon_etf && lake build
cd 04-discrete-math-lean4/choice-free-foundations/15_coding_theory_macwilliams && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `universal_three_halves_barrier_odd_hypermetric` | `04-discrete-math-lean4/choice-free-foundations/02_grothendieck_barrier_sos4/GrothendieckBarrier.lean:298` | not recorded in the repository — run the package's `#print axioms` script |
| `kg_plus_threshold_d9_d11` | `04-discrete-math-lean4/choice-free-foundations/02_grothendieck_barrier_sos4/GrothendieckBarrier.lean:588` | not recorded in the repository — run the package's `#print axioms` script |
| `gerzon_m3_gosset28_sos4_bound` | `04-discrete-math-lean4/choice-free-foundations/39_ncsos_gerzon_etf/GerzonETF.lean:308` | not recorded in the repository — run the package's `#print axioms` script |
| `gerzon_m5_conway276_sos4_bound` | `04-discrete-math-lean4/choice-free-foundations/39_ncsos_gerzon_etf/GerzonETF.lean:396` | not recorded in the repository — run the package's `#print axioms` script |
| `macwilliams_identity_all_n` | `04-discrete-math-lean4/choice-free-foundations/15_coding_theory_macwilliams/CodingTheory/MacWilliams.lean:506` | not recorded in the repository — run the package's `#print axioms` script |
| `gilbert_varshamov_existence_all_qnd` | `04-discrete-math-lean4/choice-free-foundations/15_coding_theory_macwilliams/CodingTheory/GilbertVarshamov.lean:140` | not recorded in the repository — run the package's `#print axioms` script |
| `plotkin_bound_qary_all_qnd` | `04-discrete-math-lean4/choice-free-foundations/15_coding_theory_macwilliams/CodingTheory/Plotkin.lean:409` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `ten-bundle BB qLDPC Lean formalization (28 files, 4,006 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M7b_bb_qldpc_ten_bundles/` |
| `unified all-n Type III Duursma RH bundle (421 theorems) and 141-theorem Z[[t]] cutoff bundle` | supplement: `extended-certificates-supplement-v1.1/lean4/M7b_duursma_type3_all_n_421/` and `extended-certificates-supplement-v1.1/lean4/M7b_duursma_type3_cutoff/` |

<a id="m8"></a>
## M8 — High-Dimensional Expanders, Boolean Analysis, Metric Geometry, and Circulant Synchronization

- **PDF:** [`Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf`](Metric_Expanders_Boolean_Analysis_Synchronization_and_Ricci_Curvature_2026.pdf) — 96 pp., 778,551 B
- **SHA-256:** `24fcd1cd60e865e44c3c3f7763c9ed5ec317c6d95eacfa81a3711353c55e975c`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/choice-free-foundations/08_universal_expander_theory && lake build
cd 04-discrete-math-lean4/choice-free-foundations/24_cat0_moore_cages && lake build
cd 04-discrete-math-lean4/choice-free-foundations/16_generalized_polygons_cat0 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/01_feit_higman_lp_hdx && lake build
cd 04-discrete-math-lean4/choice-free-foundations/22_hdx_local_to_global_cat0 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/41_cat0_rigidity_towers && lake build
cd 04-discrete-math-lean4/choice-free-foundations/84_d4_triality_cartan_automorphisms && lake build
cd 04-discrete-math-lean4/choice-free-foundations/39_ncsos_gerzon_etf && lake build
cd 04-discrete-math-lean4/choice-free-foundations/09_bonami_kkl_kalai_arrow && lake build
cd 04-discrete-math-lean4/choice-free-foundations/40_cosh2_pythagorean_hypercontractivity && lake build
cd 04-discrete-math-lean4/choice-free-foundations/10_boolean_complexity_quartet && lake build
cd 04-discrete-math-lean4/choice-free-foundations/05_signed_interlacing_huang && lake build
cd 04-discrete-math-lean4/choice-free-foundations/21_hoffman_delsarte && lake build
cd 04-discrete-math-lean4/discrete-geometry-and-sdp/MRASdpAllL && lake build
cd 04-discrete-math-lean4/choice-free-foundations/23_mra_extreme_gaps && lake build
cd 04-discrete-math-lean4/choice-free-foundations/02_grothendieck_barrier_sos4 && lake build
cd 04-discrete-math-lean4/choice-free-foundations/26_equiangular_parity_certificates && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `nilli_alon_boppana_edge_barrier` | `04-discrete-math-lean4/choice-free-foundations/08_universal_expander_theory/UniversalExpander/Theorem3_Nilli.lean:702` | not recorded in the repository — run the package's `#print axioms` script |
| `q_unif_convex_harmonic_rigidity` | `04-discrete-math-lean4/choice-free-foundations/01_feit_higman_lp_hdx/Theory1/UniformConvexHDX.lean:1035` | not recorded in the repository — run the package's `#print axioms` script |
| `nonlinear_cat0_local_to_global_poincare` | `04-discrete-math-lean4/choice-free-foundations/22_hdx_local_to_global_cat0/HdxLocalToGlobalCat0/NonlinearCat0HDX.lean:835` | not recorded in the repository — run the package's `#print axioms` script |
| `higman_sims_cat0_44_over_25` | `04-discrete-math-lean4/choice-free-foundations/41_cat0_rigidity_towers/CAT0RigidityTowers.lean:280` | not recorded in the repository — run the package's `#print axioms` script |
| `kalai_arrow_impossibility_all_n` | `04-discrete-math-lean4/choice-free-foundations/09_bonami_kkl_kalai_arrow/HypercontractivityArrow/KalaiArrow.lean:969` | not recorded in the repository — run the package's `#print axioms` script |
| `huang_sensitivity_conjecture_all_n` | `04-discrete-math-lean4/choice-free-foundations/05_signed_interlacing_huang/SignedInterlacing/HuangSensitivity.lean:1226` | not recorded in the repository — run the package's `#print axioms` script |
| `bandeira103_all_L_psd` | `04-discrete-math-lean4/discrete-geometry-and-sdp/MRASdpAllL/MRASdpAllL/AllLCert.lean:1098` | not recorded in the repository — run the package's `#print axioms` script |
| `universal_boolean_complexity_quartet_grand_bridge` | `04-discrete-math-lean4/choice-free-foundations/10_boolean_complexity_quartet/BooleanComplexityQuartet.lean:16` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `Ollivier-Ricci archival Lean bundles (84 + 157 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M8_ollivier_ricci/` |
| `Vershik fundamental polytope archival Lean bundles (67 + 187 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M8_vershik_polytopes/` |
| `L_infinity-Hodge rigidity archival Lean module` | not packaged in this release |

<a id="m10a"></a>
## M10a — Exact Algebraic Control, Lyapunov and Barrier Positivity, and Zero-Axiom Post-Quantum Cryptography

- **PDF:** [`Exact_Algebraic_Control_Positivity_and_Post_Quantum_Arithmetic_2026.pdf`](Exact_Algebraic_Control_Positivity_and_Post_Quantum_Arithmetic_2026.pdf) — 57 pp., 509,581 B
- **SHA-256:** `84538699e0e0723c3ac9b03d5e18b5f8406668d41ca557645a77600d302476e0`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-dynamics && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `rump_congruence_lowerTri_pd` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:411` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `lyapunov_quadratic_sdd_invariant` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/Lyapunov.lean:61` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `lyapunov_geometric_decay` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/Lyapunov.lean:82` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `mulNonneg_sound` | `02-atomic-lean4/atomic-rat/AtomicRat/Interval.lean:71` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `ZeroAxiomDiscreteLib` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/` |
| `ZeroAxiomDiscreteLib/Core/ExactRat.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Core/ExactRat.lean` |
| `ZeroAxiomDiscreteLib/Control/OrderedRingSOS.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Control/OrderedRingSOS.lean` |
| `ZeroAxiomDiscreteLib/Control/NonlinearLyapunovSOS.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Control/NonlinearLyapunovSOS.lean` |
| `ZeroAxiomDiscreteLib/Control/ControlBarrierCBF.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Control/ControlBarrierCBF.lean` |
| `ZeroAxiomDiscreteLib/Control/LipSDP_NeuralRobustness.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Control/LipSDP_NeuralRobustness.lean` |
| `ZeroAxiomDiscreteLib/Control/CertData.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Control/CertData.lean` |
| `ZeroAxiomDiscreteLib/PQC/NIST/FIPS203_MLKEM.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/NIST/FIPS203_MLKEM.lean` |
| `ZeroAxiomDiscreteLib/PQC/NIST/FIPS204_MLDSA.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/NIST/FIPS204_MLDSA.lean` |
| `ZeroAxiomDiscreteLib/PQC/NIST/FIPS206_FNDSA_NTRU.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/NIST/FIPS206_FNDSA_NTRU.lean` |
| `ZeroAxiomDiscreteLib/PQC/NIST/LatticePQCSecurity.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/NIST/LatticePQCSecurity.lean` |
| `ZeroAxiomDiscreteLib/PQC/ZK/FIPS205_SLHDSA.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/ZK/FIPS205_SLHDSA.lean` |
| `ZeroAxiomDiscreteLib/PQC/ZK/NIST_HQC.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/ZK/NIST_HQC.lean` |
| `ZeroAxiomDiscreteLib/PQC/ZK/ZK_STARK_Fields_FRI.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/PQC/ZK/ZK_STARK_Fields_FRI.lean` |
| `AxiomAuditAll.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/AxiomAuditAll.lean` |
| `ZeroAxiomControlAndAISafety` | supplement: `extended-certificates-supplement-v1.1/lean4/ZeroAxiomControlAndAISafety/` |
| `ZeroAxiomNISTPQC` | supplement: `extended-certificates-supplement-v1.1/lean4/ZeroAxiomNISTPQC/` |
| `ZeroAxiomPQCAndZK` | supplement: `extended-certificates-supplement-v1.1/lean4/ZeroAxiomPQCAndZK/` |
| `12-theorem Rump-Brauer-Lorentz Lean package (RumpBrauerPD.lean, name per M13a)` | supplement: `extended-certificates-supplement-v1.1/lean4/RumpBrauer/` |
| `zero-float Muldowney-Li contraction / Lyapunov-basin checker` | not packaged in this release |
| `15-kernel Rust/Python constant-time extraction + Z3 translation-validation suite` | not packaged in this release |
| `hqc_specifications_v5.1.pdf (external URL, not in Git tree)` | not packaged in this release |

<a id="m10b"></a>
## M10b — Integral Exceptional Algebras, Knot Invariants, and Algebraic Graph Determinants

- **PDF:** [`Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf`](Integral_Exceptional_Algebras_Knots_and_Graph_Determinants_2026.pdf) — 69 pp., 654,614 B
- **SHA-256:** `e4b13d97fd826bcf6976f5b96ef34b9b79022049233614ec65ec4c603d7635e0`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 04-discrete-math-lean4/topology-pqc-and-qldpc/100_integral_e6_e7_freudenthal_tits && lake build
cd 04-discrete-math-lean4/topology-pqc-and-qldpc/export_op1_two_sided_unknotting && lake build
cd 04-discrete-math-lean4/extremal-combinatorics/pretzel_p7772 && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `unknotting_number_nonadditivity_unconditional` | `04-discrete-math-lean4/topology-pqc-and-qldpc/export_op1_two_sided_unknotting/GoeritzUnconditional.lean:92` | not recorded in the repository — run the package's `#print axioms` script |
| `not_unknotsIn_2_D71_and_D71bar_unconditional` | `04-discrete-math-lean4/topology-pqc-and-qldpc/export_op1_two_sided_unknotting/GoeritzUnconditional.lean:72` | not recorded in the repository — run the package's `#print axioms` script |
| `unknotting_7_1_connSum_mirror_le_5` | `04-discrete-math-lean4/topology-pqc-and-qldpc/export_op1_two_sided_unknotting/UpperBound.lean:620` | not recorded in the repository — run the package's `#print axioms` script |
| `not_unknotsIn_9_DP7772_and_DP7772bar` | `04-discrete-math-lean4/extremal-combinatorics/pretzel_p7772/OddPretzelSignature.lean:226` | not recorded in the repository — run the package's `#print axioms` script |
| `e6z_generators_and_relations` | `04-discrete-math-lean4/topology-pqc-and-qldpc/100_integral_e6_e7_freudenthal_tits/DiscreteMath/ExceptionalAlgebra/ExceptionalCubicAndQuarticZ.lean:60` | not recorded in the repository — run the package's `#print axioms` script |
| `cubic_dual_pair_theory` | `04-discrete-math-lean4/topology-pqc-and-qldpc/100_integral_e6_e7_freudenthal_tits/DiscreteMath/ExceptionalAlgebra/ExceptionalCubicAndQuarticZ.lean:53` | not recorded in the repository — run the package's `#print axioms` script |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `archival bundle: sedenion box-kites, Cayley-Dickson tower, Artin B4, Zagier windmill (834 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M10b_sedenion_cayley_dickson_b4_zagier/` |
| `archival bundle: perturbed Alexander invariant rho_1 (293 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M10b_perturbed_alexander_rho1/` |
| `archival bundles: Ihara-Bass, Tutte matrix-tree, Hermite reduction, Khrapchenko (654 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M10b_ihara_tutte_hermite_khrapchenko/` |
| `archival bundles: Laplacian inertia, Kirchhoff, graph Jacobian, Faulhaber, ADE Coxeter (1,206 theorems)` | supplement: `extended-certificates-supplement-v1.1/lean4/M10b_laplacian_kirchhoff_faulhaber_coxeter/` |

<a id="m12"></a>
## M12 — Exact 2D and 3D Quantum Ising Phase Transitions and Classical Peierls Barriers

- **PDF:** [`Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf`](Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf) — 67 pp., 667,769 B
- **SHA-256:** `f5756ea57ca7e446f63f823533d324e60508f670877e6ca820135e61c5a54bd2`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ising-5p0208-5p4180/verify_wallbreaker_r2_zero_float.py   # PASS 34.53 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-lambda-simon-lieb/verify_wallbreaker_r2_zero_float.py   # PASS 18.09 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/tfim-3d-ehrenfest-5plus/verify_tfim3d_5plus_zero_float.py   # PASS 8.71 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/reduced-support-energy-witness/verify_reduced_support_energy_witness.py   # PASS 3.36 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-dynamics && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `simon_lieb_neumann_bound` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/SimonLieb.lean:106` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `simon_lieb_iter_decay` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/SimonLieb.lean:76` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `anderson_dd_cluster_lb` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/AndersonCluster.lean:77` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `riemann_inc_sandwich` | `02-atomic-lean4/atomic-transcendental/AtomicTranscendental/RiemannSum.lean:81` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `peierls_bound` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Statistical/PeierlsContours.lean:375` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `peierls_sum` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Statistical/PeierlsContours.lean:248` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `extended archival supplement: 1D/2D expansions, polycubes, SAW, Ruozzi brackets, Watson/Polya constants, 9-field sweep, 2D [2.7800,3.3155] suite, LR-QAOA-2, finite-T coth quadrature, weight-4 shift scripts` | release asset |

<a id="m13a"></a>
## M13a — Exact Two-Electron Reduced Density Matrix Quantum Chemistry and Molecular Ground-State Lower Bounds

- **PDF:** [`Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf`](Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf) — 48 pp., 470,728 B
- **SHA-256:** `e53af2705b716afda5c9610b041c56835a5d1b1638a6f83695289913b2182908`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6_zero_float.py   # PASS 5.47 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6b_zero_float.py   # PASS 14.63 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/quantum-chemistry-2rdm/verify_vt6c_zero_float.py   # PASS 34.15 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `quadForm_ge_sdd_margin` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:78` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `dd_quadForm_nonneg` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:224` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `matVec_fwdSolve` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:369` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `rump_congruence_lowerTri_pd` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:411` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `rump_congruence_rightInv_pd` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:431` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `YangMillsAndChemZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/YangMillsAndChemZeroAxiom/` |
| `CARNormalOrder.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/CARNormalOrder.lean` |
| `Molecular2RDMBootstrap.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/Molecular2RDMBootstrap.lean` |
| `H2Dissociation.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/H2Dissociation.lean` |
| `H4Dissociation.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/H4Dissociation.lean` |
| `LiHDissociation.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/LiHDissociation.lean` |
| `N2Dissociation.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Chem2RDM/N2Dissociation.lean` |
| `RumpBrauerPD.lean` | supplement: `extended-certificates-supplement-v1.1/lean4/RumpBrauer/` |
| `STO-3G 59-instance corpus (39 + 4 + 16 JSON witnesses) and its two verifiers` | release asset |
| `11-block Bareiss-versus-Chordal+Rump benchmark bundle` | not packaged in this release |

<a id="m13b"></a>
## M13b — Infinite-Lattice Hubbard Models, Frustrated Antiferromagnets, and Exact Many-Body Thermodynamics

- **PDF:** [`Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf`](Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf) — 65 pp., 628,735 B
- **SHA-256:** `b499ae375d977e95ef60a7eaac5271c4de3e6cff1122a1024bc95971be0e4ed6`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/hubbard-2d-3d/verify_vt_phys1_hubbard.py   # PASS 10.26 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/reduced-support-energy-witness/verify_reduced_support_energy_witness.py   # PASS 3.36 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 02-atomic-lean4/atomic-dynamics && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
cd 04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `anderson_quadForm_decomp` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/AndersonCluster.lean:30` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `anderson_ground_energy_lb` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/AndersonCluster.lean:56` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `peierls_bound` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Statistical/PeierlsContours.lean:375` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |
| `threshold_majorization_all_n` | `04-discrete-math-lean4/choice-free-foundations/91_integer_second_law_thermodynamics/DiscreteMath/Quantum/DephasingMajorization.lean:289` | ⊆ `{propext, Quot.sound}` (bundle-level claim in the package manifest; per-theorem output not stored) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `Hubbard2DZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/Hubbard2DZeroAxiom/` |
| `Hubbard3DCubicZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Hubbard3DCubicZeroAxiom/` |
| `Pyrochlore3DZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/lean4/Pyrochlore3DZeroAxiom/` |
| `Kagome2DZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/Kagome2DZeroAxiom/` |
| `Hubbard2D/LatticeCAR.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/Hubbard/Hubbard2D/LatticeCAR.lean` |
| `Hubbard2D/FockSddCertEngine.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/Hubbard/Hubbard2D/FockSddCertEngine.lean` |
| `Hubbard2D/ConcreteFockCerts2D.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/Hubbard/Hubbard2D/ConcreteFockCerts2D.lean` |
| `Hubbard2D/CuprateBracketsCert.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/Hubbard/Hubbard2D/CuprateBracketsCert.lean` |
| `Kagome2DZeroAxiom/BallotSU2Soundness.lean` | supplement: `extended-certificates-supplement-v1.1/lean4/Kagome2DZeroAxiom/Kagome2DZeroAxiom/BallotSU2Soundness.lean` |
| `Kagome2DZeroAxiom/SddCholeskyExact.lean` | supplement: `extended-certificates-supplement-v1.1/lean4/Kagome2DZeroAxiom/Kagome2DZeroAxiom/SddCholeskyExact.lean` |
| `Kagome2DZeroAxiom/ConcreteRecords2D.lean` | supplement: `extended-certificates-supplement-v1.1/lean4/Kagome2DZeroAxiom/Kagome2DZeroAxiom/ConcreteRecords2D.lean` |
| `(internal artefact name withheld)` | release asset |

<a id="m14"></a>
## M14 — Exact Spectral Bounds for Spatially-Reduced Yang-Mills Matrix Mechanics, Non-Borel Instantons, Planar Matrix Models, and Atomic Hamiltonians

- **PDF:** [`Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf`](Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf) — 67 pp., 697,150 B
- **SHA-256:** `8c7a64b79f0169ee8c61cf651fac04ac655eac76f37fdc322d36a952ee9965b3`

**Python verifiers**

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt5_zero_float.py   # PASS 5.56 s
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/yang-mills-mass-gaps/verify_vt_phys2_ym.py   # PASS 6.41 s
```

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-poly && lake build
cd 02-atomic-lean4/atomic-transcendental && lake build
cd 02-atomic-lean4/atomic-dynamics && lake build
cd 02-atomic-lean4/atomic-discrete && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `rump_congruence_lowerTri_pd` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:411` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `bernstein_positivity_cert` | `02-atomic-lean4/atomic-poly/AtomicPoly/Certificates.lean:245` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `simon_lieb_neumann_bound` | `02-atomic-lean4/atomic-dynamics/AtomicDynamics/SimonLieb.lean:106` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `DoubleWellAndSimonZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/DoubleWellAndSimonZeroAxiom/` |
| `YangMillsAndChemZeroAxiom` | supplement: `extended-certificates-supplement-v1.1/lean4/YangMillsAndChemZeroAxiom/` |
| `Physics/DoubleWell/CertData.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/DoubleWell/CertData.lean` |
| `Physics/DoubleWell/Coupled2DWeylSOS.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/DoubleWell/Coupled2DWeylSOS.lean` |
| `Physics/DoubleWell/DoubleWellInstanton.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/DoubleWell/DoubleWellInstanton.lean` |
| `Physics/DoubleWell/Simon1983MassGap.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/DoubleWell/Simon1983MassGap.lean` |
| `Physics/YangMills/Core/OperatorBareiss.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Core/OperatorBareiss.lean` |
| `Physics/YangMills/Core/OperatorLDLT.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/Core/OperatorLDLT.lean` |
| `Physics/YangMills/MatrixQM/PlanarMatrixAlg.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/MatrixQM/PlanarMatrixAlg.lean` |
| `Physics/YangMills/MatrixQM/PlanarBIPZCertData.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/MatrixQM/PlanarBIPZCertData.lean` |
| `Physics/YangMills/MatrixQM/PlanarBIPZ16Digit.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/MatrixQM/PlanarBIPZ16Digit.lean` |
| `Physics/YangMills/MatrixQM/YangMillsCertData.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/MatrixQM/YangMillsCertData.lean` |
| `Physics/YangMills/MatrixQM/YangMills2MatrixBootstrap.lean` | release asset: `quantum-phase-transitions-and-chemistry/lean4/ZeroAxiomDiscreteLib/ZeroAxiomDiscreteLib/Physics/YangMills/MatrixQM/YangMills2MatrixBootstrap.lean` |
| `verify_sturm_airy_tail_exact.py` | supplement: `extended-certificates-supplement-v1.1/python/M14_sturm_airy_tail/` |
| `verify_a08_bonus8_zero_float.py` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/a08_bonus8_pt_symmetric_and_nonborel_octic/verify_a08_bonus8_zero_float.py` |
| `certs_a08_bonus8.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/a08_bonus8_pt_symmetric_and_nonborel_octic/certs_a08_bonus8.json` |
| `verify_c207_bonus9_zero_float.py` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c207_bonus9_qcd_cornell_quarkonium_and_yukawa/verify_c207_bonus9_zero_float.py` |
| `c207_bonus9_certs.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c207_bonus9_qcd_cornell_quarkonium_and_yukawa/c207_bonus9_certs.json` |
| `Python/JSON bundles: 11 three-body Coulomb states, 23 quadratic Zeeman states, finite-N Lieb-Thirring crossover, 81-disc PT-cubic resolvent contours` | partially — supplement: `extended-certificates-supplement-v1.1/python/M14_quadratic_zeeman_23_states/` and `extended-certificates-supplement-v1.1/python/M14_pt_cubic_81_disc_contours/`; the three-body Coulomb and Lieb–Thirring data are not packaged |

<a id="m15"></a>
## M15 — Exact Rational Conformal Bootstrap for 1D SL(2,R), 2D Ising, and 3D Ising Benchmarks

- **PDF:** [`Exact_Rational_Conformal_Bootstrap_for_1D_2D_and_3D_CFT_2026.pdf`](Exact_Rational_Conformal_Bootstrap_for_1D_2D_and_3D_CFT_2026.pdf) — 30 pp., 293,579 B
- **SHA-256:** `380c8c46ded0b557b4ece8b32d9950d9ce38e3f35853f7c977462c08e0509afe`

**Python verifiers**

None in this repository for this volume (see gaps below).

**Lean 4 packages** (toolchain `leanprover/lean4:v4.34.1`, `Init` only)

```bash
cd 02-atomic-lean4/atomic-rat && lake build
cd 02-atomic-lean4/atomic-matrix && lake build
cd 02-atomic-lean4/atomic-poly && lake build
```

**Main kernel-checked theorems**

| Theorem | Location | Axiom status |
| :--- | :--- | :--- |
| `bernstein_positivity_cert` | `02-atomic-lean4/atomic-poly/AtomicPoly/Certificates.lean:245` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `bernstein_interval_lower_bound` | `02-atomic-lean4/atomic-poly/AtomicPoly/Certificates.lean:289` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `sdd_quadForm_pos` | `02-atomic-lean4/atomic-matrix/AtomicMatrix/Certificates.lean:232` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |
| `isqrt_spec` | `02-atomic-lean4/atomic-rat/AtomicRat/Interval.lean:95` | `[]` — no axioms (recorded in `02-atomic-lean4/AXIOM_AUDIT_LOG.txt`) |

**Cited artefacts not packaged in this repository**

| Cited artefact | Packaging |
| :--- | :--- |
| `ConformalBootstrapZeroAxiom` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/` |
| `CFTBoot/ExactRat.lean` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/CFTBoot/ExactRat.lean` |
| `CFTBoot/BareissPSD.lean` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/CFTBoot/BareissPSD.lean` |
| `CFTBoot/SturmBernstein.lean` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/CFTBoot/SturmBernstein.lean` |
| `CFTBoot/Soundness.lean` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/CFTBoot/Soundness.lean` |
| `CFTBoot/ConcreteCerts.lean` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/ConformalBootstrapZeroAxiom/CFTBoot/ConcreteCerts.lean` |
| `verify_conformal_bootstrap_zero_float.py` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/verify_conformal_bootstrap_zero_float.py` |
| `verify_conformal_50digit_margins.py` | not distributed (a 50-digit numerical cross-check, not a certificate check); the exact certificates verify with release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/verify_conformal_bootstrap_zero_float.py` |
| `conformal_50digit_margins_output.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/conformal_50digit_margins_output.json` |
| `cert_g3_cft_1d_bootstrap.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/certs/cert_g3_cft_1d_bootstrap.json` |
| `cert_g3_cft_2d_ising.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/certs/cert_g3_cft_2d_ising.json` |
| `cert_g3_cft_3d_ising.json` | release asset: `quantum-phase-transitions-and-chemistry/certs_physics_2d_and_qft/chem_2rdm_and_ym/c208_conformal_bootstrap/certs/cert_g3_cft_3d_ising.json` |

