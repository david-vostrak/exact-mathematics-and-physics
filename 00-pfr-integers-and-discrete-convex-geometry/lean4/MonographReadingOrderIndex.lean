-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import FinitaryPrimitives
import SymmetryCenterZeroWrap
import FreimanQuotientLift
import ZeroWrapAndReductionCore
import TypeLikelihoodAndLift
import RationalDFTBohrPFRZ
import StepConcavePeelVolume
import DiscreteConvexRigidity
import BarnesWallMinimalNorm
import SublatticePeeling

/-!
# MonographReadingOrderIndex.lean

Monograph Reading-Order Entrypoint & Live Axiom-Audit Index
===========================================================
Companion formalization index for:
  "Quasipolynomial Freiman-Ruzsa Structure over the Integers
   with Linear Dimension and Discrete Convex Rigidity" (2026).

This standalone `Init`-only Lean 4.34.1 entrypoint imports the $10$ compiled
formalization modules (zero Mathlib, audited with `#print axioms` for zero
choice, zero unfinished proofs, and zero native evaluation) and presents every flagship
formalized theorem in the reading order of Monograph Sections 1 through 8
and Main Theorems A--D.

Verification Scope Classification (per Appendix A):
  [End-to-End]   Full mathematical statement formalized end-to-end in Lean 4.
  [Core Kernel]  Exact algebraic, combinatorial, or numerical kernel
                 formalized in Lean 4; surrounding finite-set, lattice,
                 SNF, or convex-geometry assembly is proved in the monograph.

Running this file under Lean 4.34.1 (with the compiled `.olean` directory on
`LEAN_PATH`) live-checks every imported declaration and audits `#print axioms`
across the entire monograph in a single pass.
-/

namespace MonographReadingOrderIndex

/-!
================================================================================
  ROADMAP OF MAIN THEOREMS (Monograph Section 1: Introduction & Main Results)
================================================================================

  * Theorem A (Linear-Dimension Quasipolynomial PFR over Z; Section 5):
      Cover finite A ⊂ Z (|A + A| <= K |A|) by 2^{O(k log(2k))} translates of a
      proper centered convex progression of size 2^{O(k log(2k))} |A| and
      strictly linear dimension d_Z <= 2000 k.
      -> Rational DFT engine, M-ary dissociation, zero-loss Z-lift, and linear
         dimension assembly live in Section 5 below (`RationalDFTBohrPFRZ`).

  * Theorem B (Fourier-Free Universal Lattice Lift & Bounded-Diameter Closure;
      Sections 3-4):
      Construct a Fourier-free universal Freiman-H lattice lift of rank
      d' < 1050 k via pure-Q type-likelihood potential Psi_N, algebraic Pinsker
      and Fannes inequalities, M-ary dissociation, cycle-telescoping zonotope,
      and general-M Regimes A/B/B'/C closure.
      -> Live in Sections 3-4 below (`TypeLikelihoodAndLift`).

  * Theorem C (Choice-Free Discrete Convex Rigidity & Zero-C_2 Reverse
      Minkowski; Sections 6-7):
      Establish step-concave fourth-moment closure, 64^r multi-axis peel-tree
      volume, LDL^T quantization ellipsoid bounds, general 0-symmetric convex
      rigidity, and unconditional zero-C_2 Reverse Minkowski bounds without
      real numbers, continuous volume, or theta functions.
      -> Live in Sections 6-7 below (`StepConcavePeelVolume`, `DiscreteConvexRigidity`).

  * Theorem D (Barnes-Wall Ambient Barrier & Blind Sublattice Peeling;
      Section 8):
      Certify the 16-dimensional Barnes-Wall minimal norm 8, sublattice coset
      partition & pigeonhole, and determinant-free parity-mesh cancellation.
      -> Live in Section 8 below (`DiscreteConvexRigidity`, `BarnesWallMinimalNorm`, `SublatticePeeling`).
-/

/-!
================================================================================
  SECTION 1 & SECTION 2: ARITHMETIC PRIMITIVES, COMPRESSION, SYMMETRY-CENTER,
  STIRLING CONCENTRATION, & FOURIER-FREE KELLEY-MEKA PHYSICAL POSITIVITY
  (Monograph `sec01_intro_and_main_results`, `sec02_compression_and_l2p_walls`)
================================================================================
-/

-- §2.1 Pure-(N, Z) Cauchy-Schwarz, Power-Mean (Holder), & Faulhaber Sums
-- [End-to-End] Lemma `lem:pure-n-holder` (cleared power-mean & list Cauchy-Schwarz)
abbrev sec02_pure_n_holder := @DiscreteConvexRigidity.nat_holder_pow_mean
abbrev sec02_list_cauchy_schwarz := @FinitaryPrimitives.a1_lemma3B2_list_cs
-- [End-to-End] Exact integer Faulhaber power sums (degrees 1-4; also used in §6 Thm P4)
abbrev sec02_faulhaber_deg1 := @DiscreteConvexRigidity.sum_pow1_mul2
abbrev sec02_faulhaber_deg2 := @DiscreteConvexRigidity.sum_pow2_mul6
abbrev sec02_faulhaber_deg3 := @DiscreteConvexRigidity.sum_pow3_mul4
abbrev sec02_faulhaber_deg4 := @DiscreteConvexRigidity.sum_pow4_mul30

-- §2.2 Symmetry-Center Zero-Wrap Theorem (`thm:symmetry-center`)
-- [Core Kernel] Quarter-arc Freiman-2, exact no-wrap rounding, quotient preservation, width < 3/2
abbrev sec02_symcenter_quarter_arc := @SymmetryCenterZeroWrap.a3_thm6_quarter_arc_freiman2
abbrev sec02_symcenter_nowrap_round := @SymmetryCenterZeroWrap.a3_thm6_nowrap_exact_round
abbrev sec02_symcenter_freiman_k_quot := @FreimanQuotientLift.thm6b_freiman_k_quotient_preservation
abbrev sec02_symcenter_zero_wrap_cut := @ZeroWrapAndReductionCore.b2_1_zero_wrap_cut_and_c2_witness

-- §2.3 Pure-N 2-Associated Stirling Concentration & Asymmetric Croot-Sisask
-- [End-to-End] Lemma `lem:stirling-conc` (2-associated Stirling weight concentration)
abbrev sec02_stirling_concentration := @DiscreteConvexRigidity.thm_csq_stirling_concentration
-- [Core Kernel] Theorem `thm:csq` (M_{2p} doubling cascade & Sanders positivity finish)
abbrev sec02_m2p_doubling_cascade := @DiscreteConvexRigidity.thm_m2p_doubling_cascade
abbrev sec02_csq_sanders_positivity := @DiscreteConvexRigidity.thm_csq_sanders_core_positivity

-- §2.4 Fourier-Free Kelley-Meka Physical Positivity for All m >= 1 (`thm:km-pos`)
-- [End-to-End] Parts (i)-(iii): shift-factorization, all-m positivity (odd & even), cross-CS, unbalancing
abbrev sec02_km_shift_factorization := @TypeLikelihoodAndLift.thm_a3_pos0_shift_factorization
abbrev sec02_km_positivity_all_m := @TypeLikelihoodAndLift.thm_a3_pos1_physical_positivity_all_m
abbrev sec02_km_cross_moment_cs := @TypeLikelihoodAndLift.thm_a3_pos2_cross_moment_cs
abbrev sec02_km_binomial_unbalancing := @TypeLikelihoodAndLift.thm_a3_pos3_binomial_unbalancing
-- [Core Kernel] Parts (iv)-(v) & Theorem `thm:k2-wall`: sifting pigeonhole, 2k rounds, p=3 flat branch, 3T_0 annihilation
abbrev sec02_km_sifting_pigeonhole := @TypeLikelihoodAndLift.thm_a3_sifting_surplus_pigeonhole
abbrev sec02_km_2k_round_termination := @TypeLikelihoodAndLift.thm_a3_density_increment_2k_rounds
abbrev sec02_km_flat_branch_p3 := @TypeLikelihoodAndLift.thm_a3_flat_branch_constant_p3
abbrev sec02_wcube_3t0_annihilation := @TypeLikelihoodAndLift.thm_a3_wcube_3t0_annihilation

/-!
================================================================================
  SECTION 3: RATIONAL TYPE-LIKELIHOOD CALCULUS Psi_N, 2 X_1 OBSTRUCTION,
  HARMONIC THRESHOLDS, PURE-Q FANNES CONTINUITY, & FINITE-STEP tau-DESCENT
  (Monograph `sec03_rational_psi_descent`)
================================================================================
-/

-- §3.1 Exact Pure-N Multinomial Potential Phi_N (`thm:phi-core`) & Refutations (`ex:w-ind-fib`)
-- [Core Kernel] Integrality, chain rule, data-processing divisibility, Robin-Hood step, Phi_N <= Psi_N
abbrev sec03_phi_integrality := @TypeLikelihoodAndLift.thm_prodFact_dvd_fact_sum
abbrev sec03_phi_chain_rule := @TypeLikelihoodAndLift.thm_phi_chain_rule
abbrev sec03_phi_data_processing := @TypeLikelihoodAndLift.thm_phi_data_processing_div
abbrev sec03_phi_robin_hood := @TypeLikelihoodAndLift.thm_phi_robin_hood_step
abbrev sec03_phi_upper_psi := @TypeLikelihoodAndLift.thm_phi_upper_psi
-- [End-to-End] Exact axiom-free counterexamples W-IND and W-FIB (`ex:w-ind-fib`)
abbrev sec03_counterexample_wind := @TypeLikelihoodAndLift.thm_phi_counterexample_wind
abbrev sec03_counterexample_wfib := @TypeLikelihoodAndLift.thm_phi_counterexample_wfib

-- §3.2 Transfer-Induction Pure-N AM-GM (`lem:psi-amgm`) & Psi_N Calculus (`thm:psi-calculus`)
-- [End-to-End] Unweighted & weighted AM-GM on arbitrary finite lists
abbrev sec03_psi_amgm_unweighted := @TypeLikelihoodAndLift.thm_psi_amgm_nat
abbrev sec03_psi_amgm_weighted := @TypeLikelihoodAndLift.thm_psi_amgm_weighted_nat
-- [End-to-End] Parts (1)-(3) on count tables: homogeneity, chain rule, independence, subadditivity
abbrev sec03_psi_homogeneity := @TypeLikelihoodAndLift.thm_psi_homogeneity
abbrev sec03_psi_chain_rule := @TypeLikelihoodAndLift.thm_psi_chain_rule
abbrev sec03_psi_independence := @TypeLikelihoodAndLift.thm_psi_independence_eq
abbrev sec03_psi_subadditivity := @TypeLikelihoodAndLift.thm_psi_subadditivity
-- [Core Kernel] Parts (4)-(6): SSA/Shearer, Ruzsa triangle/sum-diff, GGMT fibring & dilation-by-2
abbrev sec03_psi_ssa_shearer := @TypeLikelihoodAndLift.thm_psi_ssa_and_shearer
abbrev sec03_psi_ruzsa_sumdiff := @TypeLikelihoodAndLift.thm_psi_ruzsa_triangle_and_sumdiff
abbrev sec03_psi_ggmt_fibring := @TypeLikelihoodAndLift.thm_psi_ggmt_fibring_and_dilation2

-- §3.3 Torsion-Free 2 X_1 Obstruction Separating Z from F_2^n (`thm:z-obs`)
-- [End-to-End] Linear relation + Z-injectivity + exact Omega_2^Psi identity + Unif({0,1}) witness = 64 > 1
abbrev sec03_z_obstruction_identity := @TypeLikelihoodAndLift.thm_psi_z_obstruction_identity

-- §3.4 Harmonic Threshold L(n) (`lem:harmonic`), Pure-N Bernoulli, Pure-Q Fannes (`lem:alg-fannes`), & tau-Descent (`prop:w2a`)
-- [End-to-End] Strict 1/n step, dyadic grouping L(n) < bitlen(n), bitlen zero-step counterexample
abbrev sec03_harmonic_strict_step := @TypeLikelihoodAndLift.thm_w3_harmonic_strict_step
abbrev sec03_harmonic_lt_bitlen := @TypeLikelihoodAndLift.thm_w3_harmonic_lt_bitlen
abbrev sec03_bitlen_zero_step_witness := @TypeLikelihoodAndLift.thm_w3_bitlen_zero_step_witness
-- [End-to-End] Elementary pure-N Bernoulli bounds (1+1/b)^b < 3, (b+a)^b < 3^a b^b, 2(n-1)^n < n^n
abbrev sec03_bernoulli_pow_lt_3 := @TypeLikelihoodAndLift.thm_w3_bernoulli_pow_lt_three
abbrev sec03_bernoulli_general_ab := @TypeLikelihoodAndLift.thm_w3_bernoulli_general_ab
abbrev sec03_bernoulli_bit_step := @TypeLikelihoodAndLift.thm_w2_bernoulli_bit_step
-- [End-to-End] Pure-Q Algebraic Fannes Continuity for Psi_M (exact atom + global S-atom ratio bound, no 4^d loss)
abbrev sec03_fannes_pure_q := @TypeLikelihoodAndLift.thm_w3_fannes_pure_q
-- [Core Kernel] Finite-step tau-descent kappa cancellation & 3x-tightening (Raghavan 2026 / Yip)
abbrev sec03_tau_kappa_cancellation := @TypeLikelihoodAndLift.thm_w3_tau_kappa_cancellation
abbrev sec03_tau_descent_tight_3x := @TypeLikelihoodAndLift.thm_w2_tau_descent_tight_3x

/-!
================================================================================
  SECTION 4 (THEOREM B): ALGEBRAIC PINSKER, BERNOULLI FLATNESS, M-ARY UNIVERSAL
  FREIMAN-H LIFT, CYCLE-TELESCOPING ZONOTOPE, & GENERAL-M REGIMES A/B/B'/C
  (Monograph `sec04_flatness_mary_lift`)
================================================================================
-/

-- §4.1 4-Line Pure-Q Algebraic Pinsker Inequality (`lem:alg-pinsker`)
-- [End-to-End] Factorization identity, cleared S_+ Cauchy-Schwarz, & full list-level Pinsker inequality
abbrev sec04_pinsker_factorization := @TypeLikelihoodAndLift.thm_w3_pinsker_algebraic_identity
abbrev sec04_pinsker_cauchy_schwarz := @TypeLikelihoodAndLift.thm_w3_pinsker_cauchy_schwarz_step
abbrev sec04_pinsker_pure_q := @TypeLikelihoodAndLift.thm_w3_pinsker_pure_q
abbrev sec04_pinsker_sos_kernel := @TypeLikelihoodAndLift.thm_w2_sos_rational_pinsker_kernel

-- §4.2 Bernoulli Flatness (`lem:bern-flatness`) & Linear-r M-ary Growth (`prop:w2b`)
-- [End-to-End] Part (1): M'^a * b^b <= (4 M')^b * a^a
abbrev sec04_bernoulli_flatness := @TypeLikelihoodAndLift.thm_w3_bernoulli_flatness_ineq
-- [Core Kernel] Minus-sign flatness convolution, pointwise overlap transfer, universal k >= 1 linear-rank ledger
abbrev sec04_minus_sign_entropy := @TypeLikelihoodAndLift.thm_w2_minus_sign_entropy_bound
abbrev sec04_pointwise_overlap_transfer := @TypeLikelihoodAndLift.thm_w2_amgm_pointwise_entropy_transfer
abbrev sec04_linear_rank_ledger := @TypeLikelihoodAndLift.thm_w2_ledger_k_ge_1

-- §4.3 Binary Dissociation Wall (`prop:binary-wall`) & M-ary Universal Freiman-H Lift (`thm:m-ufl`)
-- [Core Kernel] Binary box lower bound, augmentation rank fix, M-ary cardinality/contradiction/weight budget
abbrev sec04_binary_box_wall := @TypeLikelihoodAndLift.thm_w2_binary_box_lower_bound
abbrev sec04_augmentation_rank_fix := @TypeLikelihoodAndLift.thm_w3_augmentation_rank_fix
abbrev sec04_mary_dissociated_card := @TypeLikelihoodAndLift.thm_w2_mary_dissociated_card_bound
abbrev sec04_mary_maximal_contradiction := @TypeLikelihoodAndLift.thm_w2_mary_maximal_functional_contradiction
abbrev sec04_mary_weight_budget := @TypeLikelihoodAndLift.thm_w2_mary_weight_budget
abbrev sec04_linear_rank_geometry_closure := @TypeLikelihoodAndLift.thm_mary_lift_klogk_closure

-- §4.4 Cycle-Telescoping Zonotope (`thm:cycle-zonotope`), General-M Regimes A/B/B'/C (`thm:w1-regimes`), & No-Short-Projection (`thm:no-short-proj`)
-- [End-to-End] Constructive list pigeonhole, 7-line cycle-telescoping zonotope, and index bound Lambda = Lambda_T + 2Y
abbrev sec04_cycle_pigeonhole := @TypeLikelihoodAndLift.thm_w1_cycle_telescoping_pigeonhole
abbrev sec04_cycle_telescoping_zonotope := @TypeLikelihoodAndLift.thm_w1_cycle_telescoping_zonotope
abbrev sec04_index_bound_two_y := @TypeLikelihoodAndLift.thm_w1_index_bound_two_y
-- [End-to-End / Core Kernel] Cramer 3^{d'} parallelotope, general M >= 2 Regimes A/B/B'/C, Petridis iteration, B* = {0}
abbrev sec04_cramer_3pow_d := @TypeLikelihoodAndLift.thm_w1_cramer_3pow_d_bound
abbrev sec04_regime_ab_general_M := @TypeLikelihoodAndLift.thm_w1_regime_ab_6pow_r
abbrev sec04_min_ratio_pigeonhole := @TypeLikelihoodAndLift.thm_w1_min_ratio_pigeonhole
abbrev sec04_petridis_plunnecke := @TypeLikelihoodAndLift.thm_w1_petridis_plunnecke_iteration
abbrev sec04_regime_bprime_general_M := @TypeLikelihoodAndLift.thm_w1_regime_bprime_cleared_diameter
abbrev sec04_regime_c_general_M := @TypeLikelihoodAndLift.thm_w1_regime_c_dense_transfer
abbrev sec04_no_short_projection := @TypeLikelihoodAndLift.thm_w1_no_short_projection
abbrev sec04_base_ladder_lower_bound := @TypeLikelihoodAndLift.thm_w1_base_ladder_lower_bound

/-!
================================================================================
  SECTION 5 (THEOREM A): PURE-Q RATIONAL-BRACKET FINITE DFT, M-ARY BOHR-TO-CCP
  CLOSURE, & LINEAR DIMENSION d_Z <= 2000 k
  (Monograph `sec05_rational_bohr_closure` & `appB_rational_trig_engine`)
================================================================================
-/

-- §5.1 Exact Rational Trigonometric Polynomials & Dyadic varpi Bisection (`thm:r2-dft`)
-- [End-to-End] Degree-exact cos/sin addition laws, geometric tail decay, alternating sandwich, varpi bisection
abbrev sec05_cos_addition_exact := @RationalDFTBohrPFRZ.thm_r2_cos_addition_degree_exact
abbrev sec05_sin_addition_exact := @RationalDFTBohrPFRZ.thm_r2_sin_addition_degree_exact
abbrev sec05_taylor_tail_decay := @RationalDFTBohrPFRZ.thm_r2_taylor_tail_geometric_decay
abbrev sec05_varpi_endpoint_signs := @RationalDFTBohrPFRZ.thm_r2_varpi_endpoint_signs
abbrev sec05_dyadic_bisection_inv := @RationalDFTBohrPFRZ.thm_r2_dyadic_bisection_invariant
abbrev sec05_bohr_cosine_sandwich := @RationalDFTBohrPFRZ.thm_r2_bohr_cosine_sandwich_6_22
abbrev sec05_shift_orthogonality := @RationalDFTBohrPFRZ.thm_r2_shift_division_orthogonality
abbrev sec05_convolution_norm_bracket := @RationalDFTBohrPFRZ.thm_r2_convolution_norm_bracket
abbrev sec05_parseval_plancherel := @RationalDFTBohrPFRZ.thm_r2_parseval_plancherel_bracket

-- §5.2 Rational Bohr Sets, M-ary Phase-Map Lift, Zero-Loss Z-Lift, & Linear Dimension (`thm:r2-closure`)
-- [Core Kernel] Bohr properties, LSpec containment, Plancherel upper bound, M-ary rank, Sanders bijection, d_Z <= 2000k
abbrev sec05_prop3_lspec_bohr := @RationalDFTBohrPFRZ.thm_r2_prop3_lspec_bohr_containment
abbrev sec05_prop4_plancherel_bohr := @RationalDFTBohrPFRZ.thm_r2_prop4_plancherel_bohr_upper
abbrev sec05_param_mary_chang := @RationalDFTBohrPFRZ.thm_r2_param_mary_chang_closure
abbrev sec05_ruzsa_phase_map := @RationalDFTBohrPFRZ.thm_r2_ruzsa_phase_map_freiman_h_and_inj
abbrev sec05_sanders_modp_bijection := @RationalDFTBohrPFRZ.thm_r2_sanders_modp_bijection
abbrev sec05_zero_loss_z_lift := @RationalDFTBohrPFRZ.thm_r2_zero_loss_z_lift_bijection
abbrev sec05_linear_dimension_2000k := @RationalDFTBohrPFRZ.thm_r2_linear_dimension_d_z_le_2000k
abbrev sec05_witness_bohr_dim_exceed_1 := @RationalDFTBohrPFRZ.thm_r2_witness_bohr_dim_exceed_1
abbrev sec05_bohr_dim_exceed_refutation := @RationalDFTBohrPFRZ.thm_r2_bohr_dim_exceed_general_refutation
abbrev sec05_grand_theorem_a_assembly := @RationalDFTBohrPFRZ.thm_r2_grand_theorem_i_assembly

/-!
================================================================================
  SECTION 6 (THEOREM C, PART I): DISCRETE CONVEX RIGIDITY — BRUNN-MINKOWSKI,
  FACTOR-2 BANDS, RATIONAL PADE, STEP-CONCAVE 4TH MOMENT, 64^r PEEL-TREE, &
  UNCONDITIONAL 0-SYMMETRIC ELLIPSOID CLOSURE
  (Monograph `sec06_discrete_convex_rigidity`)
================================================================================
-/

-- §6.1 Sharp Pure-Z Discrete Brunn-Minkowski (`thm:bm1`) & Factor-2 Band Decomposition (`thm:res1-bands`)
-- [Core Kernel] Coordinate-shrinkage (2m-1)^d and 3^d injections, LC floor, r=2 near-concavity
abbrev sec06_bm1_2m_minus_1_pow_d := @DiscreteConvexRigidity.thm_bm1_sharp_2m_minus_1_pow_d
abbrev sec06_bm1_3_pow_d := @DiscreteConvexRigidity.thm_bm1_sharp_3_pow_d
abbrev sec06_bm1_lc_floor := @DiscreteConvexRigidity.thm_bm1_sharp_lc_floor
abbrev sec06_bm1_r2_near_concavity := @DiscreteConvexRigidity.thm_bm1_r2_near_concavity
-- [End-to-End] Tail-band Chebyshev-Khintchine bound N * S2 <= 8 * S1^2 (`thm:res1-bands`(2))
abbrev sec06_res1_tail_band_khintchine := @DiscreteConvexRigidity.thm_res1_factor2_tail_band_khintchine

-- §6.2 Rational Pade Convexity (`thm:p1-pade`), Discrete Kurtosis Floor (`thm:p2-cthin`), & Step-Concave 4th Moment (`thm:p4`)
-- [Core Kernel] Pade scalar convexity polynomial & list-level discrete kurtosis floor
abbrev sec06_p1_pade_convexity := @DiscreteConvexRigidity.thm_p1_pade_convexity_nonneg
abbrev sec06_p2_discrete_kurtosis := @DiscreteConvexRigidity.thm_p2_discrete_kurtosis_floor
-- [End-to-End] Flagship Universal Pure-Q Step-Concave Fourth-Moment Closure (`thm:p4`)
abbrev sec06_p4_step_concave_fourth_moment := @DiscreteConvexRigidity.thm_p4_step_concave_fourth_moment

-- §6.3 Multi-Axis Peel-Tree 64^r Volume (`thm:p1-peel`) & General 0-Symmetric Convex Closure (`thm:g1`, `thm:g2b`)
-- [End-to-End] 1D step-concave variance N * sigma2 <= 2 * mu^2 + N * mu
abbrev sec06_u1_step_concave_variance := @StepConcavePeelVolume.thm_u1_step_concave_s0_s2_le_2_s1_sq
-- [Core Kernel] 64^r leaf-weighted volume, triangular LDL^T quantization injectivity, 36^{2r} & (72 r^2)^{2r} closure
abbrev sec06_u1_sigma_64r_closure := @StepConcavePeelVolume.thm_u1_sigma_64r_closure
abbrev sec06_p1_peel_tree_64r := @DiscreteConvexRigidity.thm_p1_peel_tree_64r_volume
abbrev sec06_g1_triangular_encode_inj := @DiscreteConvexRigidity.thm_g1_triangular_encode_injective
abbrev sec06_g1_36_pow_2r_closure := @DiscreteConvexRigidity.thm_g1_36_pow_2r_closure
abbrev sec06_g2b_psd_monotone_id := @DiscreteConvexRigidity.thm_g2b_psd_inverse_monotone_id
abbrev sec06_g2b_level2_closure := @DiscreteConvexRigidity.thm_g2b_level2_closure

/-!
================================================================================
  SECTION 7 (THEOREM C, PART II): UNCONDITIONAL ZERO-C_2 REVERSE MINKOWSKI
  (Monograph `sec07_zero_c2_rev_minkowski`)
================================================================================
-/

-- §7.1 Shifted-Sum Floor Kernels (`thm:shifted-sum`), Dual-HKZ Power Cancellation (`lem:dhkz-pure-q`),
--      HN Product Bound (`thm:rm1`), & Zero-C_2 35/47 Spread Certificates (`thm:rm2`)
-- [Core Kernel] Exact algebraic/combinatorial/certificate kernels; r-dim lattice & HN assembly in Monograph
abbrev sec07_shifted_sum_floor_bounds := @DiscreteConvexRigidity.thm_revmink_thmA_shifted_floor_bounds
abbrev sec07_dhkz_power_cancel := @DiscreteConvexRigidity.thm_revmink_dhkz_power_cancel
abbrev sec07_rm1_hn_product_bound := @DiscreteConvexRigidity.thm_revmink_thm1_hn_product_bound
abbrev sec07_rm2_norm_triangle := @DiscreteConvexRigidity.thm_revmink_thm2_norm_triangle
abbrev sec07_rm2_binomial_cancel := @DiscreteConvexRigidity.thm_revmink_thm2_binomial_cancel
abbrev sec07_rm2_b76_b2_certificates := @DiscreteConvexRigidity.thm_revmink_thm2_b76_and_b2_certificates
abbrev sec07_rm2_zero_c2_35_47_closure := @DiscreteConvexRigidity.thm_revmink_thm2_zero_c2_35_47_closure

/-!
================================================================================
  SECTION 8 (THEOREM D): BARNES-WALL AMBIENT BARRIER, SUBLATTICE COSET
  PARTITION & PIGEONHOLE, & DETERMINANT-FREE PARITY-MESH CANCELLATION
  (Monograph `sec08_barnes_wall_peel`)
================================================================================
-/

-- §8.1 Barnes-Wall BW_16 Minimal-Norm Shell (`thm:bw16-hull` input)
-- [End-to-End] Every nonzero vector in BW_16 (via RM(1,4) parity + sum = 0 mod 4) has squared norm >= 8
abbrev sec08_bw16_minimal_norm_8 := @BarnesWallMinimalNorm.bw16_rm14_minimal_norm_8

-- §8.2 Sublattice Coset Partition & Max-Coset Pigeonhole (`thm:sq3` Branch I)
-- [End-to-End] Exact list-of-vectors coset partition identity & pigeonhole bound
abbrev sec08_sublattice_coset_partition := @DiscreteConvexRigidity.thm_sublattice_coset_partition_id
abbrev sec08_sublattice_max_pigeonhole := @DiscreteConvexRigidity.thm_sublattice_max_coset_pigeonhole
abbrev sec08_d1b_coset_count_bound := @SublatticePeeling.thm_d1b_coset_count_bound

-- §8.3 Determinant-Free Parity-Mesh Cancellation (`lem:parity-mesh-lift` & `thm:sq3` Branch II)
-- [Core Kernel] Discrete Rogers-Shephard (2t)^d dilate & u^d parity-mesh cancellation
abbrev sec08_parity_mesh_det_free := @DiscreteConvexRigidity.thm_parity_mesh_bsharp_det_free_bound
abbrev sec08_d2c_rogers_shephard_parity := @SublatticePeeling.thm_d2c_l80_dilate_and_parity_mesh

end MonographReadingOrderIndex

/-!
================================================================================
  LIVE MACHINE-CHECKED AXIOM AUDIT (ALL CAPSTONE THEOREMS, SECTIONS 1-8)
  Audited via `#print axioms` (zero Mathlib, zero choice, zero sorry, zero native evaluation).
================================================================================
-/

-- Sections 1-2
#print axioms DiscreteConvexRigidity.nat_holder_pow_mean
#print axioms FinitaryPrimitives.a1_lemma3B2_list_cs
#print axioms DiscreteConvexRigidity.sum_pow1_mul2
#print axioms DiscreteConvexRigidity.sum_pow2_mul6
#print axioms DiscreteConvexRigidity.sum_pow3_mul4
#print axioms DiscreteConvexRigidity.sum_pow4_mul30
#print axioms SymmetryCenterZeroWrap.a3_thm6_quarter_arc_freiman2
#print axioms SymmetryCenterZeroWrap.a3_thm6_nowrap_exact_round
#print axioms FreimanQuotientLift.thm6b_freiman_k_quotient_preservation
#print axioms ZeroWrapAndReductionCore.b2_1_zero_wrap_cut_and_c2_witness
#print axioms DiscreteConvexRigidity.thm_csq_stirling_concentration
#print axioms DiscreteConvexRigidity.thm_m2p_doubling_cascade
#print axioms DiscreteConvexRigidity.thm_csq_sanders_core_positivity
#print axioms TypeLikelihoodAndLift.thm_a3_pos0_shift_factorization
#print axioms TypeLikelihoodAndLift.thm_a3_pos1_physical_positivity_all_m
#print axioms TypeLikelihoodAndLift.thm_a3_pos2_cross_moment_cs
#print axioms TypeLikelihoodAndLift.thm_a3_pos3_binomial_unbalancing
#print axioms TypeLikelihoodAndLift.thm_a3_sifting_surplus_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_a3_density_increment_2k_rounds
#print axioms TypeLikelihoodAndLift.thm_a3_flat_branch_constant_p3
#print axioms TypeLikelihoodAndLift.thm_a3_wcube_3t0_annihilation

-- Section 3
#print axioms TypeLikelihoodAndLift.thm_prodFact_dvd_fact_sum
#print axioms TypeLikelihoodAndLift.thm_phi_chain_rule
#print axioms TypeLikelihoodAndLift.thm_phi_data_processing_div
#print axioms TypeLikelihoodAndLift.thm_phi_robin_hood_step
#print axioms TypeLikelihoodAndLift.thm_phi_upper_psi
#print axioms TypeLikelihoodAndLift.thm_phi_counterexample_wind
#print axioms TypeLikelihoodAndLift.thm_phi_counterexample_wfib
#print axioms TypeLikelihoodAndLift.thm_psi_amgm_nat
#print axioms TypeLikelihoodAndLift.thm_psi_amgm_weighted_nat
#print axioms TypeLikelihoodAndLift.thm_psi_homogeneity
#print axioms TypeLikelihoodAndLift.thm_psi_chain_rule
#print axioms TypeLikelihoodAndLift.thm_psi_independence_eq
#print axioms TypeLikelihoodAndLift.thm_psi_subadditivity
#print axioms TypeLikelihoodAndLift.thm_psi_ssa_and_shearer
#print axioms TypeLikelihoodAndLift.thm_psi_ruzsa_triangle_and_sumdiff
#print axioms TypeLikelihoodAndLift.thm_psi_ggmt_fibring_and_dilation2
#print axioms TypeLikelihoodAndLift.thm_psi_z_obstruction_identity
#print axioms TypeLikelihoodAndLift.thm_w3_harmonic_strict_step
#print axioms TypeLikelihoodAndLift.thm_w3_harmonic_lt_bitlen
#print axioms TypeLikelihoodAndLift.thm_w3_bitlen_zero_step_witness
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_pow_lt_three
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_general_ab
#print axioms TypeLikelihoodAndLift.thm_w2_bernoulli_bit_step
#print axioms TypeLikelihoodAndLift.thm_w3_fannes_pure_q
#print axioms TypeLikelihoodAndLift.thm_w3_tau_kappa_cancellation
#print axioms TypeLikelihoodAndLift.thm_w2_tau_descent_tight_3x

-- Section 4 (Theorem B)
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_algebraic_identity
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_cauchy_schwarz_step
#print axioms TypeLikelihoodAndLift.thm_w3_pinsker_pure_q
#print axioms TypeLikelihoodAndLift.thm_w2_sos_rational_pinsker_kernel
#print axioms TypeLikelihoodAndLift.thm_w3_bernoulli_flatness_ineq
#print axioms TypeLikelihoodAndLift.thm_w2_minus_sign_entropy_bound
#print axioms TypeLikelihoodAndLift.thm_w2_amgm_pointwise_entropy_transfer
#print axioms TypeLikelihoodAndLift.thm_w2_ledger_k_ge_1
#print axioms TypeLikelihoodAndLift.thm_w2_binary_box_lower_bound
#print axioms TypeLikelihoodAndLift.thm_w3_augmentation_rank_fix
#print axioms TypeLikelihoodAndLift.thm_w2_mary_dissociated_card_bound
#print axioms TypeLikelihoodAndLift.thm_w2_mary_maximal_functional_contradiction
#print axioms TypeLikelihoodAndLift.thm_w2_mary_weight_budget
#print axioms TypeLikelihoodAndLift.thm_mary_lift_klogk_closure
#print axioms TypeLikelihoodAndLift.thm_w1_cycle_telescoping_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_w1_cycle_telescoping_zonotope
#print axioms TypeLikelihoodAndLift.thm_w1_index_bound_two_y
#print axioms TypeLikelihoodAndLift.thm_w1_cramer_3pow_d_bound
#print axioms TypeLikelihoodAndLift.thm_w1_regime_ab_6pow_r
#print axioms TypeLikelihoodAndLift.thm_w1_min_ratio_pigeonhole
#print axioms TypeLikelihoodAndLift.thm_w1_petridis_plunnecke_iteration
#print axioms TypeLikelihoodAndLift.thm_w1_regime_bprime_cleared_diameter
#print axioms TypeLikelihoodAndLift.thm_w1_regime_c_dense_transfer
#print axioms TypeLikelihoodAndLift.thm_w1_no_short_projection
#print axioms TypeLikelihoodAndLift.thm_w1_base_ladder_lower_bound

-- Section 5 (Theorem A)
#print axioms RationalDFTBohrPFRZ.thm_r2_cos_addition_degree_exact
#print axioms RationalDFTBohrPFRZ.thm_r2_sin_addition_degree_exact
#print axioms RationalDFTBohrPFRZ.thm_r2_taylor_tail_geometric_decay
#print axioms RationalDFTBohrPFRZ.thm_r2_varpi_endpoint_signs
#print axioms RationalDFTBohrPFRZ.thm_r2_dyadic_bisection_invariant
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_cosine_sandwich_6_22
#print axioms RationalDFTBohrPFRZ.thm_r2_shift_division_orthogonality
#print axioms RationalDFTBohrPFRZ.thm_r2_convolution_norm_bracket
#print axioms RationalDFTBohrPFRZ.thm_r2_parseval_plancherel_bracket
#print axioms RationalDFTBohrPFRZ.thm_r2_prop3_lspec_bohr_containment
#print axioms RationalDFTBohrPFRZ.thm_r2_prop4_plancherel_bohr_upper
#print axioms RationalDFTBohrPFRZ.thm_r2_param_mary_chang_closure
#print axioms RationalDFTBohrPFRZ.thm_r2_ruzsa_phase_map_freiman_h_and_inj
#print axioms RationalDFTBohrPFRZ.thm_r2_sanders_modp_bijection
#print axioms RationalDFTBohrPFRZ.thm_r2_zero_loss_z_lift_bijection
#print axioms RationalDFTBohrPFRZ.thm_r2_linear_dimension_d_z_le_2000k
#print axioms RationalDFTBohrPFRZ.thm_r2_witness_bohr_dim_exceed_1
#print axioms RationalDFTBohrPFRZ.thm_r2_bohr_dim_exceed_general_refutation
#print axioms RationalDFTBohrPFRZ.thm_r2_grand_theorem_i_assembly

-- Section 6 (Theorem C, Part I)
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_2m_minus_1_pow_d
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_3_pow_d
#print axioms DiscreteConvexRigidity.thm_bm1_sharp_lc_floor
#print axioms DiscreteConvexRigidity.thm_bm1_r2_near_concavity
#print axioms DiscreteConvexRigidity.thm_res1_factor2_tail_band_khintchine
#print axioms DiscreteConvexRigidity.thm_p1_pade_convexity_nonneg
#print axioms DiscreteConvexRigidity.thm_p2_discrete_kurtosis_floor
#print axioms DiscreteConvexRigidity.thm_p4_step_concave_fourth_moment
#print axioms StepConcavePeelVolume.thm_u1_step_concave_s0_s2_le_2_s1_sq
#print axioms StepConcavePeelVolume.thm_u1_sigma_64r_closure
#print axioms DiscreteConvexRigidity.thm_p1_peel_tree_64r_volume
#print axioms DiscreteConvexRigidity.thm_g1_triangular_encode_injective
#print axioms DiscreteConvexRigidity.thm_g1_36_pow_2r_closure
#print axioms DiscreteConvexRigidity.thm_g2b_psd_inverse_monotone_id
#print axioms DiscreteConvexRigidity.thm_g2b_level2_closure

-- Section 7 (Theorem C, Part II)
#print axioms DiscreteConvexRigidity.thm_revmink_thmA_shifted_floor_bounds
#print axioms DiscreteConvexRigidity.thm_revmink_dhkz_power_cancel
#print axioms DiscreteConvexRigidity.thm_revmink_thm1_hn_product_bound
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_norm_triangle
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_binomial_cancel
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_b76_and_b2_certificates
#print axioms DiscreteConvexRigidity.thm_revmink_thm2_zero_c2_35_47_closure

-- Section 8 (Theorem D)
#print axioms BarnesWallMinimalNorm.bw16_rm14_minimal_norm_8
#print axioms DiscreteConvexRigidity.thm_sublattice_coset_partition_id
#print axioms DiscreteConvexRigidity.thm_sublattice_max_coset_pigeonhole
#print axioms SublatticePeeling.thm_d1b_coset_count_bound
#print axioms DiscreteConvexRigidity.thm_parity_mesh_bsharp_det_free_bound
#print axioms SublatticePeeling.thm_d2c_l80_dilate_and_parity_mesh
