-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements
import DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZCore
import DiscreteMath.ExceptionalAlgebra.AlbertJordan
import DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal
import DiscreteMath.ExceptionalAlgebra.IntRingNormalizer

namespace DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZ

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm
open DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal
open DiscreteMath.ExceptionalAlgebra.AlbertStatements
open DiscreteMath.ExceptionalAlgebra.AlbertJordan
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordan
open DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements
open DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZCore

theorem fts_ext {V : Type} {v w : FTS V}
    (ha : v.a = w.a) (hA : v.A = w.A) (hB : v.B = w.B) (hb : v.b = w.b) : v = w := by
  cases v
  cases w
  dsimp at ha hA hB hb
  subst ha
  subst hA
  subst hB
  subst hb
  rfl

theorem fts_swap_swap {V : Type} (v : FTS V) : FTS.swap (FTS.swap v) = v := by
  cases v
  rfl

theorem mod_add_left_comm {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x y z : V) :
    S.add x (S.add y z) = S.add y (S.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

theorem mod_rev3 {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x y z : V) :
    S.add x (S.add y z) = S.add z (S.add y x) := by
  rw [M.add_comm y z, mod_add_left_comm M, M.add_comm x y]

theorem mod_neg_neg {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x : V) :
    S.smul (-1) (S.smul (-1) x) = x := by
  rw [← M.smul_mul]
  exact M.smul_one x

theorem cubic_dual_pair_theory : CubicDualPairTheoryStatement :=
  ⟨albert_cubic_module_laws, fun _ S L M =>
    ⟨cubic_dual_pair_id S,
     fun _ _ H => cubic_dual_pair_symm L H,
     fun _ _ _ _ H1 H2 => cubic_dual_pair_comp H1 H2,
     fun _ _ H x y => cubic_dual_pair_cross L M H x y⟩⟩

theorem e6z_generators_and_relations : E6ZGeneratorsAndRelationsStatement :=
  ⟨dual_perm12,
   dual_perm23,
   dual_perm123,
   dual_perm132,
   dual_diagSign12,
   dual_diagSign23,
   fun u =>
     ⟨dual_shear01 u, dual_shear10 u, dual_shear12 u,
      dual_shear21 u, dual_shear20 u, dual_shear02 u⟩,
   alb_triality_sim_N,
   dual_and_inv_spin8,
   fun u X =>
     ⟨mat_shear01_L u X, mat_shear01_R u X,
      mat_shear10_L u X, mat_shear10_R u X,
      mat_shear12_L u X, mat_shear12_R u X,
      mat_shear21_L u X, mat_shear21_R u X,
      mat_shear20_L u X, mat_shear20_R u X,
      mat_shear02_L u X, mat_shear02_R u X⟩,
   fun u v X =>
     ⟨albShear01_comp u v X, albShear10_comp u v X,
      albShear12_comp u v X, albShear21_comp u v X,
      albShear20_comp u v X, albShear02_comp u v X,
      albShear_comm_01_12 u v X, albShear_comm_12_20 u v X,
      albShear_comm_20_01 u v X⟩⟩

section AbstractE7

variable {V : Type} {S : CubicNormData V}

theorem weyl_weyl_eq_neg (v : FTS V) : FTS.weyl S (FTS.weyl S v) = ftsNeg S v := by
  apply fts_ext
  · dsimp only [FTS.weyl, ftsNeg, ftsSmul]
    int_ring
  · rfl
  · rfl
  · dsimp only [FTS.weyl, ftsNeg, ftsSmul]
    int_ring

theorem ftsWeylInv_eq_neg_weyl (M : CubicModuleLaws S) (v : FTS V) :
    ftsWeylInv S v = ftsNeg S (FTS.weyl S v) := by
  apply fts_ext
  · dsimp only [ftsWeylInv, ftsNeg, ftsSmul, FTS.weyl]
    int_ring
  · rfl
  · dsimp only [ftsWeylInv, ftsNeg, ftsSmul, FTS.weyl]
    exact (mod_neg_neg M v.A).symm
  · dsimp only [ftsWeylInv, ftsNeg, ftsSmul, FTS.weyl]
    int_ring

theorem q_neg (L : CubicNormLaws S) (v : FTS V) : FTS.q S (ftsNeg S v) = FTS.q S v := by
  rw [← weyl_weyl_eq_neg, q_weyl L, q_weyl L]

theorem omega_neg (L : CubicNormLaws S) (v w : FTS V) :
    FTS.omega S (ftsNeg S v) (ftsNeg S w) = FTS.omega S v w := by
  rw [← weyl_weyl_eq_neg v, ← weyl_weyl_eq_neg w, omega_weyl L, omega_weyl L]

theorem q_weylInv (L : CubicNormLaws S) (M : CubicModuleLaws S) (v : FTS V) :
    FTS.q S (ftsWeylInv S v) = FTS.q S v := by
  rw [ftsWeylInv_eq_neg_weyl M, q_neg L, q_weyl L]

theorem omega_weylInv (L : CubicNormLaws S) (M : CubicModuleLaws S) (v w : FTS V) :
    FTS.omega S (ftsWeylInv S v) (ftsWeylInv S w) = FTS.omega S v w := by
  rw [ftsWeylInv_eq_neg_weyl M v, ftsWeylInv_eq_neg_weyl M w, omega_neg L, omega_weyl L]

theorem weyl_weylInv (M : CubicModuleLaws S) (v : FTS V) :
    FTS.weyl S (ftsWeylInv S v) = v := by
  apply fts_ext
  · dsimp only [FTS.weyl, ftsWeylInv]
    int_ring
  · rfl
  · dsimp only [FTS.weyl, ftsWeylInv]
    exact mod_neg_neg M v.B
  · rfl

theorem weylInv_weyl (M : CubicModuleLaws S) (v : FTS V) :
    ftsWeylInv S (FTS.weyl S v) = v := by
  apply fts_ext
  · rfl
  · dsimp only [FTS.weyl, ftsWeylInv]
    exact mod_neg_neg M v.A
  · rfl
  · dsimp only [FTS.weyl, ftsWeylInv]
    int_ring

theorem phi_add (L : CubicNormLaws S) (M : CubicModuleLaws S) (C D : V) (v : FTS V) :
    FTS.phi S (S.add C D) v = FTS.phi S C (FTS.phi S D v) := by
  obtain ⟨a, A, B, b⟩ := v
  apply fts_ext
  · dsimp only [FTS.phi]
    have hBC : S.T (S.cross B D) C = S.T B (S.cross C D) := by
      rw [L.T_cross, L.cross_comm D C]
    have hDC : S.T (S.sharp D) C = S.T C (S.sharp D) := L.T_comm _ _
    have hCD : S.T D (S.sharp C) = S.T (S.sharp C) D := L.T_comm _ _
    simp only [L.T_add, T_add_right L, L.T_smul, L.sharp_add, L.N_add, hBC, hDC, hCD]
    int_ring
  · dsimp only [FTS.phi]
    simp only [cross_add_right L, L.sharp_add, M.smul_add, L.cross_add, L.cross_smul,
      L.cross_comm D C, M.add_assoc]
    apply congrArg (S.add A)
    rw [mod_add_left_comm M (S.smul b (S.sharp D)) (S.cross B C),
      mod_add_left_comm M (S.cross B D) (S.cross B C)]
    apply congrArg (S.add (S.cross B C))
    apply congrArg (S.add (S.cross B D))
    exact mod_rev3 M (S.smul b (S.sharp C)) (S.smul b (S.cross C D)) (S.smul b (S.sharp D))
  · dsimp only [FTS.phi]
    rw [M.smul_add, M.add_comm (S.smul b C) (S.smul b D), ← M.add_assoc]
  · rfl

theorem psi_add (L : CubicNormLaws S) (M : CubicModuleLaws S) (C D : V) (v : FTS V) :
    FTS.psi S (S.add C D) v = FTS.psi S C (FTS.psi S D v) := by
  rw [psi_eq_swap_phi_swap, psi_eq_swap_phi_swap C, psi_eq_swap_phi_swap D,
    fts_swap_swap, phi_add L M]

theorem phi_zero (L : CubicNormLaws S) (M : CubicModuleLaws S) (C : V) (v : FTS V) :
    FTS.phi S (S.smul 0 C) v = v := by
  obtain ⟨a, A, B, b⟩ := v
  apply fts_ext
  · dsimp only [FTS.phi]
    rw [T_smul_right L, L.sharp_smul, T_smul_right L, L.N_smul]
    int_ring
  · dsimp only [FTS.phi]
    rw [cross_smul_right L, L.sharp_smul, ← M.smul_mul]
    have h0 : b * (0 * 0) = 0 := by int_ring
    rw [h0, mod_add_zero_right M, mod_add_zero_right M]
  · dsimp only [FTS.phi]
    rw [← M.smul_mul, Int.mul_zero, mod_add_zero_right M]
  · rfl

theorem phi_inv (L : CubicNormLaws S) (M : CubicModuleLaws S) (C : V) (v : FTS V) :
    FTS.phi S (S.smul (-1) C) (FTS.phi S C v) = v := by
  rw [← phi_add L M, mod_add_neg_left M, phi_zero L M]

theorem psi_inv (L : CubicNormLaws S) (M : CubicModuleLaws S) (C : V) (v : FTS V) :
    FTS.psi S (S.smul (-1) C) (FTS.psi S C v) = v := by
  rw [psi_eq_swap_phi_swap, psi_eq_swap_phi_swap, fts_swap_swap, phi_inv L M, fts_swap_swap]

theorem weyl_conj_phi (L : CubicNormLaws S) (M : CubicModuleLaws S) (C : V) (v : FTS V) :
    FTS.weyl S (FTS.phi S C (ftsWeylInv S v)) = FTS.psi S (S.smul (-1) C) v := by
  obtain ⟨a, A, B, b⟩ := v
  apply fts_ext
  · dsimp only [FTS.weyl, FTS.phi, ftsWeylInv, FTS.psi]
    int_ring
  · dsimp only [FTS.weyl, FTS.phi, ftsWeylInv, FTS.psi]
    have ha1 : -a = a * (-1) := by int_ring
    rw [← M.smul_mul, ha1]
  · dsimp only [FTS.weyl, FTS.phi, ftsWeylInv, FTS.psi]
    rw [M.smul_add, M.smul_add, mod_neg_neg M, ← M.smul_mul,
      cross_smul_right L, L.sharp_smul, ← M.smul_mul]
    have ha2 : (-1) * (-a) = a * ((-1) * (-1)) := by int_ring
    rw [ha2]
  · dsimp only [FTS.weyl, FTS.phi, ftsWeylInv, FTS.psi]
    simp only [L.T_smul, T_smul_right L, L.sharp_smul, L.N_smul]
    int_ring

theorem weyl_conj_psi (L : CubicNormLaws S) (M : CubicModuleLaws S) (C : V) (v : FTS V) :
    FTS.weyl S (FTS.psi S C (ftsWeylInv S v)) = FTS.phi S (S.smul (-1) C) v := by
  obtain ⟨a, A, B, b⟩ := v
  apply fts_ext
  · dsimp only [FTS.weyl, FTS.psi, ftsWeylInv, FTS.phi]
    simp only [L.T_smul, T_smul_right L, L.sharp_smul, L.N_smul]
    int_ring
  · dsimp only [FTS.weyl, FTS.psi, ftsWeylInv, FTS.phi]
    rw [L.cross_smul, cross_smul_right L, L.sharp_smul, ← M.smul_mul]
    have hb2 : b = b * ((-1) * (-1)) := by int_ring
    rw [← hb2]
  · dsimp only [FTS.weyl, FTS.psi, ftsWeylInv, FTS.phi]
    have hb1 : (-1) * b = b * (-1) := by int_ring
    rw [M.smul_add, mod_neg_neg M, ← M.smul_mul, ← M.smul_mul, hb1]
  · dsimp only [FTS.weyl, FTS.psi, ftsWeylInv, FTS.phi]
    int_ring

theorem q_levi (L : CubicNormLaws S) {g gDual : V → V}
    (H : IsCubicDualPair S g gDual) (v : FTS V) :
    FTS.q S (ftsLevi g gDual v) = FTS.q S v := by
  have Hs := cubic_dual_pair_symm L H
  simp only [FTS.q, ftsLevi, H.T_dual, H.N_g, H.N_gd, H.sharp_g, H.sharp_gd, Hs.T_dual]

theorem omega_levi (L : CubicNormLaws S) {g gDual : V → V}
    (H : IsCubicDualPair S g gDual) (v w : FTS V) :
    FTS.omega S (ftsLevi g gDual v) (ftsLevi g gDual w) = FTS.omega S v w := by
  have Hs := cubic_dual_pair_symm L H
  simp only [FTS.omega, ftsLevi, H.T_dual, Hs.T_dual]

theorem levi_weyl {g gDual : V → V} (H : IsCubicDualPair S g gDual) (v : FTS V) :
    ftsLevi g gDual (FTS.weyl S v) = FTS.weyl S (ftsLevi gDual g v) := by
  simp only [ftsLevi, FTS.weyl, H.gd_smul]

theorem levi_inv {g gDual gInv gdInv : V → V}
    (hg : ∀ x : V, g (gInv x) = x) (hgd : ∀ x : V, gDual (gdInv x) = x) (v : FTS V) :
    ftsLevi g gDual (ftsLevi gInv gdInv v) = v := by
  cases v
  simp only [ftsLevi, hg, hgd]

theorem levi_conj_phi (L : CubicNormLaws S) (M : CubicModuleLaws S)
    {g gDual gInv gdInv : V → V}
    (H : IsCubicDualPair S g gDual)
    (hg : ∀ x : V, g (gInv x) = x) (hgd : ∀ x : V, gDual (gdInv x) = x)
    (C : V) (v : FTS V) :
    ftsLevi g gDual (FTS.phi S C (ftsLevi gInv gdInv v)) = FTS.phi S (gDual C) v := by
  obtain ⟨a, A, B, b⟩ := v
  have Hs := cubic_dual_pair_symm L H
  apply fts_ext
  · dsimp only [ftsLevi, FTS.phi]
    have hT1 : S.T (gInv A) C = S.T A (gDual C) := by
      rw [← H.T_dual, hg]
    have hT2 : S.T (gdInv B) (S.sharp C) = S.T B (S.sharp (gDual C)) := by
      rw [← Hs.T_dual, hgd, H.sharp_gd]
    rw [hT1, hT2, ← H.N_gd]
  · dsimp only [ftsLevi, FTS.phi]
    have hcr : g (S.cross (gdInv B) C) = S.cross B (gDual C) := by
      rw [← (cubic_dual_pair_cross L M H (gdInv B) C).2, hgd]
    rw [H.g_add, H.g_add, hg, hcr, H.g_smul, ← H.sharp_gd]
  · dsimp only [ftsLevi, FTS.phi]
    rw [H.gd_add, hgd, H.gd_smul]
  · rfl

theorem levi_conj_psi (L : CubicNormLaws S) (M : CubicModuleLaws S)
    {g gDual gInv gdInv : V → V}
    (H : IsCubicDualPair S g gDual)
    (hg : ∀ x : V, g (gInv x) = x) (hgd : ∀ x : V, gDual (gdInv x) = x)
    (C : V) (v : FTS V) :
    ftsLevi g gDual (FTS.psi S C (ftsLevi gInv gdInv v)) = FTS.psi S (g C) v := by
  have Hs := cubic_dual_pair_symm L H
  have hswap1 : ∀ u : FTS V, ftsLevi g gDual (FTS.swap u) = FTS.swap (ftsLevi gDual g u) :=
    fun _ => rfl
  have hswap2 : FTS.swap (ftsLevi gInv gdInv v) = ftsLevi gdInv gInv (FTS.swap v) := rfl
  rw [psi_eq_swap_phi_swap, hswap1, hswap2, levi_conj_phi L M Hs hgd hg C (FTS.swap v)]
  rfl

theorem omega_adjointK_self (L : CubicNormLaws S) (v : FTS V) :
    FTS.omega S (ftsAdjointK S v) v = 2 * FTS.q S v := by
  obtain ⟨a, A, B, b⟩ := v
  have hNB : S.T (S.sharp B) B = 3 * S.N B := by rw [L.T_sharp_self]; int_ring
  have hNA : S.T (S.sharp A) A = 3 * S.N A := by rw [L.T_sharp_self]; int_ring
  have hBA : S.T (S.cross B (S.sharp A)) B = 2 * S.T (S.sharp A) (S.sharp B) := by
    rw [T_cross_left_self L B (S.sharp A), L.T_comm (S.sharp B) (S.sharp A)]
  have hAB : S.T (S.cross A (S.sharp B)) A = 2 * S.T (S.sharp A) (S.sharp B) :=
    T_cross_left_self L A (S.sharp B)
  have hTBA : S.T B A = S.T A B := L.T_comm B A
  simp only [FTS.omega, ftsAdjointK, FTS.q, L.T_add, L.T_smul, hNB, hNA, hBA, hAB, hTBA]
  int_ring

set_option maxRecDepth 200000 in
theorem q_odd_polarization (L : CubicNormLaws S) (v w : FTS V) :
    FTS.q S (ftsAdd S v w) - FTS.q S (ftsSub S v w) =
      4 * (FTS.omega S (ftsAdjointK S v) w + FTS.omega S (ftsAdjointK S w) v) := by
  obtain ⟨a1, A1, B1, b1⟩ := v
  obtain ⟨a2, A2, B2, b2⟩ := w
  have hc1 : S.T (S.sharp A1) (S.cross B1 B2) = S.T (S.cross B1 (S.sharp A1)) B2 := by
    rw [← L.T_cross, L.cross_comm (S.sharp A1) B1]
  have hc2 : S.T (S.cross A1 A2) (S.sharp B1) = S.T (S.cross A1 (S.sharp B1)) A2 := by
    rw [L.cross_comm A1 A2, L.T_cross, L.T_comm A2]
  have hc3 : S.T (S.cross A1 A2) (S.sharp B2) = S.T (S.cross A2 (S.sharp B2)) A1 := by
    rw [L.T_cross, L.T_comm A1]
  have hc4 : S.T (S.sharp A2) (S.cross B1 B2) = S.T (S.cross B2 (S.sharp A2)) B1 := by
    rw [L.cross_comm B1 B2, ← L.T_cross, L.cross_comm (S.sharp A2) B2]
  have ht1 : S.T A1 (S.sharp A2) = S.T (S.sharp A2) A1 := L.T_comm _ _
  have ht2 : S.T B1 (S.sharp B2) = S.T (S.sharp B2) B1 := L.T_comm _ _
  have ht3 : S.T B1 A2 = S.T A2 B1 := L.T_comm _ _
  have ht4 : S.T B2 A1 = S.T A1 B2 := L.T_comm _ _
  simp only [ftsSub, ftsNeg, ftsSmul, ftsAdd, FTS.q, FTS.omega, ftsAdjointK,
    L.T_add, T_add_right L, L.T_smul, T_smul_right L,
    L.N_add, L.N_smul, L.sharp_add, L.sharp_smul, cross_smul_right L,
    hc1, hc2, hc3, hc4, ht1, ht2, ht3, ht4]
  int_ring

theorem adjointK_weyl (L : CubicNormLaws S) (M : CubicModuleLaws S) (v : FTS V) :
    ftsAdjointK S (FTS.weyl S v) = FTS.weyl S (ftsAdjointK S v) := by
  obtain ⟨a, A, B, b⟩ := v
  have hd : (-b) * a - S.T B (S.smul (-1) A) = -(a * b - S.T A B) := by
    rw [T_smul_right L, L.T_comm B A]
    int_ring
  apply fts_ext
  · dsimp only [ftsAdjointK, FTS.weyl]
    rw [hd]
    int_ring
  · dsimp only [ftsAdjointK, FTS.weyl]
    have h11 : (-1 : Int) * (-1) = 1 := rfl
    have h2b : -(2 * (-b)) = 2 * b := by int_ring
    have h2m : (2 : Int) * (-1) = -2 := rfl
    rw [hd, L.sharp_smul, h11, M.smul_one, h2b, L.cross_smul, ← M.smul_mul, h2m]
  · dsimp only [ftsAdjointK, FTS.weyl]
    have h11 : (-1 : Int) * (-1) = 1 := rfl
    have hdd : -(-(a * b - S.T A B)) * (-1) = (-1) * (a * b - S.T A B) := by int_ring
    have h2a : (-1 : Int) * -(2 * a) = 2 * a := by int_ring
    have h2m : (-2 : Int) = (-1) * 2 := rfl
    rw [hd, L.sharp_smul, h11, M.smul_one, M.smul_add, M.smul_add]
    simp only [← M.smul_mul]
    rw [hdd, h2a, h2m]
  · dsimp only [ftsAdjointK, FTS.weyl]
    rw [hd, L.N_smul]
    int_ring

theorem adjointK_levi (L : CubicNormLaws S) (M : CubicModuleLaws S)
    {g gDual : V → V} (H : IsCubicDualPair S g gDual) (v : FTS V) :
    ftsAdjointK S (ftsLevi g gDual v) = ftsLevi g gDual (ftsAdjointK S v) := by
  obtain ⟨a, A, B, b⟩ := v
  have hcr := cubic_dual_pair_cross L M H
  apply fts_ext
  · dsimp only [ftsAdjointK, ftsLevi]
    rw [H.T_dual, H.N_g]
  · dsimp only [ftsAdjointK, ftsLevi]
    rw [H.T_dual, H.sharp_g, H.sharp_gd, (hcr B (S.sharp A)).2,
      H.g_add, H.g_add, H.g_smul, H.g_smul, H.g_smul]
  · dsimp only [ftsAdjointK, ftsLevi]
    rw [H.T_dual, H.sharp_g, H.sharp_gd, (hcr A (S.sharp B)).1,
      H.gd_add, H.gd_add, H.gd_smul, H.gd_smul, H.gd_smul]
  · dsimp only [ftsAdjointK, ftsLevi]
    rw [H.T_dual, H.N_gd]

end AbstractE7

theorem e7z_universal_generators_and_relations : E7ZUniversalGeneratorsAndRelationsStatement :=
  fun _ _ L M =>
    ⟨fun v w =>
       ⟨q_weyl L v, omega_weyl L v w, q_weylInv L M v, omega_weylInv L M v w,
        q_neg L v, omega_neg L v w, weyl_weyl_eq_neg v,
        weyl_weylInv M v, weylInv_weyl M v⟩,
     fun C D v w =>
       ⟨q_phi L C v, omega_phi L C v w, q_psi L C v, omega_psi L C v w,
        phi_add L M C D v, psi_add L M C D v,
        phi_inv L M C v, psi_inv L M C v,
        weyl_conj_phi L M C v, weyl_conj_psi L M C v⟩,
     fun _ _ H v w =>
       ⟨q_levi L H v, omega_levi L H v w, levi_weyl H v⟩,
     fun _ _ _ _ H hg hgd C v =>
       ⟨levi_inv hg hgd v, levi_conj_phi L M H hg hgd C v, levi_conj_psi L M H hg hgd C v⟩⟩

theorem freudenthal_quartic_polarization : FreudenthalQuarticPolarizationStatement :=
  fun _ _ L M =>
    ⟨omega_adjointK_self L,
     q_odd_polarization L,
     adjointK_weyl L M,
     fun _ _ H v => adjointK_levi L M H v⟩

theorem coxeter_cubic_norm_laws : CubicNormLaws coxeterCubicNormData where
  T_comm x y := by
    dsimp only [coxeterCubicNormData]
    have h := alb_T_comm (coxAlb x) (coxAlb y)
    rw [cox_alb_T, cox_alb_T] at h
    omega
  T_add x y z := by
    dsimp only [coxeterCubicNormData]
    have h := alb_T_add (coxAlb x) (coxAlb y) (coxAlb z)
    rw [← cox_alb_add, cox_alb_T, cox_alb_T, cox_alb_T] at h
    omega
  T_smul t x y := by
    dsimp only [coxeterCubicNormData]
    have h := alb_T_smul t (coxAlb x) (coxAlb y)
    rw [← cox_alb_smul, cox_alb_T, cox_alb_T] at h
    have h' : 4 * coxT (Alb.smul t x) y = 4 * (t * coxT x y) := by
      rw [h]
      int_ring
    omega
  cross_comm x y := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [← cox_alb_cross, ← cox_alb_cross, alb_cross_comm]
  cross_add x y z := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [cox_alb_add, alb_smul_add, ← cox_alb_cross, ← cox_alb_cross, ← cox_alb_cross,
      cox_alb_add, alb_cross_add]
  cross_smul t x y := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [cox_alb_smul, ← alb_smul_mul, Int.mul_comm 2 t, alb_smul_mul,
      ← cox_alb_cross, ← cox_alb_cross, cox_alb_smul, alb_cross_smul]
  cross_self x := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [cox_alb_add, alb_smul_add, ← cox_alb_cross, alb_cross_self,
      cox_alb_sharp2, alb_add_self_eq_smul2]
  sharp_add x y := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [cox_alb_add, cox_alb_add, alb_smul_add, alb_smul_add,
      ← cox_alb_sharp2, ← cox_alb_cross, ← cox_alb_sharp2, ← cox_alb_sharp2,
      cox_alb_add, alb_sharp_add]
  sharp_smul t x := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul2_inj
    rw [cox_alb_smul, ← alb_smul_mul, Int.mul_comm 2 (t * t), alb_smul_mul,
      ← cox_alb_sharp2, ← cox_alb_sharp2, cox_alb_smul, alb_sharp_smul]
  N_add x y := by
    dsimp only [coxeterCubicNormData]
    have h := alb_N_add (coxAlb x) (coxAlb y)
    rw [← cox_alb_add, cox_alb_N, cox_alb_N, cox_alb_N, cox_alb_sharp2, cox_alb_sharp2,
      alb_T_smul, alb_T_smul_right, cox_alb_T, cox_alb_T] at h
    omega
  N_smul t x := by
    dsimp only [coxeterCubicNormData]
    have h := alb_N_smul t (coxAlb x)
    rw [← cox_alb_smul, cox_alb_N, cox_alb_N] at h
    have h' : 8 * coxN (Alb.smul t x) = 8 * (t * t * t * coxN x) := by
      rw [h]
      int_ring
    omega
  T_cross x y z := by
    dsimp only [coxeterCubicNormData]
    have h := alb_T_cross (coxAlb x) (coxAlb y) (coxAlb z)
    rw [cox_alb_cross, cox_alb_cross, alb_T_smul, alb_T_smul_right,
      cox_alb_T, cox_alb_T] at h
    omega
  T_sharp_self x := by
    dsimp only [coxeterCubicNormData]
    have h := alb_T_sharp_self (coxAlb x)
    rw [cox_alb_sharp2, alb_T_smul, cox_alb_T, cox_alb_N] at h
    omega
  sharp_sharp := coxeter_sharp_sharp
  sharp_cross_adj x y := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul8_inj
    have hrhs :
        Alb.add (Alb.smul (8 * coxN x) (coxAlb y))
            (Alb.smul (2 * (4 * coxT (coxSharp x) y)) (coxAlb x)) =
          Alb.smul 8 (coxAlb (Alb.add (Alb.smul (coxN x) y) (Alb.smul (coxT (coxSharp x) y) x))) := by
      have hm : 2 * (4 * coxT (coxSharp x) y) = 8 * coxT (coxSharp x) y := by int_ring
      rw [hm, alb_smul_mul 8 (coxN x), alb_smul_mul 8 (coxT (coxSharp x) y),
        ← cox_alb_smul (coxN x) y, ← cox_alb_smul (coxT (coxSharp x) y) x,
        ← alb_smul_add, ← cox_alb_add]
    have h2 : Alb.cross (Alb.sharp (coxAlb x)) (Alb.cross (coxAlb x) (coxAlb y)) =
        Alb.smul 8 (coxAlb (coxCross (coxSharp x) (coxCross x y))) := by
      rw [cox_alb_sharp2, cox_alb_cross, alb_cross_smul,
        alb_cross_smul_right, cox_alb_cross,
        ← alb_smul_mul, ← alb_smul_mul]
      rfl
    have hmain := alb_sharp_cross_adj (coxAlb x) (coxAlb y)
    rw [h2, cox_alb_N, cox_alb_sharp2, alb_T_smul, cox_alb_T, hrhs] at hmain
    exact hmain
  sharp_of_cross x y := by
    dsimp only [coxeterCubicNormData]
    apply cox_alb_inj
    apply alb_smul8_inj
    have hlhs :
        Alb.add (Alb.sharp (Alb.cross (coxAlb x) (coxAlb y)))
            (Alb.cross (Alb.sharp (coxAlb x)) (Alb.sharp (coxAlb y))) =
          Alb.smul 8 (coxAlb (Alb.add (coxSharp (coxCross x y)) (coxCross (coxSharp x) (coxSharp y)))) := by
      rw [cox_alb_cross, alb_sharp_smul, cox_alb_sharp2, ← alb_smul_mul,
        cox_alb_sharp2, cox_alb_sharp2, alb_cross_smul,
        alb_cross_smul_right, cox_alb_cross,
        ← alb_smul_mul, ← alb_smul_mul, ← alb_smul_add, ← cox_alb_add]
      rfl
    have hrhs :
        Alb.add (Alb.smul (Alb.T (Alb.sharp (coxAlb x)) (coxAlb y)) (coxAlb y))
            (Alb.smul (Alb.T (coxAlb x) (Alb.sharp (coxAlb y))) (coxAlb x)) =
          Alb.smul 8 (coxAlb (Alb.add (Alb.smul (coxT (coxSharp x) y) y)
            (Alb.smul (coxT x (coxSharp y)) x))) := by
      rw [cox_alb_sharp2, cox_alb_sharp2, alb_T_smul, alb_T_smul_right,
        cox_alb_T, cox_alb_T]
      have hm1 : 2 * (4 * coxT (coxSharp x) y) = 8 * coxT (coxSharp x) y := by int_ring
      have hm2 : 2 * (4 * coxT x (coxSharp y)) = 8 * coxT x (coxSharp y) := by int_ring
      rw [hm1, hm2, alb_smul_mul 8 (coxT (coxSharp x) y), alb_smul_mul 8 (coxT x (coxSharp y)),
        ← cox_alb_smul (coxT (coxSharp x) y) y, ← cox_alb_smul (coxT x (coxSharp y)) x,
        ← alb_smul_add, ← cox_alb_add]
    have hmain := alb_sharp_of_cross (coxAlb x) (coxAlb y)
    rw [hlhs, hrhs] at hmain
    exact hmain

theorem coxeter_integral_albert_e7z : CoxeterIntegralAlbertE7ZStatement :=
  ⟨coxeter_cubic_norm_laws,
   coxeter_cubic_module_laws,
   cox_alb_cross,
   fun C v w =>
     ⟨q_phi coxeter_cubic_norm_laws C v,
      q_psi coxeter_cubic_norm_laws C v,
      q_weyl coxeter_cubic_norm_laws v,
      omega_phi coxeter_cubic_norm_laws C v w,
      omega_psi coxeter_cubic_norm_laws C v w,
      omega_weyl coxeter_cubic_norm_laws v w⟩⟩

theorem oct_neg_neg (u : Oct Int) : -(-u) = u := by
  obtain ⟨⟨w, x, y, z⟩, ⟨a, b, c, d⟩⟩ := u
  show Oct.mk (Quat.mk (- -w) (- -x) (- -y) (- -z)) (Quat.mk (- -a) (- -b) (- -c) (- -d)) =
    Oct.mk (Quat.mk w x y z) (Quat.mk a b c d)
  congr 1 <;> congr 1 <;> int_ring

theorem oct_conj_neg (u : Oct Int) : Oct.conj (-u) = -(Oct.conj u) := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := u
  rfl

theorem invE6Gen_inv (g : E6Gen) : invE6Gen (invE6Gen g) = g := by
  cases g <;> simp only [invE6Gen, oct_neg_neg]

theorem evalE6Gen_dual (g : E6Gen) :
    IsCubicDualPair albertCubicNormData (evalE6Gen g) (evalE6GenDual g) := by
  cases g with
  | perm12 => exact dual_perm12
  | perm23 => exact dual_perm23
  | perm123 => exact dual_perm123
  | perm132 => exact dual_perm132
  | diagSign12 => exact dual_diagSign12
  | diagSign23 => exact dual_diagSign23
  | shear01 u => exact dual_shear01 u
  | shear10 u => exact dual_shear10 u
  | shear12 u => exact dual_shear12 u
  | shear21 u => exact dual_shear21 u
  | shear20 u => exact dual_shear20 u
  | shear02 u => exact dual_shear02 u

theorem evalE6Gen_inv_left (g : E6Gen) (X : Alb Int) :
    evalE6Gen (invE6Gen g) (evalE6Gen g X) = X := by
  cases g with
  | perm12 => exact albPerm12_inv X
  | perm23 => exact albPerm23_inv X
  | perm123 => exact albPerm132_123 X
  | perm132 => exact albPerm123_132 X
  | diagSign12 => exact albDiagSign12_inv X
  | diagSign23 => exact albDiagSign23_inv X
  | shear01 u =>
    simp only [invE6Gen, evalE6Gen, albShear01_comp, oct_neg_add_self, albShear01_zero]
  | shear10 u =>
    simp only [invE6Gen, evalE6Gen, albShear10_comp, oct_neg_add_self, albShear10_zero]
  | shear12 u =>
    simp only [invE6Gen, evalE6Gen, albShear12_comp, oct_neg_add_self, albShear12_zero]
  | shear21 u =>
    simp only [invE6Gen, evalE6Gen, albShear21_comp, oct_neg_add_self, albShear21_zero]
  | shear20 u =>
    simp only [invE6Gen, evalE6Gen, albShear20_comp, oct_neg_add_self, albShear20_zero]
  | shear02 u =>
    simp only [invE6Gen, evalE6Gen, albShear02_comp, oct_neg_add_self, albShear02_zero]

theorem evalE6Gen_inv_right (g : E6Gen) (X : Alb Int) :
    evalE6Gen g (evalE6Gen (invE6Gen g) X) = X := by
  have h := evalE6Gen_inv_left (invE6Gen g) X
  rw [invE6Gen_inv] at h
  exact h

theorem evalE6GenDual_inv_left (g : E6Gen) (X : Alb Int) :
    evalE6GenDual (invE6Gen g) (evalE6GenDual g X) = X := by
  cases g with
  | perm12 => exact albPerm12_inv X
  | perm23 => exact albPerm23_inv X
  | perm123 => exact albPerm132_123 X
  | perm132 => exact albPerm123_132 X
  | diagSign12 => exact albDiagSign12_inv X
  | diagSign23 => exact albDiagSign23_inv X
  | shear01 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear10_comp, oct_add_neg_self, albShear10_zero]
  | shear10 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear01_comp, oct_add_neg_self, albShear01_zero]
  | shear12 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear21_comp, oct_add_neg_self, albShear21_zero]
  | shear21 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear12_comp, oct_add_neg_self, albShear12_zero]
  | shear20 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear02_comp, oct_add_neg_self, albShear02_zero]
  | shear02 u =>
    simp only [invE6Gen, evalE6GenDual, oct_conj_neg, oct_neg_neg,
      albShear20_comp, oct_add_neg_self, albShear20_zero]

theorem evalE6GenDual_inv_right (g : E6Gen) (X : Alb Int) :
    evalE6GenDual g (evalE6GenDual (invE6Gen g) X) = X := by
  have h := evalE6GenDual_inv_left (invE6Gen g) X
  rw [invE6Gen_inv] at h
  exact h

theorem evalE6Word_append (ws1 ws2 : List E6Gen) (X : Alb Int) :
    evalE6Word (ws1 ++ ws2) X = evalE6Word ws1 (evalE6Word ws2 X) := by
  induction ws1 with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalE6Word, ih]

theorem evalE6WordDual_append (ws1 ws2 : List E6Gen) (X : Alb Int) :
    evalE6WordDual (ws1 ++ ws2) X = evalE6WordDual ws1 (evalE6WordDual ws2 X) := by
  induction ws1 with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalE6WordDual, ih]

theorem invertE6Word_cons (g : E6Gen) (gs : List E6Gen) :
    invertE6Word (g :: gs) = invertE6Word gs ++ [invE6Gen g] := by
  dsimp only [invertE6Word, List.map]
  rw [List.reverse_cons]

theorem invertE6Word_snoc (ws : List E6Gen) (g : E6Gen) :
    invertE6Word (ws ++ [g]) = invE6Gen g :: invertE6Word ws := by
  induction ws with
  | nil => rfl
  | cons h hs ih =>
    rw [List.cons_append, invertE6Word_cons, ih, List.cons_append, ← invertE6Word_cons]

theorem invertE6Word_inv (ws : List E6Gen) :
    invertE6Word (invertE6Word ws) = ws := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    rw [invertE6Word_cons, invertE6Word_snoc, invE6Gen_inv, ih]

theorem evalE6Word_dual (ws : List E6Gen) :
    IsCubicDualPair albertCubicNormData (evalE6Word ws) (evalE6WordDual ws) := by
  induction ws with
  | nil => exact cubic_dual_pair_id albertCubicNormData
  | cons g gs ih =>
    exact @cubic_dual_pair_comp (Alb Int) albertCubicNormData
      (evalE6Gen g) (evalE6GenDual g) (evalE6Word gs) (evalE6WordDual gs) (evalE6Gen_dual g) ih

theorem evalE6Word_inv_left (ws : List E6Gen) (X : Alb Int) :
    evalE6Word (invertE6Word ws) (evalE6Word ws X) = X := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    rw [invertE6Word_cons, evalE6Word_append]
    dsimp only [evalE6Word]
    rw [evalE6Gen_inv_left, ih]

theorem evalE6Word_inv_right (ws : List E6Gen) (X : Alb Int) :
    evalE6Word ws (evalE6Word (invertE6Word ws) X) = X := by
  have h := evalE6Word_inv_left (invertE6Word ws) X
  rw [invertE6Word_inv] at h
  exact h

theorem evalE6WordDual_inv_left (ws : List E6Gen) (X : Alb Int) :
    evalE6WordDual (invertE6Word ws) (evalE6WordDual ws X) = X := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    rw [invertE6Word_cons, evalE6WordDual_append]
    dsimp only [evalE6WordDual]
    rw [evalE6GenDual_inv_left, ih]

theorem evalE6WordDual_inv_right (ws : List E6Gen) (X : Alb Int) :
    evalE6WordDual ws (evalE6WordDual (invertE6Word ws) X) = X := by
  have h := evalE6WordDual_inv_left (invertE6Word ws) X
  rw [invertE6Word_inv] at h
  exact h

theorem invE7Gen_inv (g : E7Gen) : invE7Gen (invE7Gen g) = g := by
  cases g with
  | weyl => rfl
  | weylInv => rfl
  | levi g6 => simp only [invE7Gen, invE6Gen_inv]
  | phi C =>
    have h : Alb.smul (-1) (Alb.smul (-1) C) = C := mod_neg_neg albert_cubic_module_laws C
    simp only [invE7Gen, h]
  | psi C =>
    have h : Alb.smul (-1) (Alb.smul (-1) C) = C := mod_neg_neg albert_cubic_module_laws C
    simp only [invE7Gen, h]

theorem evalE7Gen_q (g : E7Gen) (v : FTS (Alb Int)) :
    FTS.q albertCubicNormData (evalE7Gen g v) = FTS.q albertCubicNormData v := by
  cases g with
  | weyl => exact q_weyl albert_cubic_norm_laws v
  | weylInv => exact q_weylInv albert_cubic_norm_laws albert_cubic_module_laws v
  | levi g6 => exact q_levi albert_cubic_norm_laws (evalE6Gen_dual g6) v
  | phi C => exact q_phi albert_cubic_norm_laws C v
  | psi C => exact q_psi albert_cubic_norm_laws C v

theorem evalE7Gen_omega (g : E7Gen) (v w : FTS (Alb Int)) :
    FTS.omega albertCubicNormData (evalE7Gen g v) (evalE7Gen g w) =
      FTS.omega albertCubicNormData v w := by
  cases g with
  | weyl => exact omega_weyl albert_cubic_norm_laws v w
  | weylInv => exact omega_weylInv albert_cubic_norm_laws albert_cubic_module_laws v w
  | levi g6 => exact omega_levi albert_cubic_norm_laws (evalE6Gen_dual g6) v w
  | phi C => exact omega_phi albert_cubic_norm_laws C v w
  | psi C => exact omega_psi albert_cubic_norm_laws C v w

theorem evalE7Gen_inv_left (g : E7Gen) (v : FTS (Alb Int)) :
    evalE7Gen (invE7Gen g) (evalE7Gen g v) = v := by
  cases g with
  | weyl => exact weylInv_weyl albert_cubic_module_laws v
  | weylInv => exact weyl_weylInv albert_cubic_module_laws v
  | levi g6 => exact levi_inv (evalE6Gen_inv_left g6) (evalE6GenDual_inv_left g6) v
  | phi C => exact phi_inv albert_cubic_norm_laws albert_cubic_module_laws C v
  | psi C => exact psi_inv albert_cubic_norm_laws albert_cubic_module_laws C v

theorem evalE7Word_append (ws1 ws2 : List E7Gen) (v : FTS (Alb Int)) :
    evalE7Word (ws1 ++ ws2) v = evalE7Word ws1 (evalE7Word ws2 v) := by
  induction ws1 with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalE7Word, ih]

theorem invertE7Word_cons (g : E7Gen) (gs : List E7Gen) :
    invertE7Word (g :: gs) = invertE7Word gs ++ [invE7Gen g] := by
  dsimp only [invertE7Word, List.map]
  rw [List.reverse_cons]

theorem invertE7Word_snoc (ws : List E7Gen) (g : E7Gen) :
    invertE7Word (ws ++ [g]) = invE7Gen g :: invertE7Word ws := by
  induction ws with
  | nil => rfl
  | cons h hs ih =>
    rw [List.cons_append, invertE7Word_cons, ih, List.cons_append, ← invertE7Word_cons]

theorem invertE7Word_inv (ws : List E7Gen) :
    invertE7Word (invertE7Word ws) = ws := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    rw [invertE7Word_cons, invertE7Word_snoc, invE7Gen_inv, ih]

theorem evalE7Word_q (ws : List E7Gen) (v : FTS (Alb Int)) :
    FTS.q albertCubicNormData (evalE7Word ws v) = FTS.q albertCubicNormData v := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [evalE7Word]
    rw [evalE7Gen_q, ih]

theorem evalE7Word_omega (ws : List E7Gen) (v w : FTS (Alb Int)) :
    FTS.omega albertCubicNormData (evalE7Word ws v) (evalE7Word ws w) =
      FTS.omega albertCubicNormData v w := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [evalE7Word]
    rw [evalE7Gen_omega, ih]

theorem evalE7Word_inv_left (ws : List E7Gen) (v : FTS (Alb Int)) :
    evalE7Word (invertE7Word ws) (evalE7Word ws v) = v := by
  induction ws with
  | nil => rfl
  | cons g gs ih =>
    rw [invertE7Word_cons, evalE7Word_append]
    dsimp only [evalE7Word]
    rw [evalE7Gen_inv_left, ih]

theorem evalE7Word_inv_right (ws : List E7Gen) (v : FTS (Alb Int)) :
    evalE7Word ws (evalE7Word (invertE7Word ws) v) = v := by
  have h := evalE7Word_inv_left (invertE7Word ws) v
  rw [invertE7Word_inv] at h
  exact h

theorem witness_perm12 : albPerm12 albBasisE1 = albBasisE2 := by decide +kernel
theorem witness_e1_ne_e2 : albBasisE1 ≠ albBasisE2 := by decide +kernel
theorem witness_perm23 : albPerm23 albBasisE2 = albBasisE3 := by decide +kernel
theorem witness_e2_ne_e3 : albBasisE2 ≠ albBasisE3 := by decide +kernel
theorem witness_shear01 : albShear01 octUnitE1 albBasisE2 ≠ albBasisE2 := by decide +kernel
theorem witness_shear10 : albShear10 octUnitE4 albBasisE1 ≠ albBasisE1 := by decide +kernel
theorem witness_nrm_e4 : Oct.nrm octUnitE4 = 1 := by decide +kernel

theorem witness_spin8 :
    albSpin8 octUnitE4 ⟨0, 0, 0, Ops.zero, octUnitE1, Ops.zero⟩ ≠
      ⟨0, 0, 0, Ops.zero, octUnitE1, Ops.zero⟩ := by
  decide +kernel

theorem witness_weyl_top :
    FTS.weyl albertCubicNormData ftsBasisTop = ftsBasisBot := by
  apply fts_ext <;> decide +kernel

theorem witness_top_ne_bot : ftsBasisTop ≠ ftsBasisBot := by
  intro h
  exact absurd (congrArg FTS.a h) (by decide +kernel)

theorem witness_phi_bot :
    FTS.phi albertCubicNormData albDiagUnit ftsBasisBot ≠ ftsBasisBot := by
  intro h
  exact absurd (congrArg FTS.a h) (by decide +kernel)

theorem witness_psi_top :
    FTS.psi albertCubicNormData albDiagUnit ftsBasisTop ≠ ftsBasisTop := by
  intro h
  exact absurd (congrArg FTS.b h) (by decide +kernel)

theorem witness_e6_noncomm :
    albShear01 octUnitE0 (albShear12 octUnitE0 albBasisE3) ≠
      albShear12 octUnitE0 (albShear01 octUnitE0 albBasisE3) := by
  decide +kernel

theorem witness_e7_noncomm :
    FTS.phi albertCubicNormData albDiagUnit
        (FTS.psi albertCubicNormData albDiagUnit ftsBasisTop) ≠
      FTS.psi albertCubicNormData albDiagUnit
        (FTS.phi albertCubicNormData albDiagUnit ftsBasisTop) := by
  intro h
  exact absurd (congrArg FTS.a h) (by decide +kernel)

theorem exceptional_group_word_closure_and_witnesses :
    ExceptionalGroupWordClosureAndWitnessesStatement :=
  ⟨fun ws =>
     ⟨evalE6Word_dual ws,
      fun X =>
        ⟨evalE6Word_inv_left ws X, evalE6Word_inv_right ws X,
         evalE6WordDual_inv_left ws X, evalE6WordDual_inv_right ws X⟩⟩,
   fun ws v w =>
     ⟨evalE7Word_q ws v, evalE7Word_omega ws v w,
      evalE7Word_inv_left ws v, evalE7Word_inv_right ws v⟩,
   witness_perm12, witness_e1_ne_e2, witness_perm23, witness_e2_ne_e3,
   witness_shear01, witness_shear10, witness_nrm_e4, witness_spin8,
   witness_weyl_top, witness_top_ne_bot, witness_phi_bot, witness_psi_top,
   witness_e6_noncomm, witness_e7_noncomm⟩

theorem exceptional_cubic_and_quartic_z_master :
    ExceptionalCubicAndQuarticZMasterStatement :=
  ⟨cubic_dual_pair_theory,
   e6z_generators_and_relations,
   e7z_universal_generators_and_relations,
   freudenthal_quartic_polarization,
   coxeter_integral_albert_e7z,
   exceptional_group_word_closure_and_witnesses⟩

end DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZ
