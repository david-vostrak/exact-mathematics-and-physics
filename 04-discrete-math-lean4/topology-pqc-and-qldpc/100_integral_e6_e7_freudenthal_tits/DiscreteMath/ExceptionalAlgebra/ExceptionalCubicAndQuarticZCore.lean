-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements
import DiscreteMath.ExceptionalAlgebra.AlbertTransport
import DiscreteMath.ExceptionalAlgebra.AlbertOctonion
import DiscreteMath.ExceptionalAlgebra.AlbertJordan
import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordan
import DiscreteMath.ExceptionalAlgebra.IntRingNormalizer

namespace DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZCore

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport
open DiscreteMath.ExceptionalAlgebra.AlbertOctonion
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm
open DiscreteMath.ExceptionalAlgebra.AlbertStatements
open DiscreteMath.ExceptionalAlgebra.AlbertJordan
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordan
open DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements

theorem oct_vars_map_27 (X : Alb Int) (u : Oct Int) (l : List Int) :
    (Oct.vars 27).map (Poly.eval (env (X.coords ++ (u.coords ++ l)))) = u := by
  simp only [Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem oct_vars_map_35 (X : Alb Int) (u v : Oct Int) (l : List Int) :
    (Oct.vars 35).map (Poly.eval (env (X.coords ++ (u.coords ++ (v.coords ++ l))))) = v := by
  simp only [Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem oct_vars_map_54 (X Y : Alb Int) (u : Oct Int) (l : List Int) :
    (Oct.vars 54).map (Poly.eval (env (X.coords ++ (Y.coords ++ (u.coords ++ l))))) = u := by
  simp only [Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem env_var_35 (X : Alb Int) (u : Oct Int) (t : Int) (l : List Int) :
    Poly.eval (env (X.coords ++ (u.coords ++ (t :: l)))) (Poly.var 35) = t := by
  rw [eval_var]
  rfl

theorem env_var_16 (u x : Oct Int) (t : Int) (l : List Int) :
    Poly.eval (env (u.coords ++ (x.coords ++ (t :: l)))) (Poly.var 16) = t := by
  rw [eval_var]
  rfl

section HomMaps

variable {R S : Type} [Ops R] [Ops S] {f : R → S}

theorem mat_map_conjT (hf : IsHom f) (P : Mat3 R) :
    (Mat3.conjT P).map f = Mat3.conjT (P.map f) := by
  simp only [Mat3.conjT, Mat3.map, oct_map_conj hf]

theorem mat_map_elem01R (hf : IsHom f) (oneR : R) (u : Oct R) :
    (elemMat01R oneR u).map f = elemMat01R (f oneR) (u.map f) := by
  simp only [elemMat01R, Mat3.map, oct_map_scalar hf, oct_map_zero hf]

theorem mat_map_elem10R (hf : IsHom f) (oneR : R) (u : Oct R) :
    (elemMat10R oneR u).map f = elemMat10R (f oneR) (u.map f) := by
  simp only [elemMat10R, Mat3.map, oct_map_scalar hf, oct_map_zero hf]

theorem alb_map_perm12 (hf : IsHom f) (X : Alb R) :
    (albPerm12 X).map f = albPerm12 (X.map f) := by
  simp only [albPerm12, Alb.map, oct_map_conj hf]

theorem alb_map_perm23 (hf : IsHom f) (X : Alb R) :
    (albPerm23 X).map f = albPerm23 (X.map f) := by
  simp only [albPerm23, Alb.map, oct_map_conj hf]

theorem alb_map_perm123 (X : Alb R) :
    (albPerm123 X).map f = albPerm123 (X.map f) := rfl

theorem alb_map_perm132 (X : Alb R) :
    (albPerm132 X).map f = albPerm132 (X.map f) := rfl

theorem alb_map_diagSign12 (hf : IsHom f) (X : Alb R) :
    (albDiagSign12 X).map f = albDiagSign12 (X.map f) := by
  simp only [albDiagSign12, Alb.map, oct_map_neg hf]

theorem alb_map_diagSign23 (hf : IsHom f) (X : Alb R) :
    (albDiagSign23 X).map f = albDiagSign23 (X.map f) := by
  simp only [albDiagSign23, Alb.map, oct_map_neg hf]

theorem alb_map_spin8 (hf : IsHom f) (u : Oct R) (X : Alb R) :
    (albSpin8 u X).map f = albSpin8 (u.map f) (X.map f) := by
  simp only [albSpin8, Alb.map, oct_map_mul hf, oct_map_conj hf]

theorem alb_map_shear01 (hf : IsHom f) (u : Oct R) (X : Alb R) :
    (albShear01 u X).map f = albShear01 (u.map f) (X.map f) := by
  simp only [albShear01, Alb.map, hf.add, hf.mul, oct_map_dot hf, oct_map_nrm hf,
    oct_map_add hf, oct_map_conj hf, oct_map_mul hf, oct_map_smul hf]

theorem alb_map_shear10 (hf : IsHom f) (u : Oct R) (X : Alb R) :
    (albShear10 u X).map f = albShear10 (u.map f) (X.map f) := by
  simp only [albShear10, Alb.map, hf.add, hf.mul, oct_map_dot hf, oct_map_nrm hf,
    oct_map_add hf, oct_map_conj hf, oct_map_mul hf, oct_map_smul hf]

theorem alb_map_shear12 (hf : IsHom f) (u : Oct R) (X : Alb R) :
    (albShear12 u X).map f = albShear12 (u.map f) (X.map f) := by
  simp only [albShear12, Alb.map, hf.add, hf.mul, oct_map_dot hf, oct_map_nrm hf,
    oct_map_add hf, oct_map_conj hf, oct_map_mul hf, oct_map_smul hf]

theorem alb_map_shear02 (hf : IsHom f) (u : Oct R) (X : Alb R) :
    (albShear02 u X).map f = albShear02 (u.map f) (X.map f) := by
  simp only [albShear02, Alb.map, hf.add, hf.mul, oct_map_dot hf, oct_map_nrm hf,
    oct_map_add hf, oct_map_conj hf, oct_map_mul hf, oct_map_smul hf]

end HomMaps

alb_poly_identity poly_alb_add_comm :
  (Alb.add (Alb.vars 0) (Alb.vars 27)) = (Alb.add (Alb.vars 27) (Alb.vars 0))

alb_poly_identity poly_alb_add_assoc :
  (Alb.add (Alb.add (Alb.vars 0) (Alb.vars 27)) (Alb.vars 54))
  = (Alb.add (Alb.vars 0) (Alb.add (Alb.vars 27) (Alb.vars 54)))

alb_poly_identity poly_alb_smul_one :
  (Alb.smul (polyConst 1) (Alb.vars 0)) = (Alb.vars 0)

alb_poly_identity poly_alb_smul_add :
  (Alb.smul (Poly.var 54) (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (Alb.smul (Poly.var 54) (Alb.vars 0)) (Alb.smul (Poly.var 54) (Alb.vars 27)))

alb_poly_identity poly_alb_add_smul :
  (Alb.smul (Poly.var 27 + Poly.var 28) (Alb.vars 0))
  = (Alb.add (Alb.smul (Poly.var 27) (Alb.vars 0)) (Alb.smul (Poly.var 28) (Alb.vars 0)))

alb_poly_identity poly_alb_solve_mid :
  (Alb.sub (Alb.add (Alb.add (Alb.vars 0) (Alb.vars 27)) (Alb.vars 54))
    (Alb.add (Alb.vars 0) (Alb.vars 54))) = (Alb.vars 27)

alb_poly_identity poly_alb_smul_sub :
  (Alb.smul (Poly.var 54) (Alb.sub (Alb.vars 0) (Alb.vars 27)))
  = (Alb.sub (Alb.smul (Poly.var 54) (Alb.vars 0)) (Alb.smul (Poly.var 54) (Alb.vars 27)))

theorem alb_add_comm (X Y : Alb Int) : Alb.add X Y = Alb.add Y X := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_alb_add_comm
  simp only [alb_map_add hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_add_assoc (X Y Z : Alb Int) :
    Alb.add (Alb.add X Y) Z = Alb.add X (Alb.add Y Z) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (Z.coords ++ [])))))) poly_alb_add_assoc
  simp only [alb_map_add hE, alb_vars_map_0, alb_vars_map_27, alb_vars_map_54] at h
  exact h

theorem alb_smul_one (X : Alb Int) : Alb.smul 1 X = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_alb_smul_one
  simp only [alb_map_smul hE, eval_polyConst, alb_vars_map_0] at h
  exact h

theorem alb_smul_add (t : Int) (X Y : Alb Int) :
    Alb.smul t (Alb.add X Y) = Alb.add (Alb.smul t X) (Alb.smul t Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (t :: []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (t :: [])))))) poly_alb_smul_add
  simp only [alb_map_smul hE, alb_map_add hE, env_var_54, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_add_smul (s t : Int) (X : Alb Int) :
    Alb.smul (s + t) X = Alb.add (Alb.smul s X) (Alb.smul t X) := by
  have hE := eval_isHom (env (X.coords ++ (s :: t :: [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (s :: t :: []))))) poly_alb_add_smul
  simp only [alb_map_smul hE, alb_map_add hE, hE.add, env_var_27, env_var_28, alb_vars_map_0] at h
  exact h

theorem alb_solve_mid (A M B : Alb Int) :
    Alb.sub (Alb.add (Alb.add A M) B) (Alb.add A B) = M := by
  have hE := eval_isHom (env (A.coords ++ (M.coords ++ (B.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (A.coords ++ (M.coords ++ (B.coords ++ [])))))) poly_alb_solve_mid
  simp only [alb_map_sub hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27, alb_vars_map_54] at h
  exact h

theorem alb_smul_zero_add (X Y : Alb Int) : Alb.add (Alb.smul 0 X) Y = Y := by
  have h0 : Alb.add (Alb.smul 0 X) X = X := by
    have h := alb_add_smul 0 1 X
    have h01 : (0 : Int) + 1 = 1 := rfl
    rw [h01, alb_smul_one] at h
    exact h.symm
  have h1 : Alb.add X (Alb.add (Alb.smul 0 X) Y) = Alb.add X Y := by
    rw [← alb_add_assoc, alb_add_comm X (Alb.smul 0 X), h0]
  have hm := alb_solve_mid X (Alb.add (Alb.smul 0 X) Y) X
  rw [h1, alb_solve_mid X Y X] at hm
  exact hm.symm

theorem alb_smul_sub (t : Int) (X Y : Alb Int) :
    Alb.smul t (Alb.sub X Y) = Alb.sub (Alb.smul t X) (Alb.smul t Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (t :: []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (t :: [])))))) poly_alb_smul_sub
  simp only [alb_map_smul hE, alb_map_sub hE, env_var_54, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem albert_cubic_module_laws : CubicModuleLaws albertCubicNormData where
  add_comm := alb_add_comm
  add_assoc := alb_add_assoc
  smul_one := alb_smul_one
  smul_mul := alb_smul_mul
  smul_add := alb_smul_add
  add_smul := alb_add_smul
  smul_zero_add := alb_smul_zero_add

theorem mod_add_zero_right {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x y : V) :
    S.add x (S.smul 0 y) = x := by
  rw [M.add_comm, M.smul_zero_add]

theorem mod_add_neg_left {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x : V) :
    S.add (S.smul (-1) x) x = S.smul 0 x := by
  have h := M.add_smul (-1) 1 x
  rw [M.smul_one] at h
  exact h.symm

theorem mod_add_neg_right {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S) (x : V) :
    S.add x (S.smul (-1) x) = S.smul 0 x := by
  rw [M.add_comm, mod_add_neg_left M]

theorem mod_add_cancel_left {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S)
    (a x y : V) (h : S.add a x = S.add a y) : x = y := by
  have h' := congrArg (S.add (S.smul (-1) a)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_add_neg_left M, M.smul_zero_add, M.smul_zero_add] at h'
  exact h'

theorem mod_add_cancel_right {V : Type} {S : CubicNormData V} (M : CubicModuleLaws S)
    (b x y : V) (h : S.add x b = S.add y b) : x = y := by
  apply mod_add_cancel_left M b
  rw [M.add_comm b x, M.add_comm b y]
  exact h

theorem cubic_dual_pair_id {V : Type} (S : CubicNormData V) :
    IsCubicDualPair S (fun x => x) (fun x => x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem cubic_dual_pair_symm {V : Type} {S : CubicNormData V} (L : CubicNormLaws S)
    {g gDual : V → V} (H : IsCubicDualPair S g gDual) : IsCubicDualPair S gDual g where
  g_add := H.gd_add
  g_smul := H.gd_smul
  gd_add := H.g_add
  gd_smul := H.g_smul
  N_g := H.N_gd
  N_gd := H.N_g
  T_dual x y := by rw [L.T_comm, H.T_dual, L.T_comm]
  sharp_g := H.sharp_gd
  sharp_gd := H.sharp_g

theorem cubic_dual_pair_comp {V : Type} {S : CubicNormData V}
    {g1 gd1 g2 gd2 : V → V}
    (H1 : IsCubicDualPair S g1 gd1) (H2 : IsCubicDualPair S g2 gd2) :
    IsCubicDualPair S (fun x => g1 (g2 x)) (fun x => gd1 (gd2 x)) where
  g_add x y := by rw [H2.g_add, H1.g_add]
  g_smul t x := by rw [H2.g_smul, H1.g_smul]
  gd_add x y := by rw [H2.gd_add, H1.gd_add]
  gd_smul t x := by rw [H2.gd_smul, H1.gd_smul]
  N_g x := by rw [H1.N_g, H2.N_g]
  N_gd x := by rw [H1.N_gd, H2.N_gd]
  T_dual x y := by rw [H1.T_dual, H2.T_dual]
  sharp_g x := by rw [H1.sharp_g, H2.sharp_g]
  sharp_gd x := by rw [H1.sharp_gd, H2.sharp_gd]

theorem cubic_dual_pair_cross_left {V : Type} {S : CubicNormData V}
    (L : CubicNormLaws S) (M : CubicModuleLaws S)
    {g gDual : V → V} (H : IsCubicDualPair S g gDual) (x y : V) :
    S.cross (g x) (g y) = gDual (S.cross x y) := by
  have hs := H.sharp_g (S.add x y)
  rw [H.g_add, L.sharp_add, L.sharp_add, H.sharp_g, H.sharp_g, H.gd_add, H.gd_add] at hs
  exact mod_add_cancel_left M (gDual (S.sharp x)) _ _
    (mod_add_cancel_right M (gDual (S.sharp y)) _ _ hs)

theorem cubic_dual_pair_cross {V : Type} {S : CubicNormData V}
    (L : CubicNormLaws S) (M : CubicModuleLaws S)
    {g gDual : V → V} (H : IsCubicDualPair S g gDual) (x y : V) :
    S.cross (g x) (g y) = gDual (S.cross x y) ∧
    S.cross (gDual x) (gDual y) = g (S.cross x y) :=
  ⟨cubic_dual_pair_cross_left L M H x y,
   cubic_dual_pair_cross_left L M (cubic_dual_pair_symm L H) x y⟩

oct_poly_identity poly_oct_conj_conj :
  (Oct.conj (Oct.conj (Oct.vars 0))) = (Oct.vars 0)

oct_poly_identity poly_oct_neg_conj_neg_conj :
  (-(Oct.conj (-(Oct.conj (Oct.vars 0))))) = (Oct.vars 0)

oct_poly_identity poly_oct_add_neg_self :
  (Oct.vars 0 + -(Oct.vars 0)) = (Ops.zero : Oct Poly)

oct_poly_identity poly_oct_neg_add_self :
  (-(Oct.vars 0) + Oct.vars 0) = (Ops.zero : Oct Poly)

oct_poly_identity poly_oct_smul_one :
  (Oct.smul (polyConst 1) (Oct.vars 0)) = (Oct.vars 0)

oct_poly_identity poly_oct_cycle3_132 :
  ((Oct.vars 0 + Oct.vars 8) + Oct.vars 16) = ((Oct.vars 16 + Oct.vars 0) + Oct.vars 8)

oct_poly_identity poly_oct_cycle3_123 :
  ((Oct.vars 0 + Oct.vars 8) + Oct.vars 16) = ((Oct.vars 8 + Oct.vars 16) + Oct.vars 0)

theorem poly_oct_nrm_conj :
    Oct.nrm (Oct.conj (Oct.vars 0)) = Oct.nrm (Oct.vars 0) := by
  decide +kernel

theorem oct_conj_conj (u : Oct Int) : Oct.conj (Oct.conj u) = u := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ [])))) poly_oct_conj_conj
  simp only [oct_map_conj hE, oct_vars_map_0] at h
  exact h

theorem oct_neg_conj_neg_conj (u : Oct Int) : -(Oct.conj (-(Oct.conj u))) = u := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ [])))) poly_oct_neg_conj_neg_conj
  simp only [oct_map_neg hE, oct_map_conj hE, oct_vars_map_0] at h
  exact h

theorem oct_add_neg_self (u : Oct Int) : u + (-u) = Ops.zero := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ [])))) poly_oct_add_neg_self
  simp only [oct_map_add hE, oct_map_neg hE, oct_map_zero hE, oct_vars_map_0] at h
  exact h

theorem oct_neg_add_self (u : Oct Int) : (-u) + u = Ops.zero := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ [])))) poly_oct_neg_add_self
  simp only [oct_map_add hE, oct_map_neg hE, oct_map_zero hE, oct_vars_map_0] at h
  exact h

theorem oct_smul_one (u : Oct Int) : Oct.smul 1 u = u := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ [])))) poly_oct_smul_one
  simp only [oct_map_smul hE, eval_polyConst, oct_vars_map_0] at h
  exact h

theorem oct_cycle3_132 (a b c : Oct Int) : (a + b) + c = (c + a) + b := by
  have hE := eval_isHom (env (a.coords ++ (b.coords ++ (c.coords ++ []))))
  have h := congrArg (Oct.map (Poly.eval (env (a.coords ++ (b.coords ++ (c.coords ++ [])))))) poly_oct_cycle3_132
  simp only [oct_map_add hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

theorem oct_cycle3_123 (a b c : Oct Int) : (a + b) + c = (b + c) + a := by
  have hE := eval_isHom (env (a.coords ++ (b.coords ++ (c.coords ++ []))))
  have h := congrArg (Oct.map (Poly.eval (env (a.coords ++ (b.coords ++ (c.coords ++ [])))))) poly_oct_cycle3_123
  simp only [oct_map_add hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

theorem oct_nrm_conj (u : Oct Int) : Oct.nrm (Oct.conj u) = Oct.nrm u := by
  have hE := eval_isHom (env (u.coords ++ []))
  have h := congrArg (Poly.eval (env (u.coords ++ []))) poly_oct_nrm_conj
  simp only [oct_map_nrm hE, oct_map_conj hE, oct_vars_map_0] at h
  exact h

alb_poly_identity poly_perm12_add :
  (albPerm12 (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albPerm12 (Alb.vars 0)) (albPerm12 (Alb.vars 27)))

alb_poly_identity poly_perm12_smul :
  (albPerm12 (Alb.smul (Poly.var 27) (Alb.vars 0)))
  = (Alb.smul (Poly.var 27) (albPerm12 (Alb.vars 0)))

theorem poly_perm12_N : Alb.N (albPerm12 (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_perm12_T :
    Alb.T (albPerm12 (Alb.vars 0)) (albPerm12 (Alb.vars 27)) = Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_perm12_sharp :
  (Alb.sharp (albPerm12 (Alb.vars 0))) = (albPerm12 (Alb.sharp (Alb.vars 0)))

alb_poly_identity poly_perm12_inv :
  (albPerm12 (albPerm12 (Alb.vars 0))) = (Alb.vars 0)

theorem dual_perm12 : IsCubicDualPair albertCubicNormData albPerm12 albPerm12 := by
  have hadd : ∀ X Y : Alb Int, albPerm12 (Alb.add X Y) = Alb.add (albPerm12 X) (albPerm12 Y) := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_perm12_add
    simp only [alb_map_perm12 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsmul : ∀ t : Int, ∀ X : Alb Int, albPerm12 (Alb.smul t X) = Alb.smul t (albPerm12 X) := by
    intro t X
    have hE := eval_isHom (env (X.coords ++ (t :: [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (t :: []))))) poly_perm12_smul
    simp only [alb_map_perm12 hE, alb_map_smul hE, env_var_27, alb_vars_map_0] at h
    exact h
  have hN : ∀ X : Alb Int, Alb.N (albPerm12 X) = Alb.N X := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Poly.eval (env (X.coords ++ []))) poly_perm12_N
    simp only [alb_map_N hE, alb_map_perm12 hE, alb_vars_map_0] at h
    exact h
  have hT : ∀ X Y : Alb Int, Alb.T (albPerm12 X) (albPerm12 Y) = Alb.T X Y := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_perm12_T
    simp only [alb_map_T hE, alb_map_perm12 hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsh : ∀ X : Alb Int, Alb.sharp (albPerm12 X) = albPerm12 (Alb.sharp X) := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_perm12_sharp
    simp only [alb_map_sharp hE, alb_map_perm12 hE, alb_vars_map_0] at h
    exact h
  exact ⟨hadd, hsmul, hadd, hsmul, hN, hN, hT, hsh, hsh⟩

theorem albPerm12_inv (X : Alb Int) : albPerm12 (albPerm12 X) = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_perm12_inv
  simp only [alb_map_perm12 hE, alb_vars_map_0] at h
  exact h

alb_poly_identity poly_perm23_add :
  (albPerm23 (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albPerm23 (Alb.vars 0)) (albPerm23 (Alb.vars 27)))

alb_poly_identity poly_perm23_smul :
  (albPerm23 (Alb.smul (Poly.var 27) (Alb.vars 0)))
  = (Alb.smul (Poly.var 27) (albPerm23 (Alb.vars 0)))

theorem poly_perm23_N : Alb.N (albPerm23 (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_perm23_T :
    Alb.T (albPerm23 (Alb.vars 0)) (albPerm23 (Alb.vars 27)) = Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_perm23_sharp :
  (Alb.sharp (albPerm23 (Alb.vars 0))) = (albPerm23 (Alb.sharp (Alb.vars 0)))

alb_poly_identity poly_perm23_inv :
  (albPerm23 (albPerm23 (Alb.vars 0))) = (Alb.vars 0)

theorem dual_perm23 : IsCubicDualPair albertCubicNormData albPerm23 albPerm23 := by
  have hadd : ∀ X Y : Alb Int, albPerm23 (Alb.add X Y) = Alb.add (albPerm23 X) (albPerm23 Y) := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_perm23_add
    simp only [alb_map_perm23 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsmul : ∀ t : Int, ∀ X : Alb Int, albPerm23 (Alb.smul t X) = Alb.smul t (albPerm23 X) := by
    intro t X
    have hE := eval_isHom (env (X.coords ++ (t :: [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (t :: []))))) poly_perm23_smul
    simp only [alb_map_perm23 hE, alb_map_smul hE, env_var_27, alb_vars_map_0] at h
    exact h
  have hN : ∀ X : Alb Int, Alb.N (albPerm23 X) = Alb.N X := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Poly.eval (env (X.coords ++ []))) poly_perm23_N
    simp only [alb_map_N hE, alb_map_perm23 hE, alb_vars_map_0] at h
    exact h
  have hT : ∀ X Y : Alb Int, Alb.T (albPerm23 X) (albPerm23 Y) = Alb.T X Y := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_perm23_T
    simp only [alb_map_T hE, alb_map_perm23 hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsh : ∀ X : Alb Int, Alb.sharp (albPerm23 X) = albPerm23 (Alb.sharp X) := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_perm23_sharp
    simp only [alb_map_sharp hE, alb_map_perm23 hE, alb_vars_map_0] at h
    exact h
  exact ⟨hadd, hsmul, hadd, hsmul, hN, hN, hT, hsh, hsh⟩

theorem albPerm23_inv (X : Alb Int) : albPerm23 (albPerm23 X) = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_perm23_inv
  simp only [alb_map_perm23 hE, alb_vars_map_0] at h
  exact h

theorem albPerm123_132 (X : Alb Int) : albPerm123 (albPerm132 X) = X := by
  cases X
  rfl

theorem albPerm132_123 (X : Alb Int) : albPerm132 (albPerm123 X) = X := by
  cases X
  rfl

theorem poly_perm123_N : Alb.N (albPerm123 (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_perm123_T :
    Alb.T (albPerm123 (Alb.vars 0)) (albPerm123 (Alb.vars 27)) = Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_perm123_sharp :
  (Alb.sharp (albPerm123 (Alb.vars 0))) = (albPerm123 (Alb.sharp (Alb.vars 0)))

theorem dual_perm123 : IsCubicDualPair albertCubicNormData albPerm123 albPerm123 := by
  have hadd : ∀ X Y : Alb Int, albPerm123 (Alb.add X Y) = Alb.add (albPerm123 X) (albPerm123 Y) :=
    fun _ _ => rfl
  have hsmul : ∀ t : Int, ∀ X : Alb Int, albPerm123 (Alb.smul t X) = Alb.smul t (albPerm123 X) :=
    fun _ _ => rfl
  have hN : ∀ X : Alb Int, Alb.N (albPerm123 X) = Alb.N X := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Poly.eval (env (X.coords ++ []))) poly_perm123_N
    simp only [alb_map_N hE, alb_map_perm123, alb_vars_map_0] at h
    exact h
  have hT : ∀ X Y : Alb Int, Alb.T (albPerm123 X) (albPerm123 Y) = Alb.T X Y := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_perm123_T
    simp only [alb_map_T hE, alb_map_perm123, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsh : ∀ X : Alb Int, Alb.sharp (albPerm123 X) = albPerm123 (Alb.sharp X) := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_perm123_sharp
    simp only [alb_map_sharp hE, alb_map_perm123, alb_vars_map_0] at h
    exact h
  exact ⟨hadd, hsmul, hadd, hsmul, hN, hN, hT, hsh, hsh⟩

theorem dual_perm132 : IsCubicDualPair albertCubicNormData albPerm132 albPerm132 := by
  have hcomp := cubic_dual_pair_comp dual_perm123 dual_perm123
  have heq : (fun X : Alb Int => albPerm123 (albPerm123 X)) = albPerm132 := by
    funext X
    cases X
    rfl
  rw [heq] at hcomp
  exact hcomp

alb_poly_identity poly_diagSign12_add :
  (albDiagSign12 (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albDiagSign12 (Alb.vars 0)) (albDiagSign12 (Alb.vars 27)))

alb_poly_identity poly_diagSign12_smul :
  (albDiagSign12 (Alb.smul (Poly.var 27) (Alb.vars 0)))
  = (Alb.smul (Poly.var 27) (albDiagSign12 (Alb.vars 0)))

theorem poly_diagSign12_N : Alb.N (albDiagSign12 (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_diagSign12_T :
    Alb.T (albDiagSign12 (Alb.vars 0)) (albDiagSign12 (Alb.vars 27))
      = Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_diagSign12_sharp :
  (Alb.sharp (albDiagSign12 (Alb.vars 0))) = (albDiagSign12 (Alb.sharp (Alb.vars 0)))

alb_poly_identity poly_diagSign12_inv :
  (albDiagSign12 (albDiagSign12 (Alb.vars 0))) = (Alb.vars 0)

theorem dual_diagSign12 : IsCubicDualPair albertCubicNormData albDiagSign12 albDiagSign12 := by
  have hadd : ∀ X Y : Alb Int,
      albDiagSign12 (Alb.add X Y) = Alb.add (albDiagSign12 X) (albDiagSign12 Y) := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_diagSign12_add
    simp only [alb_map_diagSign12 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsmul : ∀ t : Int, ∀ X : Alb Int,
      albDiagSign12 (Alb.smul t X) = Alb.smul t (albDiagSign12 X) := by
    intro t X
    have hE := eval_isHom (env (X.coords ++ (t :: [])))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (t :: []))))) poly_diagSign12_smul
    simp only [alb_map_diagSign12 hE, alb_map_smul hE, env_var_27, alb_vars_map_0] at h
    exact h
  have hN : ∀ X : Alb Int, Alb.N (albDiagSign12 X) = Alb.N X := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Poly.eval (env (X.coords ++ []))) poly_diagSign12_N
    simp only [alb_map_N hE, alb_map_diagSign12 hE, alb_vars_map_0] at h
    exact h
  have hT : ∀ X Y : Alb Int, Alb.T (albDiagSign12 X) (albDiagSign12 Y) = Alb.T X Y := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
    have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_diagSign12_T
    simp only [alb_map_T hE, alb_map_diagSign12 hE, alb_vars_map_0, alb_vars_map_27] at h
    exact h
  have hsh : ∀ X : Alb Int, Alb.sharp (albDiagSign12 X) = albDiagSign12 (Alb.sharp X) := by
    intro X
    have hE := eval_isHom (env (X.coords ++ []))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_diagSign12_sharp
    simp only [alb_map_sharp hE, alb_map_diagSign12 hE, alb_vars_map_0] at h
    exact h
  exact ⟨hadd, hsmul, hadd, hsmul, hN, hN, hT, hsh, hsh⟩

theorem albDiagSign12_inv (X : Alb Int) : albDiagSign12 (albDiagSign12 X) = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_diagSign12_inv
  simp only [alb_map_diagSign12 hE, alb_vars_map_0] at h
  exact h

theorem diagSign23_eq_conj (X : Alb Int) :
    albDiagSign23 X = albPerm132 (albDiagSign12 (albPerm123 X)) := by
  cases X
  rfl

theorem dual_diagSign23 : IsCubicDualPair albertCubicNormData albDiagSign23 albDiagSign23 := by
  have hcomp := cubic_dual_pair_comp dual_perm132 (cubic_dual_pair_comp dual_diagSign12 dual_perm123)
  have heq : (fun X : Alb Int => albPerm132 (albDiagSign12 (albPerm123 X))) = albDiagSign23 := by
    funext X
    exact (diagSign23_eq_conj X).symm
  rw [heq] at hcomp
  exact hcomp

theorem albDiagSign23_inv (X : Alb Int) : albDiagSign23 (albDiagSign23 X) = X := by
  rw [diagSign23_eq_conj (albDiagSign23 X), diagSign23_eq_conj X, albPerm123_132,
    albDiagSign12_inv, albPerm132_123]

alb_poly_identity poly_shear01_add :
  (albShear01 (Oct.vars 54) (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albShear01 (Oct.vars 54) (Alb.vars 0)) (albShear01 (Oct.vars 54) (Alb.vars 27)))

alb_poly_identity poly_shear01_smul :
  (albShear01 (Oct.vars 27) (Alb.smul (Poly.var 35) (Alb.vars 0)))
  = (Alb.smul (Poly.var 35) (albShear01 (Oct.vars 27) (Alb.vars 0)))

alb_poly_identity poly_shear10_add :
  (albShear10 (Oct.vars 54) (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albShear10 (Oct.vars 54) (Alb.vars 0)) (albShear10 (Oct.vars 54) (Alb.vars 27)))

alb_poly_identity poly_shear10_smul :
  (albShear10 (Oct.vars 27) (Alb.smul (Poly.var 35) (Alb.vars 0)))
  = (Alb.smul (Poly.var 35) (albShear10 (Oct.vars 27) (Alb.vars 0)))

theorem poly_shear01_N :
    Alb.N (albShear01 (Oct.vars 27) (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_shear10_N :
    Alb.N (albShear10 (Oct.vars 27) (Alb.vars 0)) = Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_shear01_10_T :
    Alb.T (albShear01 (Oct.vars 54) (Alb.vars 0))
        (albShear10 (-(Oct.conj (Oct.vars 54))) (Alb.vars 27))
      = Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_shear01_sharp :
  (Alb.sharp (albShear01 (Oct.vars 27) (Alb.vars 0)))
  = (albShear10 (-(Oct.conj (Oct.vars 27))) (Alb.sharp (Alb.vars 0)))

alb_poly_identity poly_shear10_sharp :
  (Alb.sharp (albShear10 (Oct.vars 27) (Alb.vars 0)))
  = (albShear01 (-(Oct.conj (Oct.vars 27))) (Alb.sharp (Alb.vars 0)))

theorem albShear01_add (u : Oct Int) (X Y : Alb Int) :
    albShear01 u (Alb.add X Y) = Alb.add (albShear01 u X) (albShear01 u Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (u.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (u.coords ++ [])))))) poly_shear01_add
  simp only [alb_map_shear01 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27, oct_vars_map_54] at h
  exact h

theorem albShear01_smul (u : Oct Int) (t : Int) (X : Alb Int) :
    albShear01 u (Alb.smul t X) = Alb.smul t (albShear01 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ (t :: []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (t :: [])))))) poly_shear01_smul
  simp only [alb_map_shear01 hE, alb_map_smul hE, env_var_35, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem albShear10_add (u : Oct Int) (X Y : Alb Int) :
    albShear10 u (Alb.add X Y) = Alb.add (albShear10 u X) (albShear10 u Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (u.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (u.coords ++ [])))))) poly_shear10_add
  simp only [alb_map_shear10 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27, oct_vars_map_54] at h
  exact h

theorem albShear10_smul (u : Oct Int) (t : Int) (X : Alb Int) :
    albShear10 u (Alb.smul t X) = Alb.smul t (albShear10 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ (t :: []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (t :: [])))))) poly_shear10_smul
  simp only [alb_map_shear10 hE, alb_map_smul hE, env_var_35, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem albShear01_N (u : Oct Int) (X : Alb Int) : Alb.N (albShear01 u X) = Alb.N X := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (u.coords ++ [])))) poly_shear01_N
  simp only [alb_map_N hE, alb_map_shear01 hE, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem albShear10_N (u : Oct Int) (X : Alb Int) : Alb.N (albShear10 u X) = Alb.N X := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (u.coords ++ [])))) poly_shear10_N
  simp only [alb_map_N hE, alb_map_shear10 hE, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem albShear01_10_T (u : Oct Int) (X Y : Alb Int) :
    Alb.T (albShear01 u X) (albShear10 (-(Oct.conj u)) Y) = Alb.T X Y := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (u.coords ++ []))))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ (u.coords ++ []))))) poly_shear01_10_T
  simp only [alb_map_T hE, alb_map_shear01 hE, alb_map_shear10 hE, oct_map_neg hE,
    oct_map_conj hE, alb_vars_map_0, alb_vars_map_27, oct_vars_map_54] at h
  exact h

theorem albShear01_sharp (u : Oct Int) (X : Alb Int) :
    Alb.sharp (albShear01 u X) = albShear10 (-(Oct.conj u)) (Alb.sharp X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_shear01_sharp
  simp only [alb_map_sharp hE, alb_map_shear01 hE, alb_map_shear10 hE, oct_map_neg hE,
    oct_map_conj hE, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem albShear10_sharp (u : Oct Int) (X : Alb Int) :
    Alb.sharp (albShear10 u X) = albShear01 (-(Oct.conj u)) (Alb.sharp X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_shear10_sharp
  simp only [alb_map_sharp hE, alb_map_shear01 hE, alb_map_shear10 hE, oct_map_neg hE,
    oct_map_conj hE, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem dual_shear01 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear01 u) (albShear10 (-(Oct.conj u))) where
  g_add := albShear01_add u
  g_smul := albShear01_smul u
  gd_add := albShear10_add (-(Oct.conj u))
  gd_smul := albShear10_smul (-(Oct.conj u))
  N_g := albShear01_N u
  N_gd := albShear10_N (-(Oct.conj u))
  T_dual := albShear01_10_T u
  sharp_g := albShear01_sharp u
  sharp_gd X := by
    dsimp only [albertCubicNormData]
    rw [albShear10_sharp, oct_neg_conj_neg_conj]

theorem dual_shear10 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear10 u) (albShear01 (-(Oct.conj u))) := by
  have hs := cubic_dual_pair_symm albert_cubic_norm_laws (dual_shear01 (-(Oct.conj u)))
  rw [oct_neg_conj_neg_conj] at hs
  exact hs

theorem albShear12_eq_conj (u : Oct Int) (X : Alb Int) :
    albShear12 u X = albPerm132 (albShear01 u (albPerm123 X)) := by
  cases X
  rfl

theorem albShear21_eq_conj (u : Oct Int) (X : Alb Int) :
    albShear21 u X = albPerm132 (albShear10 u (albPerm123 X)) := by
  cases X
  rfl

theorem albShear20_eq_conj (u : Oct Int) (X : Alb Int) :
    albShear20 u X = albPerm123 (albShear01 u (albPerm132 X)) := by
  cases X
  rfl

theorem albShear02_eq_conj (u : Oct Int) (X : Alb Int) :
    albShear02 u X = albPerm123 (albShear10 u (albPerm132 X)) := by
  cases X
  rfl

theorem albShear20_eq_conj12 (u : Oct Int) (X : Alb Int) :
    albShear20 u X = albPerm132 (albShear12 u (albPerm123 X)) := by
  cases X
  rfl

theorem albShear10_eq_conj02 (u : Oct Int) (X : Alb Int) :
    albShear10 u X = albPerm132 (albShear02 u (albPerm123 X)) := by
  cases X
  rfl

theorem albShear01_eq_conj12 (u : Oct Int) (X : Alb Int) :
    albShear01 u X = albPerm123 (albShear12 u (albPerm132 X)) := by
  cases X
  rfl

theorem albShear21_eq_conj02 (u : Oct Int) (X : Alb Int) :
    albShear21 u X = albPerm123 (albShear02 u (albPerm132 X)) := by
  cases X
  rfl

theorem dual_shear12 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear12 u) (albShear21 (-(Oct.conj u))) := by
  have hcomp := cubic_dual_pair_comp dual_perm132 (cubic_dual_pair_comp (dual_shear01 u) dual_perm123)
  have hg : (fun X : Alb Int => albPerm132 (albShear01 u (albPerm123 X))) = albShear12 u := by
    funext X
    exact (albShear12_eq_conj u X).symm
  have hgd :
      (fun X : Alb Int => albPerm132 (albShear10 (-(Oct.conj u)) (albPerm123 X))) =
        albShear21 (-(Oct.conj u)) := by
    funext X
    exact (albShear21_eq_conj (-(Oct.conj u)) X).symm
  rw [hg, hgd] at hcomp
  exact hcomp

theorem dual_shear21 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear21 u) (albShear12 (-(Oct.conj u))) := by
  have hcomp := cubic_dual_pair_comp dual_perm132 (cubic_dual_pair_comp (dual_shear10 u) dual_perm123)
  have hg : (fun X : Alb Int => albPerm132 (albShear10 u (albPerm123 X))) = albShear21 u := by
    funext X
    exact (albShear21_eq_conj u X).symm
  have hgd :
      (fun X : Alb Int => albPerm132 (albShear01 (-(Oct.conj u)) (albPerm123 X))) =
        albShear12 (-(Oct.conj u)) := by
    funext X
    exact (albShear12_eq_conj (-(Oct.conj u)) X).symm
  rw [hg, hgd] at hcomp
  exact hcomp

theorem dual_shear20 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear20 u) (albShear02 (-(Oct.conj u))) := by
  have hcomp := cubic_dual_pair_comp dual_perm123 (cubic_dual_pair_comp (dual_shear01 u) dual_perm132)
  have hg : (fun X : Alb Int => albPerm123 (albShear01 u (albPerm132 X))) = albShear20 u := by
    funext X
    exact (albShear20_eq_conj u X).symm
  have hgd :
      (fun X : Alb Int => albPerm123 (albShear10 (-(Oct.conj u)) (albPerm132 X))) =
        albShear02 (-(Oct.conj u)) := by
    funext X
    exact (albShear02_eq_conj (-(Oct.conj u)) X).symm
  rw [hg, hgd] at hcomp
  exact hcomp

theorem dual_shear02 (u : Oct Int) :
    IsCubicDualPair albertCubicNormData (albShear02 u) (albShear20 (-(Oct.conj u))) := by
  have hcomp := cubic_dual_pair_comp dual_perm123 (cubic_dual_pair_comp (dual_shear10 u) dual_perm132)
  have hg : (fun X : Alb Int => albPerm123 (albShear10 u (albPerm132 X))) = albShear02 u := by
    funext X
    exact (albShear02_eq_conj u X).symm
  have hgd :
      (fun X : Alb Int => albPerm123 (albShear01 (-(Oct.conj u)) (albPerm132 X))) =
        albShear20 (-(Oct.conj u)) := by
    funext X
    exact (albShear20_eq_conj (-(Oct.conj u)) X).symm
  rw [hg, hgd] at hcomp
  exact hcomp

alb_poly_identity poly_shear01_comp :
  (albShear01 (Oct.vars 27) (albShear01 (Oct.vars 35) (Alb.vars 0)))
  = (albShear01 (Oct.vars 27 + Oct.vars 35) (Alb.vars 0))

alb_poly_identity poly_shear10_comp :
  (albShear10 (Oct.vars 27) (albShear10 (Oct.vars 35) (Alb.vars 0)))
  = (albShear10 (Oct.vars 27 + Oct.vars 35) (Alb.vars 0))

alb_poly_identity poly_shear01_zero :
  (albShear01 (Ops.zero : Oct Poly) (Alb.vars 0)) = (Alb.vars 0)

alb_poly_identity poly_shear10_zero :
  (albShear10 (Ops.zero : Oct Poly) (Alb.vars 0)) = (Alb.vars 0)

alb_poly_identity poly_shear_comm_01_12 :
  (albShear01 (Oct.vars 27)
    (albShear12 (Oct.vars 35)
      (albShear01 (-(Oct.vars 27))
        (albShear12 (-(Oct.vars 35)) (Alb.vars 0)))))
  = (albShear02 (Oct.vars 27 * Oct.vars 35) (Alb.vars 0))

theorem albShear01_comp (u v : Oct Int) (X : Alb Int) :
    albShear01 u (albShear01 v X) = albShear01 (u + v) X := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ (v.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (v.coords ++ [])))))) poly_shear01_comp
  simp only [alb_map_shear01 hE, oct_map_add hE, alb_vars_map_0, oct_vars_map_27, oct_vars_map_35] at h
  exact h

theorem albShear10_comp (u v : Oct Int) (X : Alb Int) :
    albShear10 u (albShear10 v X) = albShear10 (u + v) X := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ (v.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (v.coords ++ [])))))) poly_shear10_comp
  simp only [alb_map_shear10 hE, oct_map_add hE, alb_vars_map_0, oct_vars_map_27, oct_vars_map_35] at h
  exact h

theorem albShear12_comp (u v : Oct Int) (X : Alb Int) :
    albShear12 u (albShear12 v X) = albShear12 (u + v) X := by
  change albPerm132 (albShear01 u (albPerm123 (albPerm132 (albShear01 v (albPerm123 X))))) =
    albPerm132 (albShear01 (u + v) (albPerm123 X))
  rw [albPerm123_132, albShear01_comp]

theorem albShear21_comp (u v : Oct Int) (X : Alb Int) :
    albShear21 u (albShear21 v X) = albShear21 (u + v) X := by
  change albPerm132 (albShear10 u (albPerm123 (albPerm132 (albShear10 v (albPerm123 X))))) =
    albPerm132 (albShear10 (u + v) (albPerm123 X))
  rw [albPerm123_132, albShear10_comp]

theorem albShear20_comp (u v : Oct Int) (X : Alb Int) :
    albShear20 u (albShear20 v X) = albShear20 (u + v) X := by
  change albPerm123 (albShear01 u (albPerm132 (albPerm123 (albShear01 v (albPerm132 X))))) =
    albPerm123 (albShear01 (u + v) (albPerm132 X))
  rw [albPerm132_123, albShear01_comp]

theorem albShear02_comp (u v : Oct Int) (X : Alb Int) :
    albShear02 u (albShear02 v X) = albShear02 (u + v) X := by
  change albPerm123 (albShear10 u (albPerm132 (albPerm123 (albShear10 v (albPerm132 X))))) =
    albPerm123 (albShear10 (u + v) (albPerm132 X))
  rw [albPerm132_123, albShear10_comp]

theorem albShear01_zero (X : Alb Int) : albShear01 Ops.zero X = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_shear01_zero
  simp only [alb_map_shear01 hE, oct_map_zero hE, alb_vars_map_0] at h
  exact h

theorem albShear10_zero (X : Alb Int) : albShear10 Ops.zero X = X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_shear10_zero
  simp only [alb_map_shear10 hE, oct_map_zero hE, alb_vars_map_0] at h
  exact h

theorem albShear12_zero (X : Alb Int) : albShear12 Ops.zero X = X := by
  change albPerm132 (albShear01 Ops.zero (albPerm123 X)) = X
  rw [albShear01_zero, albPerm132_123]

theorem albShear21_zero (X : Alb Int) : albShear21 Ops.zero X = X := by
  change albPerm132 (albShear10 Ops.zero (albPerm123 X)) = X
  rw [albShear10_zero, albPerm132_123]

theorem albShear20_zero (X : Alb Int) : albShear20 Ops.zero X = X := by
  change albPerm123 (albShear01 Ops.zero (albPerm132 X)) = X
  rw [albShear01_zero, albPerm123_132]

theorem albShear02_zero (X : Alb Int) : albShear02 Ops.zero X = X := by
  change albPerm123 (albShear10 Ops.zero (albPerm132 X)) = X
  rw [albShear10_zero, albPerm123_132]

theorem albShear_comm_01_12 (u v : Oct Int) (X : Alb Int) :
    albShear01 u (albShear12 v (albShear01 (-u) (albShear12 (-v) X))) = albShear02 (u * v) X := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ (v.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (v.coords ++ [])))))) poly_shear_comm_01_12
  simp only [alb_map_shear01 hE, alb_map_shear12 hE, alb_map_shear02 hE,
    oct_map_neg hE, oct_map_mul hE, alb_vars_map_0, oct_vars_map_27, oct_vars_map_35] at h
  exact h

theorem albShear_comm_12_20 (u v : Oct Int) (X : Alb Int) :
    albShear12 u (albShear20 v (albShear12 (-u) (albShear20 (-v) X))) = albShear10 (u * v) X := by
  rw [albShear20_eq_conj12 (-v), albShear12_eq_conj (-u), albPerm123_132,
      albShear20_eq_conj12 v, albPerm123_132, albShear12_eq_conj u, albPerm123_132,
      albShear_comm_01_12, ← albShear10_eq_conj02]

theorem albShear_comm_20_01 (u v : Oct Int) (X : Alb Int) :
    albShear20 u (albShear01 v (albShear20 (-u) (albShear01 (-v) X))) = albShear21 (u * v) X := by
  rw [albShear01_eq_conj12 (-v), albShear20_eq_conj (-u), albPerm132_123,
      albShear01_eq_conj12 v, albPerm132_123, albShear20_eq_conj u, albPerm132_123,
      albShear_comm_01_12, ← albShear21_eq_conj02]

mat_poly_identity poly_mat_shear01_L :
  ((elemMat01R (polyConst 1) (Oct.vars 27) * Alb.toMat (Alb.vars 0))
    * Mat3.conjT (elemMat01R (polyConst 1) (Oct.vars 27)))
  = (Alb.toMat (albShear01 (Oct.vars 27) (Alb.vars 0)))

mat_poly_identity poly_mat_shear01_R :
  (elemMat01R (polyConst 1) (Oct.vars 27)
    * (Alb.toMat (Alb.vars 0) * Mat3.conjT (elemMat01R (polyConst 1) (Oct.vars 27))))
  = (Alb.toMat (albShear01 (Oct.vars 27) (Alb.vars 0)))

mat_poly_identity poly_mat_shear10_L :
  ((elemMat10R (polyConst 1) (Oct.vars 27) * Alb.toMat (Alb.vars 0))
    * Mat3.conjT (elemMat10R (polyConst 1) (Oct.vars 27)))
  = (Alb.toMat (albShear10 (Oct.vars 27) (Alb.vars 0)))

mat_poly_identity poly_mat_shear10_R :
  (elemMat10R (polyConst 1) (Oct.vars 27)
    * (Alb.toMat (Alb.vars 0) * Mat3.conjT (elemMat10R (polyConst 1) (Oct.vars 27))))
  = (Alb.toMat (albShear10 (Oct.vars 27) (Alb.vars 0)))

def matCycle123 {R : Type} (P : Mat3 R) : Mat3 R :=
  ⟨P.a22, P.a23, P.a21, P.a32, P.a33, P.a31, P.a12, P.a13, P.a11⟩

def matCycle132 {R : Type} (P : Mat3 R) : Mat3 R :=
  ⟨P.a33, P.a31, P.a32, P.a13, P.a11, P.a12, P.a23, P.a21, P.a22⟩

theorem matCycle132_mul (P Q : Mat3 Int) :
    matCycle132 (P * Q) = matCycle132 P * matCycle132 Q :=
  mat_ext
    (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _)
    (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _)
    (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _) (oct_cycle3_132 _ _ _)

theorem matCycle123_mul (P Q : Mat3 Int) :
    matCycle123 (P * Q) = matCycle123 P * matCycle123 Q :=
  mat_ext
    (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _)
    (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _)
    (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _) (oct_cycle3_123 _ _ _)

theorem mat_shear01_L (u : Oct Int) (X : Alb Int) :
    (elemMat01 u * Alb.toMat X) * Mat3.conjT (elemMat01 u) = Alb.toMat (albShear01 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_mat_shear01_L
  simp only [mat_map_mul hE, mat_map_conjT hE, mat_map_elem01R hE, alb_map_toMat hE,
    alb_map_shear01 hE, eval_polyConst, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem mat_shear01_R (u : Oct Int) (X : Alb Int) :
    elemMat01 u * (Alb.toMat X * Mat3.conjT (elemMat01 u)) = Alb.toMat (albShear01 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_mat_shear01_R
  simp only [mat_map_mul hE, mat_map_conjT hE, mat_map_elem01R hE, alb_map_toMat hE,
    alb_map_shear01 hE, eval_polyConst, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem mat_shear10_L (u : Oct Int) (X : Alb Int) :
    (elemMat10 u * Alb.toMat X) * Mat3.conjT (elemMat10 u) = Alb.toMat (albShear10 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_mat_shear10_L
  simp only [mat_map_mul hE, mat_map_conjT hE, mat_map_elem10R hE, alb_map_toMat hE,
    alb_map_shear10 hE, eval_polyConst, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem mat_shear10_R (u : Oct Int) (X : Alb Int) :
    elemMat10 u * (Alb.toMat X * Mat3.conjT (elemMat10 u)) = Alb.toMat (albShear10 u X) := by
  have hE := eval_isHom (env (X.coords ++ (u.coords ++ [])))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ (u.coords ++ []))))) poly_mat_shear10_R
  simp only [mat_map_mul hE, mat_map_conjT hE, mat_map_elem10R hE, alb_map_toMat hE,
    alb_map_shear10 hE, eval_polyConst, alb_vars_map_0, oct_vars_map_27] at h
  exact h

theorem mat_shear12_L (u : Oct Int) (X : Alb Int) :
    (elemMat12 u * Alb.toMat X) * Mat3.conjT (elemMat12 u) = Alb.toMat (albShear12 u X) := by
  have h := congrArg matCycle132 (mat_shear01_L u (albPerm123 X))
  rw [matCycle132_mul, matCycle132_mul] at h
  exact h

theorem mat_shear12_R (u : Oct Int) (X : Alb Int) :
    elemMat12 u * (Alb.toMat X * Mat3.conjT (elemMat12 u)) = Alb.toMat (albShear12 u X) := by
  have h := congrArg matCycle132 (mat_shear01_R u (albPerm123 X))
  rw [matCycle132_mul, matCycle132_mul] at h
  exact h

theorem mat_shear21_L (u : Oct Int) (X : Alb Int) :
    (elemMat21 u * Alb.toMat X) * Mat3.conjT (elemMat21 u) = Alb.toMat (albShear21 u X) := by
  have h := congrArg matCycle132 (mat_shear10_L u (albPerm123 X))
  rw [matCycle132_mul, matCycle132_mul] at h
  exact h

theorem mat_shear21_R (u : Oct Int) (X : Alb Int) :
    elemMat21 u * (Alb.toMat X * Mat3.conjT (elemMat21 u)) = Alb.toMat (albShear21 u X) := by
  have h := congrArg matCycle132 (mat_shear10_R u (albPerm123 X))
  rw [matCycle132_mul, matCycle132_mul] at h
  exact h

theorem mat_shear20_L (u : Oct Int) (X : Alb Int) :
    (elemMat20 u * Alb.toMat X) * Mat3.conjT (elemMat20 u) = Alb.toMat (albShear20 u X) := by
  have h := congrArg matCycle123 (mat_shear01_L u (albPerm132 X))
  rw [matCycle123_mul, matCycle123_mul] at h
  exact h

theorem mat_shear20_R (u : Oct Int) (X : Alb Int) :
    elemMat20 u * (Alb.toMat X * Mat3.conjT (elemMat20 u)) = Alb.toMat (albShear20 u X) := by
  have h := congrArg matCycle123 (mat_shear01_R u (albPerm132 X))
  rw [matCycle123_mul, matCycle123_mul] at h
  exact h

theorem mat_shear02_L (u : Oct Int) (X : Alb Int) :
    (elemMat02 u * Alb.toMat X) * Mat3.conjT (elemMat02 u) = Alb.toMat (albShear02 u X) := by
  have h := congrArg matCycle123 (mat_shear10_L u (albPerm132 X))
  rw [matCycle123_mul, matCycle123_mul] at h
  exact h

theorem mat_shear02_R (u : Oct Int) (X : Alb Int) :
    elemMat02 u * (Alb.toMat X * Mat3.conjT (elemMat02 u)) = Alb.toMat (albShear02 u X) := by
  have h := congrArg matCycle123 (mat_shear10_R u (albPerm132 X))
  rw [matCycle123_mul, matCycle123_mul] at h
  exact h

oct_poly_identity poly_triality_step1 :
  (((Oct.vars 0 * Oct.vars 8) * Oct.vars 0) * (Oct.conj (Oct.vars 0) * Oct.vars 16))
  = (Oct.smul (Oct.nrm (Oct.vars 0)) (Oct.vars 0 * (Oct.vars 8 * Oct.vars 16)))

oct_poly_identity poly_oct_smul_mul_left :
  (Oct.smul (Poly.var 16) (Oct.vars 0) * Oct.vars 8)
  = (Oct.smul (Poly.var 16) (Oct.vars 0 * Oct.vars 8))

theorem poly_triality_step2 :
    Oct.re ((Oct.vars 0 * Oct.vars 8) * (Oct.vars 16 * Oct.conj (Oct.vars 0)))
      = Oct.nrm (Oct.vars 0) * Oct.re (Oct.vars 8 * Oct.vars 16) := by
  decide +kernel

theorem oct_triality_step1 (u x1 x2 : Oct Int) :
    ((u * x1) * u) * (Oct.conj u * x2) = Oct.smul (Oct.nrm u) (u * (x1 * x2)) := by
  have hE := eval_isHom (env (u.coords ++ (x1.coords ++ (x2.coords ++ []))))
  have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ (x1.coords ++ (x2.coords ++ [])))))) poly_triality_step1
  simp only [oct_map_mul hE, oct_map_conj hE, oct_map_smul hE, oct_map_nrm hE,
    oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

theorem oct_smul_mul_left (r : Int) (x y : Oct Int) :
    Oct.smul r x * y = Oct.smul r (x * y) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ (r :: []))))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ (r :: [])))))) poly_oct_smul_mul_left
  simp only [oct_map_mul hE, oct_map_smul hE, env_var_16, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_triality_step2 (u y x3 : Oct Int) :
    Oct.re ((u * y) * (x3 * Oct.conj u)) = Oct.nrm u * Oct.re (y * x3) := by
  have hE := eval_isHom (env (u.coords ++ (y.coords ++ (x3.coords ++ []))))
  have h := congrArg (Poly.eval (env (u.coords ++ (y.coords ++ (x3.coords ++ []))))) poly_triality_step2
  simp only [oct_map_re (f := Poly.eval _), oct_map_mul hE, oct_map_conj hE, hE.mul,
    oct_map_nrm hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

theorem alb_triality_sim_N (u : Oct Int) (X : Alb Int) :
    Alb.N (albTrialitySim u X) = (Oct.nrm u * Oct.nrm u) * Alb.N X := by
  have hn1 : Oct.nrm ((u * X.x1) * u) = (Oct.nrm u * Oct.nrm X.x1) * Oct.nrm u := by
    rw [oct_nrm_mul, oct_nrm_mul]
  have hn2 : Oct.nrm (Oct.conj u * X.x2) = Oct.nrm u * Oct.nrm X.x2 := by
    rw [oct_nrm_mul, oct_nrm_conj]
  have hn3 : Oct.nrm (X.x3 * Oct.conj u) = Oct.nrm X.x3 * Oct.nrm u := by
    rw [oct_nrm_mul, oct_nrm_conj]
  have hre : Oct.re ((((u * X.x1) * u) * (Oct.conj u * X.x2)) * (X.x3 * Oct.conj u)) =
      Oct.nrm u * (Oct.nrm u * Oct.re ((X.x1 * X.x2) * X.x3)) := by
    rw [oct_triality_step1, oct_smul_mul_left]
    show Oct.nrm u * Oct.re ((u * (X.x1 * X.x2)) * (X.x3 * Oct.conj u)) = _
    rw [oct_triality_step2]
  simp only [Alb.N, albTrialitySim, hn1, hn2, hn3, hre]
  int_ring

alb_poly_identity poly_spin8_add :
  (albSpin8 (Oct.vars 54) (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (albSpin8 (Oct.vars 54) (Alb.vars 0)) (albSpin8 (Oct.vars 54) (Alb.vars 27)))

alb_poly_identity poly_spin8_smul :
  (albSpin8 (Oct.vars 27) (Alb.smul (Poly.var 35) (Alb.vars 0)))
  = (Alb.smul (Poly.var 35) (albSpin8 (Oct.vars 27) (Alb.vars 0)))

theorem poly_dot_spin1 :
    Oct.dot ((Oct.vars 0 * Oct.vars 8) * Oct.vars 0) ((Oct.vars 0 * Oct.vars 16) * Oct.vars 0)
      = (Oct.nrm (Oct.vars 0) * Oct.nrm (Oct.vars 0)) * Oct.dot (Oct.vars 8) (Oct.vars 16) := by
  decide +kernel

theorem poly_dot_spin2 :
    Oct.dot (Oct.conj (Oct.vars 0) * Oct.vars 8) (Oct.conj (Oct.vars 0) * Oct.vars 16)
      = Oct.nrm (Oct.vars 0) * Oct.dot (Oct.vars 8) (Oct.vars 16) := by
  decide +kernel

theorem poly_dot_spin3 :
    Oct.dot (Oct.vars 8 * Oct.conj (Oct.vars 0)) (Oct.vars 16 * Oct.conj (Oct.vars 0))
      = Oct.nrm (Oct.vars 0) * Oct.dot (Oct.vars 8) (Oct.vars 16) := by
  decide +kernel

oct_poly_identity poly_sharp_spin1 :
  (Oct.conj ((Oct.conj (Oct.vars 0) * Oct.vars 8) * (Oct.vars 16 * Oct.conj (Oct.vars 0))))
  = ((Oct.vars 0 * Oct.conj (Oct.vars 8 * Oct.vars 16)) * Oct.vars 0)

oct_poly_identity poly_sharp_spin2 :
  (Oct.conj ((Oct.vars 8 * Oct.conj (Oct.vars 0)) * ((Oct.vars 0 * Oct.vars 16) * Oct.vars 0)))
  = (Oct.smul (Oct.nrm (Oct.vars 0)) (Oct.conj (Oct.vars 0) * Oct.conj (Oct.vars 8 * Oct.vars 16)))

oct_poly_identity poly_sharp_spin3 :
  (Oct.conj (((Oct.vars 0 * Oct.vars 8) * Oct.vars 0) * (Oct.conj (Oct.vars 0) * Oct.vars 16)))
  = (Oct.smul (Oct.nrm (Oct.vars 0)) (Oct.conj (Oct.vars 8 * Oct.vars 16) * Oct.conj (Oct.vars 0)))

oct_poly_identity poly_sub_spin1 :
  ((Oct.vars 0 * (Oct.vars 8 - Oct.smul (Poly.var 24) (Oct.vars 16))) * Oct.vars 0)
  = (((Oct.vars 0 * Oct.vars 8) * Oct.vars 0)
      - Oct.smul (Poly.var 24) ((Oct.vars 0 * Oct.vars 16) * Oct.vars 0))

oct_poly_identity poly_sub_spin2 :
  (Oct.conj (Oct.vars 0) * (Oct.vars 8 - Oct.smul (Poly.var 24) (Oct.vars 16)))
  = ((Oct.conj (Oct.vars 0) * Oct.vars 8)
      - Oct.smul (Poly.var 24) (Oct.conj (Oct.vars 0) * Oct.vars 16))

oct_poly_identity poly_sub_spin3 :
  ((Oct.vars 8 - Oct.smul (Poly.var 24) (Oct.vars 16)) * Oct.conj (Oct.vars 0))
  = ((Oct.vars 8 * Oct.conj (Oct.vars 0))
      - Oct.smul (Poly.var 24) (Oct.vars 16 * Oct.conj (Oct.vars 0)))

oct_poly_identity poly_inv_spin1 :
  ((Oct.conj (Oct.vars 0) * ((Oct.vars 0 * Oct.vars 8) * Oct.vars 0)) * Oct.conj (Oct.vars 0))
  = (Oct.smul (Oct.nrm (Oct.vars 0) * Oct.nrm (Oct.vars 0)) (Oct.vars 8))

oct_poly_identity poly_inv_spin2 :
  (Oct.vars 0 * (Oct.conj (Oct.vars 0) * Oct.vars 8))
  = (Oct.smul (Oct.nrm (Oct.vars 0)) (Oct.vars 8))

oct_poly_identity poly_inv_spin3 :
  ((Oct.vars 8 * Oct.conj (Oct.vars 0)) * Oct.vars 0)
  = (Oct.smul (Oct.nrm (Oct.vars 0)) (Oct.vars 8))

theorem env_var_24_oct3 (u x y : Oct Int) (t : Int) (l : List Int) :
    Poly.eval (env (u.coords ++ (x.coords ++ (y.coords ++ (t :: l))))) (Poly.var 24) = t := by
  rw [eval_var]
  rfl

theorem dual_and_inv_spin8 (u : Oct Int) (hu : Oct.nrm u = 1) :
    IsCubicDualPair albertCubicNormData (albSpin8 u) (albSpin8 u) ∧
    (∀ X : Alb Int,
      albSpin8 (Oct.conj u) (albSpin8 u X) = X ∧
      albSpin8 u (albSpin8 (Oct.conj u) X) = X) := by
  have hadd : ∀ X Y : Alb Int, albSpin8 u (Alb.add X Y) = Alb.add (albSpin8 u X) (albSpin8 u Y) := by
    intro X Y
    have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (u.coords ++ []))))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (u.coords ++ [])))))) poly_spin8_add
    simp only [alb_map_spin8 hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27, oct_vars_map_54] at h
    exact h
  have hsmul : ∀ t : Int, ∀ X : Alb Int, albSpin8 u (Alb.smul t X) = Alb.smul t (albSpin8 u X) := by
    intro t X
    have hE := eval_isHom (env (X.coords ++ (u.coords ++ (t :: []))))
    have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (u.coords ++ (t :: [])))))) poly_spin8_smul
    simp only [alb_map_spin8 hE, alb_map_smul hE, env_var_35, alb_vars_map_0, oct_vars_map_27] at h
    exact h
  have hN : ∀ X : Alb Int, Alb.N (albSpin8 u X) = Alb.N X := by
    intro X
    have hts : albTrialitySim u X = albSpin8 u X := by
      simp only [albTrialitySim, albSpin8, hu, Int.one_mul]
    have hsim := alb_triality_sim_N u X
    rw [hts, hu, Int.one_mul, Int.one_mul] at hsim
    exact hsim
  have hT : ∀ X Y : Alb Int, Alb.T (albSpin8 u X) (albSpin8 u Y) = Alb.T X Y := by
    intro X Y
    have hd1 : Oct.dot ((u * X.x1) * u) ((u * Y.x1) * u) = Oct.dot X.x1 Y.x1 := by
      have hE := eval_isHom (env (u.coords ++ (X.x1.coords ++ (Y.x1.coords ++ []))))
      have h := congrArg (Poly.eval (env (u.coords ++ (X.x1.coords ++ (Y.x1.coords ++ []))))) poly_dot_spin1
      simp only [oct_map_dot hE, oct_map_mul hE, hE.mul, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      rw [h, hu, Int.one_mul, Int.one_mul]
    have hd2 : Oct.dot (Oct.conj u * X.x2) (Oct.conj u * Y.x2) = Oct.dot X.x2 Y.x2 := by
      have hE := eval_isHom (env (u.coords ++ (X.x2.coords ++ (Y.x2.coords ++ []))))
      have h := congrArg (Poly.eval (env (u.coords ++ (X.x2.coords ++ (Y.x2.coords ++ []))))) poly_dot_spin2
      simp only [oct_map_dot hE, oct_map_mul hE, oct_map_conj hE, hE.mul, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      rw [h, hu, Int.one_mul]
    have hd3 : Oct.dot (X.x3 * Oct.conj u) (Y.x3 * Oct.conj u) = Oct.dot X.x3 Y.x3 := by
      have hE := eval_isHom (env (u.coords ++ (X.x3.coords ++ (Y.x3.coords ++ []))))
      have h := congrArg (Poly.eval (env (u.coords ++ (X.x3.coords ++ (Y.x3.coords ++ []))))) poly_dot_spin3
      simp only [oct_map_dot hE, oct_map_mul hE, oct_map_conj hE, hE.mul, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      rw [h, hu, Int.one_mul]
    simp only [Alb.T, albSpin8, hd1, hd2, hd3]
  have hsh : ∀ X : Alb Int, Alb.sharp (albSpin8 u X) = albSpin8 u (Alb.sharp X) := by
    intro X
    have hn1 : Oct.nrm ((u * X.x1) * u) = Oct.nrm X.x1 := by
      rw [oct_nrm_mul, oct_nrm_mul, hu, Int.one_mul, Int.mul_one]
    have hn2 : Oct.nrm (Oct.conj u * X.x2) = Oct.nrm X.x2 := by
      rw [oct_nrm_mul, oct_nrm_conj, hu, Int.one_mul]
    have hn3 : Oct.nrm (X.x3 * Oct.conj u) = Oct.nrm X.x3 := by
      rw [oct_nrm_mul, oct_nrm_conj, hu, Int.mul_one]
    have hc1 : Oct.conj ((Oct.conj u * X.x2) * (X.x3 * Oct.conj u)) = (u * Oct.conj (X.x2 * X.x3)) * u := by
      have hE := eval_isHom (env (u.coords ++ (X.x2.coords ++ (X.x3.coords ++ []))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ (X.x2.coords ++ (X.x3.coords ++ [])))))) poly_sharp_spin1
      simp only [oct_map_conj hE, oct_map_mul hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      exact h
    have hc2 : Oct.conj ((X.x3 * Oct.conj u) * ((u * X.x1) * u)) = Oct.conj u * Oct.conj (X.x3 * X.x1) := by
      have hE := eval_isHom (env (u.coords ++ (X.x3.coords ++ (X.x1.coords ++ []))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ (X.x3.coords ++ (X.x1.coords ++ [])))))) poly_sharp_spin2
      simp only [oct_map_conj hE, oct_map_mul hE, oct_map_smul hE, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      rw [h, hu, oct_smul_one]
    have hc3 : Oct.conj (((u * X.x1) * u) * (Oct.conj u * X.x2)) = Oct.conj (X.x1 * X.x2) * Oct.conj u := by
      have hE := eval_isHom (env (u.coords ++ (X.x1.coords ++ (X.x2.coords ++ []))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ (X.x1.coords ++ (X.x2.coords ++ [])))))) poly_sharp_spin3
      simp only [oct_map_conj hE, oct_map_mul hE, oct_map_smul hE, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      rw [h, hu, oct_smul_one]
    have hs1 : (u * (Oct.conj (X.x2 * X.x3) - Oct.smul X.e1 X.x1)) * u =
        ((u * Oct.conj (X.x2 * X.x3)) * u) - Oct.smul X.e1 ((u * X.x1) * u) := by
      have hE := eval_isHom (env (u.coords ++ ((Oct.conj (X.x2 * X.x3)).coords ++ (X.x1.coords ++ (X.e1 :: [])))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ ((Oct.conj (X.x2 * X.x3)).coords ++ (X.x1.coords ++ (X.e1 :: []))))))) poly_sub_spin1
      simp only [oct_map_mul hE, oct_map_sub hE, oct_map_smul hE, env_var_24_oct3,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      exact h
    have hs2 : Oct.conj u * (Oct.conj (X.x3 * X.x1) - Oct.smul X.e2 X.x2) =
        (Oct.conj u * Oct.conj (X.x3 * X.x1)) - Oct.smul X.e2 (Oct.conj u * X.x2) := by
      have hE := eval_isHom (env (u.coords ++ ((Oct.conj (X.x3 * X.x1)).coords ++ (X.x2.coords ++ (X.e2 :: [])))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ ((Oct.conj (X.x3 * X.x1)).coords ++ (X.x2.coords ++ (X.e2 :: []))))))) poly_sub_spin2
      simp only [oct_map_mul hE, oct_map_conj hE, oct_map_sub hE, oct_map_smul hE, env_var_24_oct3,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      exact h
    have hs3 : (Oct.conj (X.x1 * X.x2) - Oct.smul X.e3 X.x3) * Oct.conj u =
        (Oct.conj (X.x1 * X.x2) * Oct.conj u) - Oct.smul X.e3 (X.x3 * Oct.conj u) := by
      have hE := eval_isHom (env (u.coords ++ ((Oct.conj (X.x1 * X.x2)).coords ++ (X.x3.coords ++ (X.e3 :: [])))))
      have h := congrArg (Oct.map (Poly.eval (env (u.coords ++ ((Oct.conj (X.x1 * X.x2)).coords ++ (X.x3.coords ++ (X.e3 :: []))))))) poly_sub_spin3
      simp only [oct_map_mul hE, oct_map_conj hE, oct_map_sub hE, oct_map_smul hE, env_var_24_oct3,
        oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
      exact h
    simp only [Alb.sharp, albSpin8, hn1, hn2, hn3, hc1, hc2, hc3, hs1, hs2, hs3]
  have hinv_for : ∀ w : Oct Int, Oct.nrm w = 1 → ∀ X : Alb Int, albSpin8 (Oct.conj w) (albSpin8 w X) = X := by
    intro w hw X
    have hi1 : (Oct.conj w * ((w * X.x1) * w)) * Oct.conj w = X.x1 := by
      have hE := eval_isHom (env (w.coords ++ (X.x1.coords ++ [])))
      have h := congrArg (Oct.map (Poly.eval (env (w.coords ++ (X.x1.coords ++ []))))) poly_inv_spin1
      simp only [oct_map_mul hE, oct_map_conj hE, oct_map_smul hE, hE.mul, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8] at h
      rw [h, hw, Int.one_mul, oct_smul_one]
    have hi2 : Oct.conj (Oct.conj w) * (Oct.conj w * X.x2) = X.x2 := by
      rw [oct_conj_conj]
      have hE := eval_isHom (env (w.coords ++ (X.x2.coords ++ [])))
      have h := congrArg (Oct.map (Poly.eval (env (w.coords ++ (X.x2.coords ++ []))))) poly_inv_spin2
      simp only [oct_map_mul hE, oct_map_conj hE, oct_map_smul hE, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8] at h
      rw [h, hw, oct_smul_one]
    have hi3 : (X.x3 * Oct.conj w) * Oct.conj (Oct.conj w) = X.x3 := by
      rw [oct_conj_conj]
      have hE := eval_isHom (env (w.coords ++ (X.x3.coords ++ [])))
      have h := congrArg (Oct.map (Poly.eval (env (w.coords ++ (X.x3.coords ++ []))))) poly_inv_spin3
      simp only [oct_map_mul hE, oct_map_conj hE, oct_map_smul hE, oct_map_nrm hE,
        oct_vars_map_0, oct_vars_map_8] at h
      rw [h, hw, oct_smul_one]
    cases X
    simp only [albSpin8, hi1, hi2, hi3]
  refine ⟨⟨hadd, hsmul, hadd, hsmul, hN, hN, hT, hsh, hsh⟩, fun X => ⟨hinv_for u hu X, ?_⟩⟩
  have huc : Oct.nrm (Oct.conj u) = 1 := by rw [oct_nrm_conj, hu]
  have h2 := hinv_for (Oct.conj u) huc X
  rw [oct_conj_conj] at h2
  exact h2

alb_poly_identity poly_cox_alb_add :
  (coxAlb (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (coxAlb (Alb.vars 0)) (coxAlb (Alb.vars 27)))

alb_poly_identity poly_cox_alb_sub :
  (coxAlb (Alb.sub (Alb.vars 0) (Alb.vars 27)))
  = (Alb.sub (coxAlb (Alb.vars 0)) (coxAlb (Alb.vars 27)))

theorem cox_alb_add (C D : Alb Int) : coxAlb (Alb.add C D) = Alb.add (coxAlb C) (coxAlb D) := by
  have hE := eval_isHom (env (C.coords ++ (D.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (C.coords ++ (D.coords ++ []))))) poly_cox_alb_add
  simp only [cox_map_alb hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem cox_alb_sub (C D : Alb Int) : coxAlb (Alb.sub C D) = Alb.sub (coxAlb C) (coxAlb D) := by
  have hE := eval_isHom (env (C.coords ++ (D.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (C.coords ++ (D.coords ++ []))))) poly_cox_alb_sub
  simp only [cox_map_alb hE, alb_map_sub hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_add_self_eq_smul2 (X : Alb Int) : Alb.add X X = Alb.smul 2 X := by
  have h := alb_add_smul 1 1 X
  rw [alb_smul_one] at h
  exact h.symm

theorem cox_alb_sharp2 (C : Alb Int) : Alb.sharp (coxAlb C) = Alb.smul 2 (coxAlb (coxSharp C)) := by
  rw [cox_alb_sharp, alb_add_self_eq_smul2]

theorem alb_smul2_inj (X Y : Alb Int) (h : Alb.smul 2 X = Alb.smul 2 Y) : X = Y := by
  apply alb_smul8_inj
  have h4 := congrArg (Alb.smul 4) h
  rw [← alb_smul_mul, ← alb_smul_mul] at h4
  exact h4

theorem cox_alb_cross (C D : Alb Int) :
    Alb.cross (coxAlb C) (coxAlb D) = Alb.smul 2 (coxAlb (coxCross C D)) := by
  have hs := alb_sharp_add (coxAlb C) (coxAlb D)
  have hm := alb_solve_mid (Alb.sharp (coxAlb C)) (Alb.cross (coxAlb C) (coxAlb D)) (Alb.sharp (coxAlb D))
  rw [← hs, ← cox_alb_add, cox_alb_sharp2, cox_alb_sharp2, cox_alb_sharp2,
    ← alb_smul_add, ← cox_alb_add, ← alb_smul_sub, ← cox_alb_sub] at hm
  exact hm.symm

theorem coxeter_cubic_module_laws : CubicModuleLaws coxeterCubicNormData where
  add_comm := alb_add_comm
  add_assoc := alb_add_assoc
  smul_one := alb_smul_one
  smul_mul := alb_smul_mul
  smul_add := alb_smul_add
  add_smul := alb_add_smul
  smul_zero_add := alb_smul_zero_add

theorem alb_T_smul_right (t : Int) (X Y : Alb Int) :
    Alb.T X (Alb.smul t Y) = t * Alb.T X Y :=
  T_smul_right albert_cubic_norm_laws t X Y

theorem alb_cross_smul_right (t : Int) (X Y : Alb Int) :
    Alb.cross X (Alb.smul t Y) = Alb.smul t (Alb.cross X Y) :=
  cross_smul_right albert_cubic_norm_laws t X Y

end DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZCore
