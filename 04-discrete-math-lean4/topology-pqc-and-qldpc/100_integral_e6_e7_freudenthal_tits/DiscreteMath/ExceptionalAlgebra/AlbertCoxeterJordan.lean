-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements
import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterOrder
import DiscreteMath.ExceptionalAlgebra.AlbertJordan
import DiscreteMath.ExceptionalAlgebra.IntRingNormalizer

namespace DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordan

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport
open DiscreteMath.ExceptionalAlgebra.AlbertOctonion
open DiscreteMath.ExceptionalAlgebra.AlbertJordan
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterOrder
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements

variable {R S : Type} [Ops R] [Ops S] {f : R → S}

theorem cox_map_tr (hf : IsHom f) (k : Oct R) : f (coxTr k) = coxTr (k.map f) := by
  simp only [coxTr, Oct.map, Quat.map, hf.add]

theorem cox_map_conj (hf : IsHom f) (k : Oct R) : (coxConj k).map f = coxConj (k.map f) := by
  simp only [coxConj, coxTr, Oct.map, Quat.map, hf.add, hf.sub, hf.neg]

theorem cox_map_alb (hf : IsHom f) (C : Alb R) : (coxAlb C).map f = coxAlb (C.map f) := by
  simp only [coxAlb, Alb.map, hf.add, cox_map_embed hf]

theorem cox_map_sharp (hf : IsHom f) (C : Alb R) : (coxSharp C).map f = coxSharp (C.map f) := by
  simp only [coxSharp, Alb.map, hf.sub, hf.mul, cox_map_Q hf, oct_map_sub hf, cox_map_conj hf,
    cox_map_mul hf, oct_map_smul hf]

theorem cox_map_N (hf : IsHom f) (C : Alb R) : f (coxN C) = coxN (C.map f) := by
  simp only [coxN, Alb.map, hf.add, hf.sub, hf.mul, cox_map_Q hf, cox_map_tr hf, cox_map_mul hf]

theorem cox_map_T (hf : IsHom f) (C D : Alb R) : f (coxT C D) = coxT (C.map f) (D.map f) := by
  simp only [coxT, Alb.map, hf.add, hf.mul, cox_map_gram hf]

alb_poly_identity poly_cox_sharp :
  (Alb.sharp (coxAlb (Alb.vars 0))) = (Alb.add (coxAlb (coxSharp (Alb.vars 0))) (coxAlb (coxSharp (Alb.vars 0))))

theorem poly_cox_N :
    Alb.N (coxAlb (Alb.vars 0))
      = ((coxN (Alb.vars 0) + coxN (Alb.vars 0)) + (coxN (Alb.vars 0) + coxN (Alb.vars 0)))
        + ((coxN (Alb.vars 0) + coxN (Alb.vars 0)) + (coxN (Alb.vars 0) + coxN (Alb.vars 0))) := by
  decide +kernel

theorem poly_cox_T :
    Alb.T (coxAlb (Alb.vars 0)) (coxAlb (Alb.vars 27))
      = (coxT (Alb.vars 0) (Alb.vars 27) + coxT (Alb.vars 0) (Alb.vars 27))
        + (coxT (Alb.vars 0) (Alb.vars 27) + coxT (Alb.vars 0) (Alb.vars 27)) := by
  decide +kernel

oct_poly_identity poly_cox_conj : (coxEmbed (coxConj (Oct.vars 0))) = (Oct.conj (coxEmbed (Oct.vars 0)))

theorem cox_alb_sharp (C : Alb Int) :
    Alb.sharp (coxAlb C) = Alb.add (coxAlb (coxSharp C)) (coxAlb (coxSharp C)) := by
  have hE := eval_isHom (env (C.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (C.coords ++ [])))) poly_cox_sharp
  simp only [alb_map_sharp hE, alb_map_add hE, cox_map_alb hE, cox_map_sharp hE, alb_vars_map_0] at h
  exact h

theorem cox_alb_N (C : Alb Int) : Alb.N (coxAlb C) = 8 * coxN C := by
  have hE := eval_isHom (env (C.coords ++ []))
  have h := congrArg (Poly.eval (env (C.coords ++ []))) poly_cox_N
  simp only [alb_map_N hE, hE.add, cox_map_alb hE, cox_map_N hE, alb_vars_map_0] at h
  rw [h]
  show coxN C + coxN C + (coxN C + coxN C) + (coxN C + coxN C + (coxN C + coxN C)) = 8 * coxN C
  omega

theorem cox_alb_T (C D : Alb Int) : Alb.T (coxAlb C) (coxAlb D) = 4 * coxT C D := by
  have hE := eval_isHom (env (C.coords ++ (D.coords ++ [])))
  have h := congrArg (Poly.eval (env (C.coords ++ (D.coords ++ [])))) poly_cox_T
  simp only [alb_map_T hE, hE.add, cox_map_alb hE, cox_map_T hE, alb_vars_map_0, alb_vars_map_27] at h
  rw [h]
  show coxT C D + coxT C D + (coxT C D + coxT C D) = 4 * coxT C D
  omega

theorem cox_conj (k : Oct Int) : coxEmbed (coxConj k) = Oct.conj (coxEmbed k) := by
  have hE := eval_isHom (env (k.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (k.coords ++ [])))) poly_cox_conj
  simp only [cox_map_embed hE, cox_map_conj hE, oct_map_conj hE, oct_vars_map_0] at h
  exact h

def polyConst (c : Int) : Poly := ⟨[([], c)]⟩

theorem eval_polyConst (ρ : Nat → Int) (c : Int) : (polyConst c).eval ρ = c := by
  show c * 1 + 0 = c
  rw [Int.mul_one, Int.add_zero]

alb_poly_identity poly_add8 :
  (Alb.add (Alb.add (Alb.add (Alb.vars 0) (Alb.vars 0)) (Alb.add (Alb.add (Alb.vars 0) (Alb.vars 0))
      (Alb.add (Alb.vars 0) (Alb.vars 0)))) (Alb.add (Alb.vars 0) (Alb.vars 0)))
  = (Alb.smul (polyConst 8) (Alb.vars 0))

alb_poly_identity poly_cox_scale :
  (coxAlb (Alb.smul (Poly.var 27) (Alb.vars 0))) = (Alb.smul (Poly.var 27) (coxAlb (Alb.vars 0)))

alb_poly_identity poly_smul_mul :
  (Alb.smul (Poly.var 27 * Poly.var 28) (Alb.vars 0)) = (Alb.smul (Poly.var 27) (Alb.smul (Poly.var 28) (Alb.vars 0)))

theorem alb_add8 (X : Alb Int) :
    Alb.add (Alb.add (Alb.add X X) (Alb.add (Alb.add X X) (Alb.add X X))) (Alb.add X X) = Alb.smul 8 X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_add8
  simp only [alb_map_add hE, alb_map_smul hE, eval_polyConst, alb_vars_map_0] at h
  exact h

theorem cox_alb_smul (t : Int) (C : Alb Int) : coxAlb (Alb.smul t C) = Alb.smul t (coxAlb C) := by
  have hE := eval_isHom (env (C.coords ++ (t :: [])))
  have h := congrArg (Alb.map (Poly.eval (env (C.coords ++ (t :: []))))) poly_cox_scale
  simp only [cox_map_alb hE, alb_map_smul hE, env_var_27, alb_vars_map_0] at h
  exact h

theorem env_var_28 (X : Alb Int) (t u : Int) (l : List Int) :
    Poly.eval (env (X.coords ++ (t :: u :: l))) (Poly.var 28) = u := by
  rw [eval_var]
  rfl

theorem alb_smul_mul (t u : Int) (X : Alb Int) : Alb.smul (t * u) X = Alb.smul t (Alb.smul u X) := by
  have hE := eval_isHom (env (X.coords ++ (t :: u :: [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (t :: u :: []))))) poly_smul_mul
  simp only [alb_map_smul hE, hE.mul, env_var_27, env_var_28, alb_vars_map_0] at h
  exact h

theorem alb_smul8_inj (X Y : Alb Int) (h : Alb.smul 8 X = Alb.smul 8 Y) : X = Y := by
  obtain ⟨a1, a2, a3, ⟨⟨a4, a5, a6, a7⟩, ⟨a8, a9, a10, a11⟩⟩, ⟨⟨a12, a13, a14, a15⟩, ⟨a16, a17, a18, a19⟩⟩,
    ⟨⟨a20, a21, a22, a23⟩, ⟨a24, a25, a26, a27⟩⟩⟩ := X
  obtain ⟨b1, b2, b3, ⟨⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10, b11⟩⟩, ⟨⟨b12, b13, b14, b15⟩, ⟨b16, b17, b18, b19⟩⟩,
    ⟨⟨b20, b21, b22, b23⟩, ⟨b24, b25, b26, b27⟩⟩⟩ := Y
  simp only [Alb.smul, Oct.smul, Quat.smul, Alb.mk.injEq, Oct.mk.injEq, Quat.mk.injEq] at h ⊢
  repeat' constructor
  all_goals omega

theorem cox_alb_inj (C D : Alb Int) (h : coxAlb C = coxAlb D) : C = D := by
  obtain ⟨a1, a2, a3, ⟨⟨a4, a5, a6, a7⟩, ⟨a8, a9, a10, a11⟩⟩, ⟨⟨a12, a13, a14, a15⟩, ⟨a16, a17, a18, a19⟩⟩,
    ⟨⟨a20, a21, a22, a23⟩, ⟨a24, a25, a26, a27⟩⟩⟩ := C
  obtain ⟨b1, b2, b3, ⟨⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10, b11⟩⟩, ⟨⟨b12, b13, b14, b15⟩, ⟨b16, b17, b18, b19⟩⟩,
    ⟨⟨b20, b21, b22, b23⟩, ⟨b24, b25, b26, b27⟩⟩⟩ := D
  simp only [coxAlb, coxEmbed, Alb.mk.injEq, Oct.mk.injEq, Quat.mk.injEq] at h ⊢
  repeat' constructor
  all_goals omega

theorem coxeter_sharp_sharp (C : Alb Int) : coxSharp (coxSharp C) = Alb.smul (coxN C) C := by
  have hs := alb_sharp_sharp (coxAlb C)
  rw [cox_alb_sharp, alb_sharp_add, alb_cross_self, cox_alb_sharp, cox_alb_N, alb_add8,
    alb_smul_mul] at hs
  apply cox_alb_inj
  rw [cox_alb_smul]
  exact alb_smul8_inj _ _ hs

theorem alb_N_double (Y : Alb Int) : Alb.N (Alb.add Y Y) = 8 * Alb.N Y := by
  rw [alb_N_add, alb_T_sharp_self, alb_T_comm Y (Alb.sharp Y), alb_T_sharp_self]
  omega

theorem coxeter_N_sharp (C : Alb Int) : coxN (coxSharp C) = coxN C * coxN C := by
  have h := alb_N_sharp (coxAlb C)
  rw [cox_alb_sharp, alb_N_double, cox_alb_N, cox_alb_N] at h
  have e : 8 * (8 * coxN (coxSharp C)) = 64 * (coxN C * coxN C) := by
    rw [h]
    int_ring
  omega

mat_poly_identity poly_cox_jordan :
  (Alb.toMat (coxAlb (Alb.vars 0)) * Alb.toMat (coxAlb (coxSharp (Alb.vars 0)))
    + Alb.toMat (coxAlb (coxSharp (Alb.vars 0))) * Alb.toMat (coxAlb (Alb.vars 0)))
  = (Mat3.scalar (polyConst 8 * coxN (Alb.vars 0)))

theorem coxeter_jordan_adjoint (C : Alb Int) :
    Alb.toMat (coxAlb C) * Alb.toMat (coxAlb (coxSharp C))
      + Alb.toMat (coxAlb (coxSharp C)) * Alb.toMat (coxAlb C) = Mat3.scalar (8 * coxN C) := by
  have hE := eval_isHom (env (C.coords ++ []))
  have h := congrArg (Mat3.map (Poly.eval (env (C.coords ++ [])))) poly_cox_jordan
  simp only [mat_map_add hE, mat_map_mul hE, alb_map_toMat hE, cox_map_alb hE, cox_map_sharp hE,
    mat_map_scalar hE, hE.mul, eval_polyConst, cox_map_N hE, alb_vars_map_0] at h
  exact h

theorem coxeter_albert_closure : CoxeterAlbertStatement :=
  ⟨cox_alb_sharp, cox_alb_N, cox_alb_T, cox_conj, coxeter_sharp_sharp, coxeter_N_sharp,
    coxeter_jordan_adjoint⟩

end DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordan
