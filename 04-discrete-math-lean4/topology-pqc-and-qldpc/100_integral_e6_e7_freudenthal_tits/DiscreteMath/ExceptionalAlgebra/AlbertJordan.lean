-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertJordanPoly
import DiscreteMath.ExceptionalAlgebra.AlbertStatements
import DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal

namespace DiscreteMath.ExceptionalAlgebra.AlbertJordan

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport
open DiscreteMath.ExceptionalAlgebra.AlbertJordanPoly
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
open DiscreteMath.ExceptionalAlgebra.AlbertStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm
open DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal

theorem alb_vars_map_0 (X : Alb Int) (l : List Int) :
    (Alb.vars 0).map (Poly.eval (env (X.coords ++ l))) = X := by
  simp only [Alb.vars, Alb.map, Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem alb_vars_map_27 (X Y : Alb Int) (l : List Int) :
    (Alb.vars 27).map (Poly.eval (env (X.coords ++ (Y.coords ++ l)))) = Y := by
  simp only [Alb.vars, Alb.map, Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem alb_vars_map_54 (X Y Z : Alb Int) (l : List Int) :
    (Alb.vars 54).map (Poly.eval (env (X.coords ++ (Y.coords ++ (Z.coords ++ l))))) = Z := by
  simp only [Alb.vars, Alb.map, Oct.vars, Oct.map, Quat.vars, Quat.map, eval_var]
  rfl

theorem env_var_27 (X : Alb Int) (t : Int) (l : List Int) :
    Poly.eval (env (X.coords ++ (t :: l))) (Poly.var 27) = t := by
  rw [eval_var]
  rfl

theorem env_var_54 (X Y : Alb Int) (t : Int) (l : List Int) :
    Poly.eval (env (X.coords ++ (Y.coords ++ (t :: l)))) (Poly.var 54) = t := by
  rw [eval_var]
  rfl

theorem alb_sharp_sharp (X : Alb Int) : Alb.sharp (Alb.sharp X) = Alb.smul (Alb.N X) X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_sharp_sharp
  simp only [alb_map_sharp hE, alb_map_smul hE, alb_map_N hE, alb_vars_map_0] at h
  exact h

theorem alb_T_sharp_self (X : Alb Int) : Alb.T (Alb.sharp X) X = Alb.N X + Alb.N X + Alb.N X := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Poly.eval (env (X.coords ++ []))) poly_T_sharp_self
  simp only [alb_map_T hE, alb_map_sharp hE, alb_map_N hE, hE.add, alb_vars_map_0] at h
  exact h

theorem alb_jordan_adjoint (X : Alb Int) :
    Alb.toMat X * Alb.toMat (Alb.sharp X) + Alb.toMat (Alb.sharp X) * Alb.toMat X
      = Mat3.scalar (Alb.N X + Alb.N X) := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ [])))) poly_jordan
  simp only [mat_map_add hE, mat_map_mul hE, alb_map_toMat hE, alb_map_sharp hE, mat_map_scalar hE,
    hE.add, alb_map_N hE, alb_vars_map_0] at h
  exact h

theorem alb_sharp_matrix (X : Alb Int) :
    Alb.toMat (Alb.sharp X)
      = Alb.toMat X * Alb.toMat X - Mat3.smul (Alb.tr X) (Alb.toMat X) + Mat3.scalar (Alb.S2 X) := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Mat3.map (Poly.eval (env (X.coords ++ [])))) poly_sharp_matrix
  simp only [mat_map_add hE, mat_map_sub hE, mat_map_mul hE, alb_map_toMat hE, alb_map_sharp hE,
    mat_map_scalar hE, mat_map_smul hE, alb_map_tr hE, alb_map_S2 hE, alb_vars_map_0] at h
  exact h

theorem alb_trace_form (X Y : Alb Int) : Alb.T X Y = Mat3.retr (Alb.toMat X * Alb.toMat Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_trace_form
  simp only [alb_map_T hE, mat_map_retr hE, mat_map_mul hE, alb_map_toMat hE, alb_vars_map_0,
    alb_vars_map_27] at h
  exact h

theorem alb_T_comm (X Y : Alb Int) : Alb.T X Y = Alb.T Y X := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_T_comm
  simp only [alb_map_T hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_T_add (X Y Z : Alb Int) : Alb.T (Alb.add X Y) Z = Alb.T X Z + Alb.T Y Z := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))) poly_T_add
  simp only [alb_map_T hE, alb_map_add hE, hE.add, alb_vars_map_0, alb_vars_map_27, alb_vars_map_54] at h
  exact h

theorem alb_T_smul (t : Int) (X Y : Alb Int) : Alb.T (Alb.smul t X) Y = t * Alb.T X Y := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (t :: []))))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ (t :: []))))) poly_T_smul
  simp only [alb_map_T hE, alb_map_smul hE, hE.mul, env_var_54, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_cross_comm (X Y : Alb Int) : Alb.cross X Y = Alb.cross Y X := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_cross_comm
  simp only [alb_map_cross hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_cross_add (X Y Z : Alb Int) :
    Alb.cross (Alb.add X Y) Z = Alb.add (Alb.cross X Z) (Alb.cross Y Z) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (Z.coords ++ [])))))) poly_cross_add
  simp only [alb_map_cross hE, alb_map_add hE, alb_vars_map_0, alb_vars_map_27, alb_vars_map_54] at h
  exact h

theorem alb_cross_smul (t : Int) (X Y : Alb Int) :
    Alb.cross (Alb.smul t X) Y = Alb.smul t (Alb.cross X Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (t :: []))))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ (t :: [])))))) poly_cross_smul
  simp only [alb_map_cross hE, alb_map_smul hE, env_var_54, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_cross_self (X : Alb Int) : Alb.cross X X = Alb.add (Alb.sharp X) (Alb.sharp X) := by
  have hE := eval_isHom (env (X.coords ++ []))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ [])))) poly_cross_self
  simp only [alb_map_cross hE, alb_map_add hE, alb_map_sharp hE, alb_vars_map_0] at h
  exact h

theorem alb_sharp_add (X Y : Alb Int) :
    Alb.sharp (Alb.add X Y) = Alb.add (Alb.add (Alb.sharp X) (Alb.cross X Y)) (Alb.sharp Y) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_sharp_add
  simp only [alb_map_cross hE, alb_map_add hE, alb_map_sharp hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_sharp_smul (t : Int) (X : Alb Int) : Alb.sharp (Alb.smul t X) = Alb.smul (t * t) (Alb.sharp X) := by
  have hE := eval_isHom (env (X.coords ++ (t :: [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (t :: []))))) poly_sharp_smul
  simp only [alb_map_sharp hE, alb_map_smul hE, hE.mul, env_var_27, alb_vars_map_0] at h
  exact h

theorem alb_N_add (X Y : Alb Int) :
    Alb.N (Alb.add X Y) = Alb.N X + Alb.T (Alb.sharp X) Y + Alb.T X (Alb.sharp Y) + Alb.N Y := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ [])))) poly_N_add
  simp only [alb_map_N hE, alb_map_add hE, alb_map_T hE, alb_map_sharp hE, hE.add, alb_vars_map_0,
    alb_vars_map_27] at h
  exact h

theorem alb_N_smul (t : Int) (X : Alb Int) : Alb.N (Alb.smul t X) = t * t * t * Alb.N X := by
  have hE := eval_isHom (env (X.coords ++ (t :: [])))
  have h := congrArg (Poly.eval (env (X.coords ++ (t :: [])))) poly_N_smul
  simp only [alb_map_N hE, alb_map_smul hE, hE.mul, env_var_27, alb_vars_map_0] at h
  exact h

theorem alb_T_cross (X Y Z : Alb Int) : Alb.T (Alb.cross X Y) Z = Alb.T X (Alb.cross Y Z) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))
  have h := congrArg (Poly.eval (env (X.coords ++ (Y.coords ++ (Z.coords ++ []))))) poly_T_cross
  simp only [alb_map_T hE, alb_map_cross hE, alb_vars_map_0, alb_vars_map_27, alb_vars_map_54] at h
  exact h

theorem alb_sharp_cross_adj (X Y : Alb Int) :
    Alb.cross (Alb.sharp X) (Alb.cross X Y)
      = Alb.add (Alb.smul (Alb.N X) Y) (Alb.smul (Alb.T (Alb.sharp X) Y) X) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_sharp_cross_adj
  simp only [alb_map_cross hE, alb_map_add hE, alb_map_smul hE, alb_map_sharp hE, alb_map_N hE,
    alb_map_T hE, alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem alb_sharp_of_cross (X Y : Alb Int) :
    Alb.add (Alb.sharp (Alb.cross X Y)) (Alb.cross (Alb.sharp X) (Alb.sharp Y))
      = Alb.add (Alb.smul (Alb.T (Alb.sharp X) Y) Y) (Alb.smul (Alb.T X (Alb.sharp Y)) X) := by
  have hE := eval_isHom (env (X.coords ++ (Y.coords ++ [])))
  have h := congrArg (Alb.map (Poly.eval (env (X.coords ++ (Y.coords ++ []))))) poly_sharp_of_cross
  simp only [alb_map_cross hE, alb_map_add hE, alb_map_smul hE, alb_map_sharp hE, alb_map_T hE,
    alb_vars_map_0, alb_vars_map_27] at h
  exact h

theorem albert_cubic_norm_laws : AlbertCubicNormLawsStatement where
  T_comm := alb_T_comm
  T_add := alb_T_add
  T_smul := alb_T_smul
  cross_comm := alb_cross_comm
  cross_add := alb_cross_add
  cross_smul := alb_cross_smul
  cross_self := alb_cross_self
  sharp_add := alb_sharp_add
  sharp_smul := alb_sharp_smul
  N_add := alb_N_add
  N_smul := alb_N_smul
  T_cross := alb_T_cross
  T_sharp_self := alb_T_sharp_self
  sharp_sharp := alb_sharp_sharp
  sharp_cross_adj := alb_sharp_cross_adj
  sharp_of_cross := alb_sharp_of_cross

theorem alb_N_sharp (X : Alb Int) : Alb.N (Alb.sharp X) = Alb.N X * Alb.N X :=
  N_sharp albert_cubic_norm_laws X

theorem alb_N_cross (X Y : Alb Int) :
    Alb.N (Alb.cross X Y) = Alb.T (Alb.sharp X) Y * Alb.T X (Alb.sharp Y) - Alb.N X * Alb.N Y :=
  N_cross albert_cubic_norm_laws X Y

theorem alb_T_sharp_three (X : Alb Int) : Alb.T (Alb.sharp X) X = 3 * Alb.N X := by
  rw [alb_T_sharp_self]
  omega

def albWitness : Alb Int :=
  ⟨2, -1, 3, ⟨⟨1, 2, -1, 3⟩, ⟨0, -2, 1, 1⟩⟩, ⟨⟨2, -1, 0, 1⟩, ⟨3, 1, -2, 0⟩⟩, ⟨⟨-1, 1, 2, 0⟩, ⟨1, 0, 1, -3⟩⟩⟩

theorem alb_plain_product_ne :
    Alb.toMat albWitness * Alb.toMat (Alb.sharp albWitness) ≠ Mat3.scalar (Alb.N albWitness) := by
  decide +kernel

theorem alb_not_power_associative :
    Alb.toMat albWitness * (Alb.toMat albWitness * Alb.toMat albWitness)
      ≠ (Alb.toMat albWitness * Alb.toMat albWitness) * Alb.toMat albWitness := by
  decide +kernel

theorem albert_cubic_norm_freudenthal_identity : AlbertCubicNormStatement :=
  ⟨alb_sharp_sharp, alb_N_sharp, alb_T_sharp_three, alb_jordan_adjoint, alb_sharp_matrix, alb_trace_form⟩

theorem albert_plain_product_fails : AlbertPlainProductStatement :=
  ⟨⟨albWitness, alb_plain_product_ne⟩, ⟨albWitness, alb_not_power_associative⟩⟩

theorem freudenthal_invariance : FreudenthalInvarianceStatement := by
  intro V S L C v w
  exact ⟨q_phi L C v, q_psi L C v, q_weyl L v, omega_phi L C v w, omega_psi L C v w, omega_weyl L v w,
    omega_antisymm L v w⟩

theorem freudenthal_56_symplectic_quartic_invariant : AlbertFreudenthalStatement := by
  intro C v w
  exact ⟨q_phi albert_cubic_norm_laws C v, q_psi albert_cubic_norm_laws C v, q_weyl albert_cubic_norm_laws v,
    omega_phi albert_cubic_norm_laws C v w, omega_psi albert_cubic_norm_laws C v w,
    omega_weyl albert_cubic_norm_laws v w⟩

end DiscreteMath.ExceptionalAlgebra.AlbertJordan
