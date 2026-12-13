-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertTransport
import DiscreteMath.ExceptionalAlgebra.AlbertStatements

namespace DiscreteMath.ExceptionalAlgebra.AlbertOctonion

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport
open DiscreteMath.ExceptionalAlgebra.AlbertStatements

theorem oct_vars_map_0 (x : Oct Int) (l : List Int) :
    (Oct.vars 0).map (Poly.eval (env (x.coords ++ l))) = x := by
  simp only [Oct.vars, Quat.vars, Oct.map, Quat.map, eval_var]
  rfl

theorem oct_vars_map_8 (x y : Oct Int) (l : List Int) :
    (Oct.vars 8).map (Poly.eval (env (x.coords ++ (y.coords ++ l)))) = y := by
  simp only [Oct.vars, Quat.vars, Oct.map, Quat.map, eval_var]
  rfl

theorem oct_vars_map_16 (x y z : Oct Int) (l : List Int) :
    (Oct.vars 16).map (Poly.eval (env (x.coords ++ (y.coords ++ (z.coords ++ l))))) = z := by
  simp only [Oct.vars, Quat.vars, Oct.map, Quat.map, eval_var]
  rfl

theorem poly_nrm_mul :
    Oct.nrm (Oct.vars 0 * Oct.vars 8) = Oct.nrm (Oct.vars 0) * Oct.nrm (Oct.vars 8) := by
  decide +kernel

theorem poly_alt_left : (Oct.vars 0 * Oct.vars 0) * Oct.vars 8 = Oct.vars 0 * (Oct.vars 0 * Oct.vars 8) := by
  decide +kernel

theorem poly_alt_right : (Oct.vars 8 * Oct.vars 0) * Oct.vars 0 = Oct.vars 8 * (Oct.vars 0 * Oct.vars 0) := by
  decide +kernel

theorem poly_flexible : (Oct.vars 0 * Oct.vars 8) * Oct.vars 0 = Oct.vars 0 * (Oct.vars 8 * Oct.vars 0) := by
  decide +kernel

theorem poly_conj_mul : Oct.conj (Oct.vars 0 * Oct.vars 8) = Oct.conj (Oct.vars 8) * Oct.conj (Oct.vars 0) := by
  decide +kernel

theorem poly_mul_conj : Oct.vars 0 * Oct.conj (Oct.vars 0) = Oct.scalar (Oct.nrm (Oct.vars 0)) := by
  decide +kernel

theorem poly_conj_mul_self : Oct.conj (Oct.vars 0) * Oct.vars 0 = Oct.scalar (Oct.nrm (Oct.vars 0)) := by
  decide +kernel

theorem poly_re_assoc :
    Oct.re ((Oct.vars 0 * Oct.vars 8) * Oct.vars 16) = Oct.re (Oct.vars 0 * (Oct.vars 8 * Oct.vars 16)) := by
  decide +kernel

theorem poly_re_cyclic :
    Oct.re ((Oct.vars 0 * Oct.vars 8) * Oct.vars 16) = Oct.re ((Oct.vars 8 * Oct.vars 16) * Oct.vars 0) := by
  decide +kernel

theorem poly_moufang_left :
    Oct.vars 0 * (Oct.vars 8 * (Oct.vars 0 * Oct.vars 16))
      = ((Oct.vars 0 * Oct.vars 8) * Oct.vars 0) * Oct.vars 16 := by
  decide +kernel

theorem poly_moufang_middle :
    (Oct.vars 0 * Oct.vars 8) * (Oct.vars 16 * Oct.vars 0)
      = Oct.vars 0 * ((Oct.vars 8 * Oct.vars 16) * Oct.vars 0) := by
  decide +kernel

theorem oct_nrm_mul (x y : Oct Int) : Oct.nrm (x * y) = Oct.nrm x * Oct.nrm y := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ [])))
  have h := congrArg (Poly.eval (env (x.coords ++ (y.coords ++ [])))) poly_nrm_mul
  simp only [oct_map_nrm hE, oct_map_mul hE, hE.mul, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_alt_left (x y : Oct Int) : (x * x) * y = x * (x * y) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ [])))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ []))))) poly_alt_left
  simp only [oct_map_mul hE, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_alt_right (x y : Oct Int) : (y * x) * x = y * (x * x) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ [])))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ []))))) poly_alt_right
  simp only [oct_map_mul hE, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_flexible (x y : Oct Int) : (x * y) * x = x * (y * x) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ [])))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ []))))) poly_flexible
  simp only [oct_map_mul hE, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_conj_mul (x y : Oct Int) : Oct.conj (x * y) = Oct.conj y * Oct.conj x := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ [])))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ []))))) poly_conj_mul
  simp only [oct_map_mul hE, oct_map_conj hE, oct_vars_map_0, oct_vars_map_8] at h
  exact h

theorem oct_mul_conj (x : Oct Int) : x * Oct.conj x = Oct.scalar (Oct.nrm x) := by
  have hE := eval_isHom (env (x.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ [])))) poly_mul_conj
  simp only [oct_map_mul hE, oct_map_conj hE, oct_map_scalar hE, oct_map_nrm hE, oct_vars_map_0] at h
  exact h

theorem oct_conj_mul_self (x : Oct Int) : Oct.conj x * x = Oct.scalar (Oct.nrm x) := by
  have hE := eval_isHom (env (x.coords ++ []))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ [])))) poly_conj_mul_self
  simp only [oct_map_mul hE, oct_map_conj hE, oct_map_scalar hE, oct_map_nrm hE, oct_vars_map_0] at h
  exact h

theorem oct_re_assoc (x y z : Oct Int) : Oct.re ((x * y) * z) = Oct.re (x * (y * z)) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ (z.coords ++ []))))
  have h := congrArg (Poly.eval (env (x.coords ++ (y.coords ++ (z.coords ++ []))))) poly_re_assoc
  simp only [oct_map_re (f := Poly.eval _), oct_map_mul hE, oct_vars_map_0, oct_vars_map_8,
    oct_vars_map_16] at h
  exact h

theorem oct_re_cyclic (x y z : Oct Int) : Oct.re ((x * y) * z) = Oct.re ((y * z) * x) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ (z.coords ++ []))))
  have h := congrArg (Poly.eval (env (x.coords ++ (y.coords ++ (z.coords ++ []))))) poly_re_cyclic
  simp only [oct_map_re (f := Poly.eval _), oct_map_mul hE, oct_vars_map_0, oct_vars_map_8,
    oct_vars_map_16] at h
  exact h

theorem oct_moufang_left (x y z : Oct Int) : x * (y * (x * z)) = ((x * y) * x) * z := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ (z.coords ++ []))))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ (z.coords ++ [])))))) poly_moufang_left
  simp only [oct_map_mul hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

theorem oct_moufang_middle (x y z : Oct Int) : (x * y) * (z * x) = x * ((y * z) * x) := by
  have hE := eval_isHom (env (x.coords ++ (y.coords ++ (z.coords ++ []))))
  have h := congrArg (Oct.map (Poly.eval (env (x.coords ++ (y.coords ++ (z.coords ++ [])))))) poly_moufang_middle
  simp only [oct_map_mul hE, oct_vars_map_0, oct_vars_map_8, oct_vars_map_16] at h
  exact h

def octE (i : Nat) : Oct Int :=
  ⟨⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0, if i = 3 then 1 else 0⟩,
   ⟨if i = 4 then 1 else 0, if i = 5 then 1 else 0, if i = 6 then 1 else 0, if i = 7 then 1 else 0⟩⟩

theorem oct_not_assoc : (octE 1 * octE 2) * octE 4 ≠ octE 1 * (octE 2 * octE 4) := by
  decide +kernel

theorem octonion_composition : OctonionCompositionStatement :=
  ⟨oct_nrm_mul, oct_conj_mul, oct_mul_conj, oct_conj_mul_self⟩

theorem octonion_alternative : OctonionAlternativeStatement :=
  ⟨oct_alt_left, oct_alt_right, oct_flexible, oct_moufang_left, oct_moufang_middle, oct_re_assoc,
    oct_re_cyclic, ⟨octE 1, octE 2, octE 4, oct_not_assoc⟩⟩

end DiscreteMath.ExceptionalAlgebra.AlbertOctonion
