-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
import DiscreteMath.ExceptionalAlgebra.AlbertOctonion

namespace DiscreteMath.ExceptionalAlgebra.AlbertCoxeterOrder

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport
open DiscreteMath.ExceptionalAlgebra.AlbertOctonion
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements

variable {R S : Type} [Ops R] [Ops S] {f : R → S}

theorem cox_map_embed (hf : IsHom f) (k : Oct R) : (coxEmbed k).map f = coxEmbed (k.map f) := by
  simp only [coxEmbed, Oct.map, Quat.map, hf.add]

theorem cox_map_mul (hf : IsHom f) (k l : Oct R) : (coxMul k l).map f = coxMul (k.map f) (l.map f) := by
  simp only [coxMul, Oct.map, Quat.map, hf.add, hf.sub, hf.mul]

theorem cox_map_gram (hf : IsHom f) (k l : Oct R) : f (coxGram k l) = coxGram (k.map f) (l.map f) := by
  simp only [coxGram, Oct.map, Quat.map, hf.add, hf.mul]

theorem cox_map_Q (hf : IsHom f) (k : Oct R) : f (coxQ k) = coxQ (k.map f) := by
  simp only [coxQ, Oct.map, Quat.map, hf.add, hf.mul]

oct_poly_identity poly_cox_mul :
  (coxEmbed (coxMul (Oct.vars 0) (Oct.vars 8)) + coxEmbed (coxMul (Oct.vars 0) (Oct.vars 8)))
  = (coxEmbed (Oct.vars 0) * coxEmbed (Oct.vars 8))

theorem poly_cox_dot :
    Oct.dot (coxEmbed (Oct.vars 0)) (coxEmbed (Oct.vars 8))
      = coxGram (Oct.vars 0) (Oct.vars 8) + coxGram (Oct.vars 0) (Oct.vars 8) := by
  decide +kernel

theorem poly_cox_even : coxGram (Oct.vars 0) (Oct.vars 0) = coxQ (Oct.vars 0) + coxQ (Oct.vars 0) := by
  decide +kernel

theorem poly_cox_nrm :
    Oct.nrm (coxEmbed (Oct.vars 0))
      = coxQ (Oct.vars 0) + coxQ (Oct.vars 0) + coxQ (Oct.vars 0) + coxQ (Oct.vars 0) := by
  decide +kernel

theorem cox_mul_closed (k l : Oct Int) :
    coxEmbed (coxMul k l) + coxEmbed (coxMul k l) = coxEmbed k * coxEmbed l := by
  have hE := eval_isHom (env (k.coords ++ (l.coords ++ [])))
  have h := congrArg (Oct.map (Poly.eval (env (k.coords ++ (l.coords ++ []))))) poly_cox_mul
  simp only [oct_map_add hE, oct_map_mul hE, cox_map_embed hE, cox_map_mul hE, oct_vars_map_0,
    oct_vars_map_8] at h
  exact h

theorem cox_dot (k l : Oct Int) : Oct.dot (coxEmbed k) (coxEmbed l) = 2 * coxGram k l := by
  have hE := eval_isHom (env (k.coords ++ (l.coords ++ [])))
  have h := congrArg (Poly.eval (env (k.coords ++ (l.coords ++ [])))) poly_cox_dot
  simp only [oct_map_dot hE, hE.add, cox_map_embed hE, cox_map_gram hE, oct_vars_map_0,
    oct_vars_map_8] at h
  rw [h]
  omega

theorem cox_even (k : Oct Int) : coxGram k k = 2 * coxQ k := by
  have hE := eval_isHom (env (k.coords ++ []))
  have h := congrArg (Poly.eval (env (k.coords ++ []))) poly_cox_even
  simp only [hE.add, cox_map_gram hE, cox_map_Q hE, oct_vars_map_0] at h
  rw [h]
  omega

theorem cox_nrm (k : Oct Int) : Oct.nrm (coxEmbed k) = 4 * coxQ k := by
  have hE := eval_isHom (env (k.coords ++ []))
  have h := congrArg (Poly.eval (env (k.coords ++ []))) poly_cox_nrm
  simp only [oct_map_nrm hE, hE.add, cox_map_embed hE, cox_map_Q hE, oct_vars_map_0] at h
  rw [h]
  omega

theorem cox_one : coxEmbed (octBasis 0) = Oct.scalar 2 := by
  decide +kernel

theorem cox_graves_table : ∀ i, i < 8 → coxEmbed (gravesCoeff i) = Oct.smul 2 (octBasis i) := by
  decide +kernel

theorem cox_graves (i : Nat) (hi : i < 8) : ∃ k : Oct Int, coxEmbed k = Oct.smul 2 (octBasis i) :=
  ⟨gravesCoeff i, cox_graves_table i hi⟩

theorem cox_gram_table :
    ∀ i, i < 8 → ∀ j, j < 8 → coxGram (octBasis i) (octBasis j) = (gramMat.getD i []).getD j 0 := by
  decide +kernel

theorem cox_gram_unimodular : listMatMul gramMat gramInv = id8 := by
  decide +kernel

theorem coxeter_order : CoxeterOrderStatement :=
  ⟨cox_mul_closed, cox_one, cox_graves, cox_dot, cox_even, cox_nrm, cox_gram_table, cox_gram_unimodular⟩

end DiscreteMath.ExceptionalAlgebra.AlbertCoxeterOrder
