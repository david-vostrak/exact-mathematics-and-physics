-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertDefs
import DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs

namespace DiscreteMath.ExceptionalAlgebra.AlbertStatements

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs

def OctonionCompositionStatement : Prop :=
  (∀ x y : Oct Int, Oct.nrm (x * y) = Oct.nrm x * Oct.nrm y)
  ∧ (∀ x y : Oct Int, Oct.conj (x * y) = Oct.conj y * Oct.conj x)
  ∧ (∀ x : Oct Int, x * Oct.conj x = Oct.scalar (Oct.nrm x))
  ∧ (∀ x : Oct Int, Oct.conj x * x = Oct.scalar (Oct.nrm x))

def OctonionAlternativeStatement : Prop :=
  (∀ x y : Oct Int, (x * x) * y = x * (x * y))
  ∧ (∀ x y : Oct Int, (y * x) * x = y * (x * x))
  ∧ (∀ x y : Oct Int, (x * y) * x = x * (y * x))
  ∧ (∀ x y z : Oct Int, x * (y * (x * z)) = ((x * y) * x) * z)
  ∧ (∀ x y z : Oct Int, (x * y) * (z * x) = x * ((y * z) * x))
  ∧ (∀ x y z : Oct Int, Oct.re ((x * y) * z) = Oct.re (x * (y * z)))
  ∧ (∀ x y z : Oct Int, Oct.re ((x * y) * z) = Oct.re ((y * z) * x))
  ∧ (∃ x y z : Oct Int, (x * y) * z ≠ x * (y * z))

def AlbertCubicNormStatement : Prop :=
  (∀ X : Alb Int, Alb.sharp (Alb.sharp X) = Alb.smul (Alb.N X) X)
  ∧ (∀ X : Alb Int, Alb.N (Alb.sharp X) = Alb.N X * Alb.N X)
  ∧ (∀ X : Alb Int, Alb.T (Alb.sharp X) X = 3 * Alb.N X)
  ∧ (∀ X : Alb Int, Alb.toMat X * Alb.toMat (Alb.sharp X) + Alb.toMat (Alb.sharp X) * Alb.toMat X
      = Mat3.scalar (Alb.N X + Alb.N X))
  ∧ (∀ X : Alb Int, Alb.toMat (Alb.sharp X)
      = Alb.toMat X * Alb.toMat X - Mat3.smul (Alb.tr X) (Alb.toMat X) + Mat3.scalar (Alb.S2 X))
  ∧ (∀ X Y : Alb Int, Alb.T X Y = Mat3.retr (Alb.toMat X * Alb.toMat Y))

def AlbertPlainProductStatement : Prop :=
  (∃ X : Alb Int, Alb.toMat X * Alb.toMat (Alb.sharp X) ≠ Mat3.scalar (Alb.N X))
  ∧ (∃ X : Alb Int, Alb.toMat X * (Alb.toMat X * Alb.toMat X) ≠ (Alb.toMat X * Alb.toMat X) * Alb.toMat X)

def albertCubicNormData : CubicNormData (Alb Int) :=
  ⟨Alb.add, Alb.smul, Alb.T, Alb.N, Alb.sharp, Alb.cross⟩

def AlbertCubicNormLawsStatement : Prop := CubicNormLaws albertCubicNormData

def FreudenthalInvarianceStatement : Prop :=
  ∀ (V : Type) (S : CubicNormData V), CubicNormLaws S → ∀ (C : V) (v w : FTS V),
    FTS.q S (FTS.phi S C v) = FTS.q S v
    ∧ FTS.q S (FTS.psi S C v) = FTS.q S v
    ∧ FTS.q S (FTS.weyl S v) = FTS.q S v
    ∧ FTS.omega S (FTS.phi S C v) (FTS.phi S C w) = FTS.omega S v w
    ∧ FTS.omega S (FTS.psi S C v) (FTS.psi S C w) = FTS.omega S v w
    ∧ FTS.omega S (FTS.weyl S v) (FTS.weyl S w) = FTS.omega S v w
    ∧ FTS.omega S v w = - FTS.omega S w v

def AlbertFreudenthalStatement : Prop :=
  ∀ (C : Alb Int) (v w : FTS (Alb Int)),
    FTS.q albertCubicNormData (FTS.phi albertCubicNormData C v) = FTS.q albertCubicNormData v
    ∧ FTS.q albertCubicNormData (FTS.psi albertCubicNormData C v) = FTS.q albertCubicNormData v
    ∧ FTS.q albertCubicNormData (FTS.weyl albertCubicNormData v) = FTS.q albertCubicNormData v
    ∧ FTS.omega albertCubicNormData (FTS.phi albertCubicNormData C v) (FTS.phi albertCubicNormData C w)
        = FTS.omega albertCubicNormData v w
    ∧ FTS.omega albertCubicNormData (FTS.psi albertCubicNormData C v) (FTS.psi albertCubicNormData C w)
        = FTS.omega albertCubicNormData v w
    ∧ FTS.omega albertCubicNormData (FTS.weyl albertCubicNormData v) (FTS.weyl albertCubicNormData w)
        = FTS.omega albertCubicNormData v w

end DiscreteMath.ExceptionalAlgebra.AlbertStatements
