-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs

structure CubicNormData (V : Type) where
  add : V → V → V
  smul : Int → V → V
  T : V → V → Int
  N : V → Int
  sharp : V → V
  cross : V → V → V

structure CubicNormLaws {V : Type} (S : CubicNormData V) : Prop where
  T_comm : ∀ x y, S.T x y = S.T y x
  T_add : ∀ x y z, S.T (S.add x y) z = S.T x z + S.T y z
  T_smul : ∀ t x y, S.T (S.smul t x) y = t * S.T x y
  cross_comm : ∀ x y, S.cross x y = S.cross y x
  cross_add : ∀ x y z, S.cross (S.add x y) z = S.add (S.cross x z) (S.cross y z)
  cross_smul : ∀ t x y, S.cross (S.smul t x) y = S.smul t (S.cross x y)
  cross_self : ∀ x, S.cross x x = S.add (S.sharp x) (S.sharp x)
  sharp_add : ∀ x y, S.sharp (S.add x y) = S.add (S.add (S.sharp x) (S.cross x y)) (S.sharp y)
  sharp_smul : ∀ t x, S.sharp (S.smul t x) = S.smul (t * t) (S.sharp x)
  N_add : ∀ x y, S.N (S.add x y) = S.N x + S.T (S.sharp x) y + S.T x (S.sharp y) + S.N y
  N_smul : ∀ t x, S.N (S.smul t x) = t * t * t * S.N x
  T_cross : ∀ x y z, S.T (S.cross x y) z = S.T x (S.cross y z)
  T_sharp_self : ∀ x, S.T (S.sharp x) x = S.N x + S.N x + S.N x
  sharp_sharp : ∀ x, S.sharp (S.sharp x) = S.smul (S.N x) x
  sharp_cross_adj : ∀ x y,
    S.cross (S.sharp x) (S.cross x y) = S.add (S.smul (S.N x) y) (S.smul (S.T (S.sharp x) y) x)
  sharp_of_cross : ∀ x y,
    S.add (S.sharp (S.cross x y)) (S.cross (S.sharp x) (S.sharp y))
      = S.add (S.smul (S.T (S.sharp x) y) y) (S.smul (S.T x (S.sharp y)) x)

structure FTS (V : Type) where
  a : Int
  A : V
  B : V
  b : Int

namespace FTS

variable {V : Type} (S : CubicNormData V)

def q (v : FTS V) : Int :=
  (v.a * v.b - S.T v.A v.B) * (v.a * v.b - S.T v.A v.B) + 4 * v.a * S.N v.B + 4 * v.b * S.N v.A
    - 4 * S.T (S.sharp v.A) (S.sharp v.B)

def omega (v w : FTS V) : Int := v.a * w.b - v.b * w.a - S.T v.A w.B + S.T v.B w.A

def phi (C : V) (v : FTS V) : FTS V :=
  ⟨v.a + S.T v.A C + S.T v.B (S.sharp C) + v.b * S.N C,
   S.add (S.add v.A (S.cross v.B C)) (S.smul v.b (S.sharp C)),
   S.add v.B (S.smul v.b C),
   v.b⟩

def psi (C : V) (v : FTS V) : FTS V :=
  ⟨v.a,
   S.add v.A (S.smul v.a C),
   S.add (S.add v.B (S.cross v.A C)) (S.smul v.a (S.sharp C)),
   v.b + S.T v.B C + S.T v.A (S.sharp C) + v.a * S.N C⟩

def weyl (v : FTS V) : FTS V := ⟨-v.b, v.B, S.smul (-1) v.A, v.a⟩

def swap (v : FTS V) : FTS V := ⟨v.b, v.B, v.A, v.a⟩

end FTS

end DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
