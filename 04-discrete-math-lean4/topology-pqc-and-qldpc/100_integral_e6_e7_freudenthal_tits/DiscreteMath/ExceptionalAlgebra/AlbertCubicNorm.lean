-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.IntRingNormalizer
import DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs

namespace DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm

open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs

variable {V : Type} {S : CubicNormData V} (L : CubicNormLaws S)

include L

theorem T_add_right (x y z : V) : S.T x (S.add y z) = S.T x y + S.T x z := by
  rw [L.T_comm, L.T_add, L.T_comm y, L.T_comm z]

theorem T_smul_right (t : Int) (x y : V) : S.T x (S.smul t y) = t * S.T x y := by
  rw [L.T_comm, L.T_smul, L.T_comm]

theorem cross_add_right (x y z : V) : S.cross x (S.add y z) = S.add (S.cross x y) (S.cross x z) := by
  rw [L.cross_comm, L.cross_add, L.cross_comm y, L.cross_comm z]

theorem cross_smul_right (t : Int) (x y : V) : S.cross x (S.smul t y) = S.smul t (S.cross x y) := by
  rw [L.cross_comm, L.cross_smul, L.cross_comm]

theorem T_cross_left_self (x y : V) : S.T (S.cross x y) x = 2 * S.T (S.sharp x) y := by
  rw [L.cross_comm, L.T_cross, L.cross_self, T_add_right L, L.T_comm y]
  omega

theorem T_cross_right_self (x y : V) : S.T (S.cross x y) y = 2 * S.T x (S.sharp y) := by
  rw [L.cross_comm, T_cross_left_self L, L.T_comm (S.sharp y)]

theorem T_sharp_self_right (x : V) : S.T x (S.sharp x) = 3 * S.N x := by
  rw [L.T_comm, L.T_sharp_self]
  omega

theorem T_sharp_cross (x y z : V) :
    S.T (S.sharp (S.cross x y)) z
      = S.T (S.sharp x) y * S.T y z + S.T x (S.sharp y) * S.T x z
        - S.T (S.cross (S.sharp x) (S.sharp y)) z := by
  have h := congrArg (fun v => S.T v z) (L.sharp_of_cross x y)
  simp only [L.T_add, L.T_smul] at h
  omega

theorem T_cross_sharp_pair (x y : V) :
    S.T (S.cross x y) (S.cross (S.sharp x) (S.sharp y))
      = 3 * S.N x * S.N y + S.T (S.sharp x) y * S.T x (S.sharp y) := by
  rw [← L.T_cross, L.cross_comm (S.cross x y) (S.sharp x), L.sharp_cross_adj, L.T_add, L.T_smul,
    L.T_smul, T_sharp_self_right L]
  int_ring

theorem N_cross (x y : V) :
    S.N (S.cross x y) = S.T (S.sharp x) y * S.T x (S.sharp y) - S.N x * S.N y := by
  have e := L.T_sharp_self (S.cross x y)
  rw [T_sharp_cross L, L.T_comm y (S.cross x y), T_cross_right_self L, L.T_comm x (S.cross x y),
    T_cross_left_self L, L.T_comm (S.cross (S.sharp x) (S.sharp y)) (S.cross x y),
    T_cross_sharp_pair L] at e
  have e3 : S.N (S.cross x y) + S.N (S.cross x y) + S.N (S.cross x y)
      = 3 * (S.T (S.sharp x) y * S.T x (S.sharp y)) - 3 * (S.N x * S.N y) := by
    rw [← e]
    int_ring
  omega

theorem N_sharp (x : V) : S.N (S.sharp x) = S.N x * S.N x := by
  have e := L.T_sharp_self (S.sharp x)
  rw [L.sharp_sharp, L.T_smul, T_sharp_self_right L] at e
  have e3 : S.N (S.sharp x) + S.N (S.sharp x) + S.N (S.sharp x) = 3 * (S.N x * S.N x) := by
    rw [← e]
    int_ring
  omega

end DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm
