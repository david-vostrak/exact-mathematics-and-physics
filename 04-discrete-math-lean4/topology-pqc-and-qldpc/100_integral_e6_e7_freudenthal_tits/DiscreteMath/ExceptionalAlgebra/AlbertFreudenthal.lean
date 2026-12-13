-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm

namespace DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal

open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNorm

variable {V : Type} {S : CubicNormData V} (L : CubicNormLaws S)

theorem psi_eq_swap_phi_swap (C : V) (v : FTS V) :
    FTS.psi S C v = FTS.swap (FTS.phi S C (FTS.swap v)) := rfl

include L

theorem omega_antisymm (v w : FTS V) : FTS.omega S v w = - FTS.omega S w v := by
  simp only [FTS.omega]
  rw [L.T_comm w.A v.B, L.T_comm w.B v.A]
  int_ring

theorem q_swap (v : FTS V) : FTS.q S (FTS.swap v) = FTS.q S v := by
  simp only [FTS.q, FTS.swap]
  rw [L.T_comm v.B v.A, L.T_comm (S.sharp v.B) (S.sharp v.A)]
  int_ring

omit L in
theorem omega_swap (v w : FTS V) : FTS.omega S (FTS.swap v) (FTS.swap w) = - FTS.omega S v w := by
  simp only [FTS.omega, FTS.swap]
  int_ring

theorem q_weyl (v : FTS V) : FTS.q S (FTS.weyl S v) = FTS.q S v := by
  simp only [FTS.q, FTS.weyl, T_smul_right L, L.N_smul, L.sharp_smul]
  rw [L.T_comm v.B v.A, L.T_comm (S.sharp v.B) (S.sharp v.A)]
  int_ring

theorem omega_weyl (v w : FTS V) : FTS.omega S (FTS.weyl S v) (FTS.weyl S w) = FTS.omega S v w := by
  simp only [FTS.omega, FTS.weyl, T_smul_right L, L.T_smul]
  int_ring

theorem omega_phi (C : V) (v w : FTS V) :
    FTS.omega S (FTS.phi S C v) (FTS.phi S C w) = FTS.omega S v w := by
  obtain ⟨a, A, B, b⟩ := v
  obtain ⟨a2, A2, B2, b2⟩ := w
  have k1 : S.T (S.cross B C) B2 = S.T B (S.cross B2 C) := by
    rw [L.T_cross, L.cross_comm C B2]
  have k2 : S.T (S.cross B C) C = 2 * S.T B (S.sharp C) := T_cross_right_self L B C
  have k3 : S.T C (S.cross B2 C) = 2 * S.T B2 (S.sharp C) := by
    rw [L.T_comm, T_cross_right_self L]
  have k4 : S.T (S.sharp C) B2 = S.T B2 (S.sharp C) := L.T_comm _ _
  have k5 : S.T (S.sharp C) C = 3 * S.N C := by rw [L.T_sharp_self]; omega
  have k6 : S.T C (S.sharp C) = 3 * S.N C := T_sharp_self_right L C
  have k7 : S.T C A2 = S.T A2 C := L.T_comm _ _
  simp only [FTS.omega, FTS.phi, L.T_add, T_add_right L, L.T_smul, T_smul_right L, k1, k2, k3, k4, k5, k6,
    k7]
  int_ring

set_option maxRecDepth 200000 in
theorem q_phi (C : V) (v : FTS V) : FTS.q S (FTS.phi S C v) = FTS.q S v := by
  obtain ⟨a, A, B, b⟩ := v
  have hXC : S.cross (S.cross B C) (S.sharp C)
      = S.add (S.smul (S.N C) B) (S.smul (S.T (S.sharp C) B) C) := by
    rw [L.cross_comm (S.cross B C) (S.sharp C), L.cross_comm B C, L.sharp_cross_adj]
  have hCX : S.cross (S.sharp C) (S.cross B C)
      = S.add (S.smul (S.N C) B) (S.smul (S.T (S.sharp C) B) C) := by
    rw [L.cross_comm B C, L.sharp_cross_adj]
  have hXB : S.cross (S.cross B C) (S.sharp B)
      = S.add (S.smul (S.N B) C) (S.smul (S.T (S.sharp B) C) B) := by
    rw [L.cross_comm (S.cross B C) (S.sharp B), L.sharp_cross_adj]
  have k1 : S.T (S.cross B C) B = 2 * S.T (S.sharp B) C := T_cross_left_self L B C
  have k2 : S.T (S.cross B C) C = 2 * S.T B (S.sharp C) := T_cross_right_self L B C
  have k3 : S.T (S.sharp C) B = S.T B (S.sharp C) := L.T_comm _ _
  have k4 : S.T (S.sharp C) C = 3 * S.N C := by rw [L.T_sharp_self]; omega
  have hAX : S.T A (S.sharp (S.cross B C))
      = S.T (S.sharp B) C * S.T A C + S.T B (S.sharp C) * S.T A B
        - S.T (S.cross (S.sharp B) (S.sharp C)) A := by
    rw [L.T_comm A, T_sharp_cross L B C A, L.T_comm C A, L.T_comm B A]
  have hNX : S.N (S.cross B C) = S.T (S.sharp B) C * S.T B (S.sharp C) - S.N B * S.N C := N_cross L B C
  have hNC : S.N (S.sharp C) = S.N C * S.N C := N_sharp L C
  have h21 : S.T (S.cross A (S.cross B C)) (S.sharp B)
      = S.N B * S.T A C + S.T (S.sharp B) C * S.T A B := by
    rw [L.T_cross, hXB, T_add_right L, T_smul_right L, T_smul_right L]
  have h22 : S.T (S.cross A (S.cross B C)) (S.cross B C) = 2 * S.T A (S.sharp (S.cross B C)) :=
    T_cross_right_self L A (S.cross B C)
  have h23 : S.T (S.cross A (S.cross B C)) (S.sharp C)
      = S.N C * S.T A B + S.T B (S.sharp C) * S.T A C := by
    rw [L.T_cross, hXC, T_add_right L, T_smul_right L, T_smul_right L, k3]
  have h31 : S.T (S.sharp (S.cross B C)) (S.sharp B)
      = S.T (S.sharp B) C * S.T (S.sharp B) C + S.T B (S.sharp C) * (3 * S.N B)
        - 2 * (S.N B * S.T B (S.sharp C)) := by
    rw [T_sharp_cross L B C (S.sharp B), L.T_comm C (S.sharp B), T_sharp_self_right L B,
      T_cross_left_self L (S.sharp B) (S.sharp C), L.sharp_sharp, L.T_smul]
  have h32 : S.T (S.sharp (S.cross B C)) (S.cross B C) = 3 * S.N (S.cross B C) := by
    rw [L.T_sharp_self]; omega
  have h33 : S.T (S.sharp (S.cross B C)) (S.sharp C)
      = S.T (S.sharp B) C * (3 * S.N C) + S.T B (S.sharp C) * S.T B (S.sharp C)
        - 2 * (S.N C * S.T (S.sharp B) C) := by
    rw [T_sharp_cross L B C (S.sharp C), T_sharp_self_right L C,
      T_cross_right_self L (S.sharp B) (S.sharp C), L.sharp_sharp, T_smul_right L]
  have h41 : S.T (S.cross A (S.sharp C)) (S.sharp B) = S.T (S.cross (S.sharp B) (S.sharp C)) A := by
    rw [L.T_cross, L.T_comm A, L.cross_comm (S.sharp C)]
  have h42 : S.T (S.cross A (S.sharp C)) (S.cross B C)
      = S.N C * S.T A B + S.T B (S.sharp C) * S.T A C := by
    rw [L.T_cross, hCX, T_add_right L, T_smul_right L, T_smul_right L, k3]
  have h43 : S.T (S.cross A (S.sharp C)) (S.sharp C) = 2 * (S.N C * S.T A C) := by
    rw [T_cross_right_self L, L.sharp_sharp, T_smul_right L]
  have h51 : S.T (S.cross (S.cross B C) (S.sharp C)) (S.sharp B)
      = S.N C * (3 * S.N B) + S.T B (S.sharp C) * S.T (S.sharp B) C := by
    rw [hXC, L.T_add, L.T_smul, L.T_smul, T_sharp_self_right L B, k3, L.T_comm C (S.sharp B)]
  have h52 : S.T (S.cross (S.cross B C) (S.sharp C)) (S.cross B C)
      = S.N C * (2 * S.T (S.sharp B) C) + S.T B (S.sharp C) * (2 * S.T B (S.sharp C)) := by
    rw [hXC, L.T_add, L.T_smul, L.T_smul, L.T_comm B (S.cross B C), L.T_comm C (S.cross B C), k1, k2, k3]
  have h53 : S.T (S.cross (S.cross B C) (S.sharp C)) (S.sharp C)
      = S.N C * S.T B (S.sharp C) + S.T B (S.sharp C) * (3 * S.N C) := by
    rw [hXC, L.T_add, L.T_smul, L.T_smul, T_sharp_self_right L C, k3]
  have h61 : S.T C (S.sharp B) = S.T (S.sharp B) C := L.T_comm _ _
  have h62 : S.T C (S.cross B C) = 2 * S.T B (S.sharp C) := by rw [L.T_comm, k2]
  have h63 : S.T C (S.sharp C) = 3 * S.N C := T_sharp_self_right L C
  simp only [FTS.q, FTS.phi, L.T_add, T_add_right L, L.T_smul, T_smul_right L, L.N_add, L.N_smul,
    L.sharp_add, L.sharp_smul, L.sharp_sharp, L.cross_add, cross_smul_right L]
  simp only [k1, k2, k3, k4, hAX, hNX, hNC, h21, h22, h23, h31, h32, h33, h41, h42, h43, h51, h52, h53,
    h61, h62, h63]
  int_ring

theorem q_psi (C : V) (v : FTS V) : FTS.q S (FTS.psi S C v) = FTS.q S v := by
  rw [psi_eq_swap_phi_swap, q_swap L, q_phi L, q_swap L]

theorem omega_psi (C : V) (v w : FTS V) :
    FTS.omega S (FTS.psi S C v) (FTS.psi S C w) = FTS.omega S v w := by
  rw [psi_eq_swap_phi_swap, psi_eq_swap_phi_swap, omega_swap, omega_phi L, omega_swap]
  int_ring

end DiscreteMath.ExceptionalAlgebra.AlbertFreudenthal
