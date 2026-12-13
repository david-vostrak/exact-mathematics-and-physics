-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Zeroth, First and Third Law in Discrete Form

Thermal equilibrium of rational temperatures as an equivalence relation (zeroth law),
telescoping of internal energy along a cycle and heat equal to work over a cycle (first
law), a concrete Carnot-shaped cycle with path-dependent heat, the unattainability of
zero temperature by finitely many multiplications by positive rationals (third law), and
the characterisation of a non-degenerate composite ground state (product of degeneracies
equal to 1 iff every factor equals 1).
-/

namespace DiscreteMath.Thermo.LawsZeroOneThree

def Equil (a b : Nat × Nat) : Prop := a.1 * b.2 = b.1 * a.2

theorem equil_refl (a : Nat × Nat) : Equil a a := rfl

theorem equil_symm {a b : Nat × Nat} (h : Equil a b) : Equil b a := h.symm

theorem equil_trans {a b c : Nat × Nat} (hb : 0 < b.2)
    (h1 : Equil a b) (h2 : Equil b c) : Equil a c := by
  unfold Equil at *
  apply Nat.eq_of_mul_eq_mul_right hb
  calc a.1 * c.2 * b.2 = (a.1 * b.2) * c.2 := by rw [Nat.mul_right_comm]
    _ = (b.1 * a.2) * c.2 := by rw [h1]
    _ = (b.1 * c.2) * a.2 := by rw [Nat.mul_right_comm]
    _ = (c.1 * b.2) * a.2 := by rw [h2]
    _ = c.1 * a.2 * b.2 := by rw [Nat.mul_right_comm]

def endpt : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: bs => endpt b bs

def dsum (U : Nat → Int) : Nat → List Nat → Int
  | _, [] => 0
  | a, b :: bs => (U b - U a) + dsum U b bs

theorem dsum_telescope (U : Nat → Int) (a : Nat) (l : List Nat) :
    dsum U a l = U (endpt a l) - U a := by
  induction l generalizing a with
  | nil => simp [dsum, endpt]
  | cons b bs ih => simp only [dsum, endpt, ih]; omega

theorem first_law_cycle (U : Nat → Int) (a : Nat) (l : List Nat)
    (hc : endpt a l = a) : dsum U a l = 0 := by
  rw [dsum_telescope, hc]; omega

def wsum (W : Nat → Nat → Int) : Nat → List Nat → Int
  | _, [] => 0
  | a, b :: bs => W a b + wsum W b bs

def qsum (U : Nat → Int) (W : Nat → Nat → Int) (a : Nat) (l : List Nat) : Int :=
  dsum U a l + wsum W a l

theorem cycle_heat_eq_work (U : Nat → Int) (W : Nat → Nat → Int) (a : Nat) (l : List Nat)
    (hc : endpt a l = a) : qsum U W a l = wsum W a l := by
  unfold qsum; rw [first_law_cycle U a l hc]; omega

def Ucar : Nat → Int
  | 0 => 0 | 1 => 0 | 2 => -2 | _ => -2

def Wcar : Nat → Nat → Int
  | 0, 1 => 6 | 1, 2 => 2 | 2, 3 => -3 | 3, 0 => -2 | _, _ => 0

theorem carnot_instance :
    endpt 0 [1, 2, 3, 0] = 0 ∧ dsum Ucar 0 [1, 2, 3, 0] = 0 ∧
    qsum Ucar Wcar 0 [1, 2, 3, 0] = 3 ∧ wsum Wcar 0 [1, 2, 3, 0] = 3 := by
  decide

theorem heat_path_dependent :
    endpt 0 [1, 2] = endpt 0 [3, 2] ∧
    dsum Ucar 0 [1, 2] = dsum Ucar 0 [3, 2] ∧
    qsum Ucar Wcar 0 [1, 2] ≠ qsum Ucar Wcar 0 [3, 2] := by
  decide

def tAfter : Nat → List (Nat × Nat) → Nat × Nat
  | t, [] => (t, 1)
  | t, r :: rs => let s := tAfter t rs; (s.1 * r.1, s.2 * r.2)

theorem tAfter_pos (t : Nat) (ht : 0 < t) (rs : List (Nat × Nat))
    (hr : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    0 < (tAfter t rs).1 ∧ 0 < (tAfter t rs).2 := by
  induction rs with
  | nil => exact ⟨ht, Nat.one_pos⟩
  | cons r rs ih =>
    have h0 := hr r (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    exact ⟨Nat.mul_pos ih'.1 h0.1, Nat.mul_pos ih'.2 h0.2⟩

theorem third_law_unattainable (t : Nat) (ht : 0 < t) (rs : List (Nat × Nat))
    (hr : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) : (tAfter t rs).1 ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (tAfter_pos t ht rs hr).1

def gProd : List Nat → Nat
  | [] => 1
  | g :: gs => g * gProd gs

theorem ground_nondegenerate_iff (gs : List Nat) :
    gProd gs = 1 ↔ ∀ g ∈ gs, g = 1 := by
  induction gs with
  | nil => simp [gProd]
  | cons g gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ← ih, gProd]
    constructor
    · intro h; exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩
    · intro ⟨h1, h2⟩; rw [h1, h2]

end DiscreteMath.Thermo.LawsZeroOneThree
