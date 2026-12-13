-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Third Law for a Two-Level System under Finite Cooling Protocols

A finite protocol of adiabatic steps, isothermal contacts with rational baths and convex
mixtures keeps the population ratio of a two-level system, stored as a pair
(numerator, denominator), strictly positive in both components, so the pure ground state
is never reached exactly; a concrete eight-step protocol is evaluated by `decide`.
-/

namespace DiscreteMath.Thermo.ThirdLawTwoLevel

def bathNum (u v e emax : Nat) : Nat := u ^ e * v ^ (emax - e)

def bathDen (v emax : Nat) : Nat := v ^ emax

inductive Step where
  | adia : Step
  | iso : Nat → Nat → Nat → Nat → Step
  | mix : Nat → Nat → Nat → Nat → Nat → Nat → Step

def Step.ok : Step → Prop
  | .adia => True
  | .iso u v _ _ => 0 < u ∧ 0 < v
  | .mix p q u v _ _ => 0 < u ∧ 0 < v ∧ 0 < p + q

def Step.apply : Step → Nat × Nat → Nat × Nat
  | .adia, r => r
  | .iso u v e emax, _ => (bathNum u v e emax, bathDen v emax)
  | .mix p q u v e emax, r =>
      (p * r.1 * bathDen v emax + q * bathNum u v e emax * r.2,
       (p + q) * r.2 * bathDen v emax)

def run : List Step → Nat × Nat → Nat × Nat
  | [], r => r
  | s :: ss, r => run ss (s.apply r)

theorem bathNum_pos {u v e emax : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < bathNum u v e emax :=
  Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv)

theorem bathDen_pos {v emax : Nat} (hv : 0 < v) : 0 < bathDen v emax :=
  Nat.pow_pos hv

theorem step_pos (s : Step) (hs : s.ok) (r : Nat × Nat)
    (h1 : 0 < r.1) (h2 : 0 < r.2) :
    0 < (s.apply r).1 ∧ 0 < (s.apply r).2 := by
  cases s with
  | adia => exact ⟨h1, h2⟩
  | iso u v e emax =>
    exact ⟨bathNum_pos hs.1 hs.2, bathDen_pos hs.2⟩
  | mix p q u v e emax =>
    obtain ⟨hu, hv, hpq⟩ := hs
    have hb := bathNum_pos (e := e) (emax := emax) hu hv
    have hd := bathDen_pos (emax := emax) hv
    refine ⟨?_, Nat.mul_pos (Nat.mul_pos hpq h2) hd⟩
    show 0 < p * r.1 * bathDen v emax + q * bathNum u v e emax * r.2
    cases p with
    | zero =>
      have hq : 0 < q := by omega
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hq hb) h2) (Nat.le_add_left _ _)
    | succ k =>
      exact Nat.lt_of_lt_of_le
        (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) h1) hd) (Nat.le_add_right _ _)

theorem third_law_unattainable (ss : List Step) (hs : ∀ s ∈ ss, s.ok)
    (r : Nat × Nat) (h1 : 0 < r.1) (h2 : 0 < r.2) :
    0 < (run ss r).1 ∧ 0 < (run ss r).2 := by
  induction ss generalizing r with
  | nil => exact ⟨h1, h2⟩
  | cons s ss ih =>
    have hst := step_pos s (hs s (List.mem_cons_self ..)) r h1 h2
    exact ih (fun t ht => hs t (List.mem_cons_of_mem s ht)) _ hst.1 hst.2

theorem ground_state_never_pure (ss : List Step) (hs : ∀ s ∈ ss, s.ok)
    (r : Nat × Nat) (h1 : 0 < r.1) (h2 : 0 < r.2) :
    (run ss r).2 < (run ss r).1 + (run ss r).2 := by
  have h := third_law_unattainable ss hs r h1 h2
  omega

theorem mix_ratio_lower_bound (p q u v e emax : Nat) (r : Nat × Nat) :
    q * bathNum u v e emax * ((Step.mix p q u v e emax).apply r).2
      ≤ ((Step.mix p q u v e emax).apply r).1 * ((p + q) * bathDen v emax) := by
  show q * bathNum u v e emax * ((p + q) * r.2 * bathDen v emax)
      ≤ (p * r.1 * bathDen v emax + q * bathNum u v e emax * r.2) * ((p + q) * bathDen v emax)
  generalize q * bathNum u v e emax = a
  generalize p * r.1 * bathDen v emax = x
  generalize r.2 = b
  generalize bathDen v emax = c
  generalize p + q = t
  have e1 : a * (t * b * c) = a * b * (t * c) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, Nat.add_mul]
  exact Nat.le_add_left _ _

def coolingProtocol : List Step :=
  [.adia, .iso 1 2 1 1, .adia, .iso 1 4 1 1, .adia, .iso 1 8 1 1,
   .mix 3 1 1 16 1 1, .iso 1 1024 1 1]

theorem cooling_instance :
    run coolingProtocol (1, 1) = (1, 1024) := by decide

theorem cooling_instance_ok : ∀ s ∈ coolingProtocol, s.ok := by
  intro s hs
  cases hs with
  | head => exact trivial
  | tail _ hs => cases hs with
  | head => exact ⟨Nat.one_pos, by decide⟩
  | tail _ hs => cases hs with
  | head => exact trivial
  | tail _ hs => cases hs with
  | head => exact ⟨Nat.one_pos, by decide⟩
  | tail _ hs => cases hs with
  | head => exact trivial
  | tail _ hs => cases hs with
  | head => exact ⟨Nat.one_pos, by decide⟩
  | tail _ hs => cases hs with
  | head => exact ⟨Nat.one_pos, by decide, by decide⟩
  | tail _ hs => cases hs with
  | head => exact ⟨Nat.one_pos, by decide⟩
  | tail _ hs => cases hs

end DiscreteMath.Thermo.ThirdLawTwoLevel
