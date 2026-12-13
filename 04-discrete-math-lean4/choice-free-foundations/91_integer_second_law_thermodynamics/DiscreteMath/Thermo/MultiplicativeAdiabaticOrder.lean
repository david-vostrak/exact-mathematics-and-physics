-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Multiplicative Form of a Finite-Grid Analogue of Lieb–Yngvason

Positive rationals `PosQ`, a system whose accessibility preorder is induced by a
multiplicative state count `ω` with `ω (x ∘ y) = ω x * ω y`, accessibility of composite
states, invariance under powers, the ideal-gas count `u^3 v^2`, strict comparability of
`2^p` and `3^q`, and a multiplicative Carnot inequality.
-/

namespace DiscreteMath.Thermo.MultiplicativeAdiabaticOrder

structure PosQ where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def lt (a b : PosQ) : Prop := a.num * b.den < b.num * a.den
def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den

def mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.num_pos b.num_pos, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : PosQ) (k : Nat) : PosQ :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.num_pos, Nat.pow_pos a.den_pos⟩

def ofNat (n : Nat) (h : 0 < n) : PosQ := ⟨n, 1, h, Nat.one_pos⟩

theorem mul_cross (a b c d : PosQ) :
    (mul a b).num * (mul c d).den = (a.num * c.den) * (b.num * d.den) := by
  simp only [mul]
  rw [Nat.mul_mul_mul_comm]

theorem mul_le_mul {a b c d : PosQ} (h1 : le a c) (h2 : le b d) : le (mul a b) (mul c d) := by
  unfold le at *
  rw [mul_cross a b c d, mul_cross c d a b]
  exact Nat.mul_le_mul h1 h2

theorem mul_lt_mul_of_lt_of_le {a b c d : PosQ} (h1 : lt a c) (h2 : le b d) :
    lt (mul a b) (mul c d) := by
  unfold lt le at *
  rw [mul_cross a b c d, mul_cross c d a b]
  have hb : 0 < b.num * d.den := Nat.mul_pos b.num_pos d.den_pos
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hb) (Nat.mul_le_mul_left _ h2)

theorem nat_pow_lt_iff {x y k : Nat} (hk : 0 < k) : x < y ↔ x ^ k < y ^ k := by
  constructor
  · intro h
    exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hk)
  · intro h
    exact Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h (Nat.pow_le_pow_left hle k))

theorem pow_lt_iff (a b : PosQ) {k : Nat} (hk : 0 < k) : lt a b ↔ lt (pow a k) (pow b k) := by
  unfold lt pow
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact nat_pow_lt_iff hk

theorem nat_pow_le_iff {x y k : Nat} (hk : 0 < k) : x ≤ y ↔ x ^ k ≤ y ^ k := by
  constructor
  · intro h
    exact Nat.pow_le_pow_left h k
  · intro h
    exact Nat.le_of_not_lt (fun hlt => Nat.not_le_of_lt ((nat_pow_lt_iff hk).mp hlt) h)

theorem pow_le_iff (a b : PosQ) {k : Nat} (hk : 0 < k) : le a b ↔ le (pow a k) (pow b k) := by
  unfold le pow
  simp only
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact nat_pow_le_iff hk

end PosQ

structure LYSystem (State : Type) where
  comp : State → State → State
  omega : State → PosQ
  omega_comp : ∀ x y, omega (comp x y) = PosQ.mul (omega x) (omega y)

def LYSystem.acc {S : Type} (L : LYSystem S) (x y : S) : Prop := PosQ.le (L.omega x) (L.omega y)

theorem composite_acc_iff {S : Type} (L : LYSystem S) (a b c d : S) :
    L.acc (L.comp a b) (L.comp c d) ↔
      PosQ.le (PosQ.mul (L.omega a) (L.omega b)) (PosQ.mul (L.omega c) (L.omega d)) := by
  unfold LYSystem.acc
  rw [L.omega_comp, L.omega_comp]

theorem composite_acc_of_parts {S : Type} (L : LYSystem S) {a b c d : S}
    (h1 : L.acc a c) (h2 : L.acc b d) : L.acc (L.comp a b) (L.comp c d) := by
  rw [composite_acc_iff]
  exact PosQ.mul_le_mul h1 h2

theorem acc_iff_pow {S : Type} (L : LYSystem S) (x y : S) {k : Nat} (hk : 0 < k) :
    L.acc x y ↔ PosQ.le (PosQ.pow (L.omega x) k) (PosQ.pow (L.omega y) k) :=
  PosQ.pow_le_iff _ _ hk

def gasOmegaSq (u v : Nat) : Nat := u ^ 3 * v ^ 2

theorem gasOmegaSq_comp (u1 v1 u2 v2 : Nat) :
    gasOmegaSq (u1 * u2) (v1 * v2) = gasOmegaSq u1 v1 * gasOmegaSq u2 v2 := by
  unfold gasOmegaSq
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_mul_mul_comm]

theorem three_pow_mod_two (q : Nat) : 3 ^ q % 2 = 1 := by
  rw [Nat.pow_mod]
  show 1 ^ q % 2 = 1
  rw [Nat.one_pow]

theorem two_pow_mod_two {p : Nat} (hp : 0 < p) : 2 ^ p % 2 = 0 := by
  rw [Nat.pow_mod]
  show 0 ^ p % 2 = 0
  rw [Nat.zero_pow hp]

theorem two_pow_ne_three_pow (p q : Nat) (h : 0 < p + q) : 2 ^ p ≠ 3 ^ q := by
  intro e
  cases p with
  | zero =>
    have hq : 0 < q := by simpa using h
    have h3 : 3 ≤ 3 ^ q := by
      have := Nat.pow_le_pow_right (show 0 < 3 by decide) hq
      simpa using this
    rw [Nat.pow_zero] at e
    rw [← e] at h3
    exact absurd h3 (by decide)
  | succ p =>
    have h2 := two_pow_mod_two (Nat.succ_pos p)
    rw [e, three_pow_mod_two] at h2
    exact absurd h2 (by decide)

theorem two_three_strict_comparable (p q : Nat) (h : 0 < p + q) :
    2 ^ p < 3 ^ q ∨ 3 ^ q < 2 ^ p := by
  rcases Nat.lt_trichotomy (2 ^ p) (3 ^ q) with hl | he | hg
  · exact Or.inl hl
  · exact absurd he (two_pow_ne_three_pow p q h)
  · exact Or.inr hg

theorem two_three_states_strict {S : Type} (L : LYSystem S) (x y : S) (p q : Nat)
    (hx : L.omega x = PosQ.ofNat (2 ^ p) (Nat.pow_pos (n := p) (by decide)))
    (hy : L.omega y = PosQ.ofNat (3 ^ q) (Nat.pow_pos (n := q) (by decide)))
    (h : 0 < p + q) :
    (L.acc x y ∧ ¬ L.acc y x) ∨ (L.acc y x ∧ ¬ L.acc x y) := by
  unfold LYSystem.acc
  rw [hx, hy]
  unfold PosQ.le PosQ.ofNat
  simp only [Nat.mul_one]
  rcases two_three_strict_comparable p q h with hl | hg
  · exact Or.inl ⟨Nat.le_of_lt hl, Nat.not_le_of_lt hl⟩
  · exact Or.inr ⟨Nat.le_of_lt hg, Nat.not_le_of_lt hg⟩

theorem carnot_mult {hotI hotF coldI coldF : PosQ}
    (hacc : PosQ.le (PosQ.mul hotI coldI) (PosQ.mul hotF coldF))
    (hloss : PosQ.lt hotF hotI) :
    PosQ.lt coldI coldF := by
  unfold PosQ.le PosQ.lt PosQ.mul at *
  simp only at hacc
  apply Nat.lt_of_not_le
  intro hc
  have hstrict : (hotF.num * hotI.den) * (coldF.num * coldI.den)
      < (hotI.num * hotF.den) * (coldI.num * coldF.den) :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hloss (Nat.mul_pos coldF.num_pos coldI.den_pos))
      (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_mul_mul_comm hotF.num, Nat.mul_mul_mul_comm hotI.num] at hstrict
  exact Nat.not_le_of_lt hstrict hacc

end DiscreteMath.Thermo.MultiplicativeAdiabaticOrder
