-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Statistical.LeeYangFinite

macro "lyNorm" : tactic => `(tactic| (
  (try simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *);
  (all_goals try simp only [← Int.mul_assoc, Int.reduceMul] at *);
  all_goals omega))

macro "lyNormN" : tactic => `(tactic| (
  (try simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at *);
  (all_goals try simp only [← Nat.mul_assoc, Nat.reduceMul] at *);
  all_goals omega))

theorem k3_partition_factor (u v z : Int) :
    v*v + 3*u*u*z + 3*u*u*z*z + v*v*z*z*z
      = (1 + z) * (v*v + (3*u*u - v*v) * z + v*v*z*z) := by
  lyNorm

theorem k3_disc_identity (s t : Int) :
    (2*t)*(2*t) - (3*s - t)*(3*s - t) = 3 * ((t - s) * (t + 3*s)) := by
  lyNorm

theorem k3_lee_yang_ferro (u v : Nat) (h : u ≤ v) :
    ((3*(u:Int)*u - (v:Int)*v)) * (3*(u:Int)*u - (v:Int)*v) ≤ 4 * ((v:Int)*v) * ((v:Int)*v) := by
  have hs : (u:Int)*u ≤ (v:Int)*v := by
    have := Nat.mul_le_mul h h
    exact_mod_cast this
  have h0 : (0:Int) ≤ (u:Int)*u := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg u)
  have hid := k3_disc_identity ((u:Int)*u) ((v:Int)*v)
  have hp : 0 ≤ ((v:Int)*v - (u:Int)*u) * ((v:Int)*v + 3*((u:Int)*u)) :=
    Int.mul_nonneg (by omega) (by omega)
  have e1 : 3*(u:Int)*u = 3*((u:Int)*u) := Int.mul_assoc 3 u u
  have e2 : 4 * ((v:Int)*v) * ((v:Int)*v) = (2*((v:Int)*v))*(2*((v:Int)*v)) := by
    lyNorm
  rw [e1, e2]
  omega

theorem k3_lee_yang_antiferro (u v : Nat) (h : v < u) :
    4 * ((v:Int)*v) * ((v:Int)*v) < ((3*(u:Int)*u - (v:Int)*v)) * (3*(u:Int)*u - (v:Int)*v) := by
  have hs : (v:Int)*v < (u:Int)*u := by
    have := Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (Nat.zero_lt_of_lt h)
    exact_mod_cast this
  have h0 : (0:Int) ≤ (v:Int)*v := Int.mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg v)
  have hid := k3_disc_identity ((u:Int)*u) ((v:Int)*v)
  have hp : 0 < ((u:Int)*u - (v:Int)*v) * ((v:Int)*v + 3*((u:Int)*u)) :=
    Int.mul_pos (by omega) (by omega)
  have hn : ((v:Int)*v - (u:Int)*u) * ((v:Int)*v + 3*((u:Int)*u))
      = -(((u:Int)*u - (v:Int)*v) * ((v:Int)*v + 3*((u:Int)*u))) := by
    rw [← Int.neg_mul]; congr 1; omega
  have e1 : 3*(u:Int)*u = 3*((u:Int)*u) := Int.mul_assoc 3 u u
  have e2 : 4 * ((v:Int)*v) * ((v:Int)*v) = (2*((v:Int)*v))*(2*((v:Int)*v)) := by
    lyNorm
  rw [e1, e2]
  rw [hn] at hid
  omega

theorem ly_unit_circle_certificate (w B : Int) :
    ((-B)*(-B) - (4*w*w - B*B)) + 2*B*(-B) + 4*w*w = 0 ∧ (-B) + B = 0 ∧
    (-B)*(-B) + (4*w*w - B*B) = 4*w*w := by
  refine ⟨?_, ?_, ?_⟩
  · lyNorm
  · omega
  · lyNorm

theorem k2_lee_yang_iff (u v : Nat) :
    (2*u)*(2*u) ≤ 4*v*v ↔ u ≤ v := by
  have e : (2*u)*(2*u) = 4*(u*u) := by lyNormN
  have e' : 4*v*v = 4*(v*v) := Nat.mul_assoc 4 v v
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have := Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (Nat.zero_lt_of_lt hlt)
    omega
  · intro h
    have := Nat.mul_le_mul h h
    omega

theorem sanov_binary_power_identity (m a b : Nat) :
    (m*(a+b))^(m*(a+b)) * ((a^a * b^b)^m)
      = ((a+b)^(a+b))^m * ((m*a)^(m*a) * (m*b)^(m*b)) := by
  rw [Nat.mul_pow m (a+b), Nat.mul_pow m a, Nat.mul_pow m b, Nat.mul_pow (a^a) (b^b) m,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_add m a b, Nat.pow_add m,
    Nat.mul_comm a m, Nat.mul_comm b m, Nat.mul_comm (a+b) m, Nat.mul_add m a b]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem sanov_ternary_power_identity (m a b c : Nat) :
    (m*(a+b+c))^(m*(a+b+c)) * ((a^a * b^b * c^c)^m)
      = ((a+b+c)^(a+b+c))^m * ((m*a)^(m*a) * (m*b)^(m*b) * (m*c)^(m*c)) := by
  rw [Nat.mul_pow m (a+b+c), Nat.mul_pow m a, Nat.mul_pow m b, Nat.mul_pow m c,
    Nat.mul_pow (a^a * b^b) (c^c) m, Nat.mul_pow (a^a) (b^b) m,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_add m (a+b) c, Nat.mul_add m a b, Nat.pow_add m, Nat.pow_add m,
    Nat.mul_comm a m, Nat.mul_comm b m, Nat.mul_comm c m, Nat.mul_comm (a+b+c) m,
    Nat.mul_add m (a+b) c, Nat.mul_add m a b]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2^m := by
  induction m with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem poly_le_exp_modulus (m j : Nat) : (m + 1)^j ≤ 2^(m*j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (succ_le_two_pow m) j

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

structure BW where
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
deriving DecidableEq, Repr

def BW.collide (a b c d : Nat) : BW × BW := (⟨a+1, b+1, c, d⟩, ⟨a, b, c+1, d+1⟩)

def BW.mass (s : BW) : Nat := s.n1 + s.n2 + s.n3 + s.n4
def BW.px (s : BW) : Int := (s.n1 : Int) - s.n2
def BW.py (s : BW) : Int := (s.n3 : Int) - s.n4
def BW.denom (s : BW) : Nat := fact s.n1 * fact s.n2 * fact s.n3 * fact s.n4

theorem broadwell_conservation (a b c d : Nat) :
    (BW.collide a b c d).1.mass = (BW.collide a b c d).2.mass ∧
    (BW.collide a b c d).1.px = (BW.collide a b c d).2.px ∧
    (BW.collide a b c d).1.py = (BW.collide a b c d).2.py := by
  simp only [BW.collide, BW.mass, BW.px, BW.py]
  refine ⟨by omega, by omega, by omega⟩

theorem broadwell_denoms (a b c d : Nat) :
    (BW.collide a b c d).1.denom = (fact a * fact b * fact c * fact d) * ((a+1)*(b+1)) ∧
    (BW.collide a b c d).2.denom = (fact a * fact b * fact c * fact d) * ((c+1)*(d+1)) := by
  simp only [BW.collide, BW.denom, fact]
  refine ⟨?_, ?_⟩ <;> simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem broadwell_weight_ratio (a b c d : Nat) :
    (BW.collide a b c d).1.denom * ((c+1)*(d+1))
      = (BW.collide a b c d).2.denom * ((a+1)*(b+1)) := by
  obtain ⟨h1, h2⟩ := broadwell_denoms a b c d
  rw [h1, h2]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem broadwell_h_theorem (a b c d : Nat) :
    (BW.collide a b c d).2.denom ≤ (BW.collide a b c d).1.denom
      ↔ (c+1)*(d+1) ≤ (a+1)*(b+1) := by
  obtain ⟨h1, h2⟩ := broadwell_denoms a b c d
  rw [h1, h2]
  have hp : 0 < fact a * fact b * fact c * fact d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)) (fact_pos d)
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hp, fun h => Nat.mul_le_mul_left _ h⟩

theorem broadwell_h_theorem_strict (a b c d : Nat) :
    (BW.collide a b c d).2.denom < (BW.collide a b c d).1.denom
      ↔ (c+1)*(d+1) < (a+1)*(b+1) := by
  obtain ⟨h1, h2⟩ := broadwell_denoms a b c d
  rw [h1, h2]
  have hp : 0 < fact a * fact b * fact c * fact d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)) (fact_pos d)
  exact ⟨fun h => Nat.lt_of_not_le (fun h' => Nat.not_le_of_lt h (Nat.mul_le_mul_left _ h')),
    fun h => Nat.mul_lt_mul_of_pos_left h hp⟩

def BW.equilibrium (s : BW) : Prop :=
  s.n1 * s.n2 ≤ (s.n3 + 1) * (s.n4 + 1) ∧ s.n3 * s.n4 ≤ (s.n1 + 1) * (s.n2 + 1)

instance (s : BW) : Decidable s.equilibrium := by unfold BW.equilibrium; exact inferInstance

theorem broadwell_maxwellian_instance : (BW.mk 3 3 3 3).equilibrium := by decide
theorem broadwell_far_instance : ¬ (BW.mk 4 4 0 0).equilibrium := by decide
theorem broadwell_relax_instance :
    (BW.mk 2 2 2 2).denom < (BW.mk 4 4 0 0).denom ∧ (BW.mk 2 2 2 2).equilibrium := by decide

def BW.sameInvariants (s t : BW) : Prop := s.mass = t.mass ∧ s.px = t.px ∧ s.py = t.py

theorem broadwell_improving_step (s : BW) (h : ¬ s.equilibrium) :
    ∃ t : BW, t.denom < s.denom ∧ BW.sameInvariants s t := by
  obtain ⟨n1, n2, n3, n4⟩ := s
  simp only [BW.equilibrium] at h
  by_cases hf : n1 * n2 ≤ (n3 + 1) * (n4 + 1)
  · have hr : (n1 + 1) * (n2 + 1) < n3 * n4 := by
      apply Nat.lt_of_not_le; intro hc; exact h ⟨hf, hc⟩
    obtain ⟨c, rfl⟩ : ∃ c, n3 = c + 1 := ⟨n3 - 1, by
      cases n3 with
      | zero => simp at hr
      | succ k => simp⟩
    obtain ⟨d, rfl⟩ : ∃ d, n4 = d + 1 := ⟨n4 - 1, by
      cases n4 with
      | zero => simp at hr
      | succ k => simp⟩
    refine ⟨⟨n1 + 1, n2 + 1, c, d⟩, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := broadwell_denoms n1 n2 c d
      have e1 : (BW.mk n1 n2 (c + 1) (d + 1)).denom = (BW.collide n1 n2 c d).2.denom := rfl
      have e2 : (BW.mk (n1 + 1) (n2 + 1) c d).denom = (BW.collide n1 n2 c d).1.denom := rfl
      rw [e1, e2, h1, h2]
      have hp : 0 < fact n1 * fact n2 * fact c * fact d :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos n1) (fact_pos n2)) (fact_pos c)) (fact_pos d)
      exact Nat.mul_lt_mul_of_pos_left hr hp
    · simp only [BW.sameInvariants, BW.mass, BW.px, BW.py]
      refine ⟨by omega, by omega, by omega⟩
  · have hf' : (n3 + 1) * (n4 + 1) < n1 * n2 := Nat.lt_of_not_le hf
    obtain ⟨a, rfl⟩ : ∃ a, n1 = a + 1 := ⟨n1 - 1, by
      cases n1 with
      | zero => simp at hf'
      | succ k => simp⟩
    obtain ⟨b, rfl⟩ : ∃ b, n2 = b + 1 := ⟨n2 - 1, by
      cases n2 with
      | zero => simp at hf'
      | succ k => simp⟩
    refine ⟨⟨a, b, n3 + 1, n4 + 1⟩, ?_, ?_⟩
    · exact (broadwell_h_theorem_strict a b n3 n4).mpr hf'
    · simp only [BW.sameInvariants, BW.mass, BW.px, BW.py]
      refine ⟨by omega, by omega, by omega⟩

theorem broadwell_reaches_equilibrium : ∀ (k : Nat) (s : BW), s.denom ≤ k →
    ∃ t : BW, t.equilibrium ∧ t.denom ≤ s.denom ∧ BW.sameInvariants s t
  | 0, s, hk => by
    have h0 : 0 < s.denom :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
    exact absurd hk (Nat.not_le_of_lt h0)
  | k + 1, s, hk => by
    cases (inferInstance : Decidable s.equilibrium) with
    | isTrue he => exact ⟨s, he, Nat.le_refl _, rfl, rfl, rfl⟩
    | isFalse he =>
      obtain ⟨t, ht, hinv⟩ := broadwell_improving_step s he
      obtain ⟨w, hw, hwd, hwinv⟩ :=
        broadwell_reaches_equilibrium k t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ht hk))
      refine ⟨w, hw, Nat.le_trans hwd (Nat.le_of_lt ht), ?_⟩
      obtain ⟨a1, a2, a3⟩ := hinv
      obtain ⟨b1, b2, b3⟩ := hwinv
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

theorem bf_identity (x y A B : Int) :
    (x*A - y*B)*(x*A - y*B) + (x*B + y*A)*(x*B + y*A) = (x*x + y*y)*(A*A + B*B) := by
  lyNorm

theorem moebius_identity (u v d x y : Int) :
    ((v*d + u*x)*(v*d + u*x) + (u*y)*(u*y)) - ((u*d + v*x)*(u*d + v*x) + (v*y)*(v*y))
      = (v*v - u*u) * (d*d - (x*x + y*y)) := by
  lyNorm

theorem sq_nonneg' (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sq_eq_zero' {a : Int} (h : a*a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'

theorem asano_edge_no_zero (u v d1 d2 x1 y1 x2 y2 : Int)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h1 : x1*x1 + y1*y1 < d1*d1) (h2 : x2*x2 + y2*y2 < d2*d2)
    (hre : v*d1*d2 + u*x1*d2 + u*d1*x2 + v*(x1*x2 - y1*y2) = 0)
    (him : u*y1*d2 + u*d1*y2 + v*(x1*y2 + y1*x2) = 0) : False := by
  have eA : x1*(u*d2 + v*x2) - y1*(v*y2) = -(d1*(v*d2 + u*x2)) := by
    have : x1*(u*d2 + v*x2) - y1*(v*y2) + d1*(v*d2 + u*x2)
        = v*d1*d2 + u*x1*d2 + u*d1*x2 + v*(x1*x2 - y1*y2) := by lyNorm
    omega
  have eB : x1*(v*y2) + y1*(u*d2 + v*x2) = -(d1*(u*y2)) := by
    have : x1*(v*y2) + y1*(u*d2 + v*x2) + d1*(u*y2)
        = u*y1*d2 + u*d1*y2 + v*(x1*y2 + y1*x2) := by lyNorm
    omega
  have hbf := bf_identity x1 y1 (u*d2 + v*x2) (v*y2)
  rw [eA, eB] at hbf
  have hsq : (-(d1*(v*d2 + u*x2)))*(-(d1*(v*d2 + u*x2))) + (-(d1*(u*y2)))*(-(d1*(u*y2)))
      = d1*d1*((v*d2 + u*x2)*(v*d2 + u*x2) + (u*y2)*(u*y2)) := by lyNorm
  rw [hsq] at hbf
  have hmo := moebius_identity u v d2 x2 y2
  have hvu : 0 ≤ v*v - u*u := by
    have := Int.mul_le_mul huv huv hu (by omega)
    omega
  have hgap : 0 < d2*d2 - (x2*x2 + y2*y2) := by omega
  have hprod : 0 ≤ (v*v - u*u) * (d2*d2 - (x2*x2 + y2*y2)) := Int.mul_nonneg hvu (by omega)
  have hA := sq_nonneg' (u*d2 + v*x2)
  have hB := sq_nonneg' (v*y2)
  have hd1sq : 0 < d1*d1 := Int.mul_pos hd1 hd1
  by_cases hpos : 0 < (u*d2 + v*x2)*(u*d2 + v*x2) + (v*y2)*(v*y2)
  · have hlt := Int.mul_lt_mul_of_pos_right h1 hpos
    have hle : d1*d1*((u*d2 + v*x2)*(u*d2 + v*x2) + (v*y2)*(v*y2))
        ≤ d1*d1*((v*d2 + u*x2)*(v*d2 + u*x2) + (u*y2)*(u*y2)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hc : d1*d1*((u*d2 + v*x2)*(u*d2 + v*x2) + (v*y2)*(v*y2))
        = ((u*d2 + v*x2)*(u*d2 + v*x2) + (v*y2)*(v*y2)) * (d1*d1) := Int.mul_comm _ _
    omega
  · have hA0 : (u*d2 + v*x2)*(u*d2 + v*x2) = 0 := by omega
    have hB0 : (v*y2)*(v*y2) = 0 := by omega
    have hA1 : u*d2 + v*x2 = 0 := sq_eq_zero' hA0
    have hB1 : v*y2 = 0 := sq_eq_zero' hB0
    have hy2 : y2 = 0 := by
      rcases Int.mul_eq_zero.mp hB1 with h | h
      · omega
      · exact h
    have hCD : d1*d1*((v*d2 + u*x2)*(v*d2 + u*x2) + (u*y2)*(u*y2)) = 0 := by
      rw [hbf, hA1, hB1]; simp
    have hCD0 : (v*d2 + u*x2)*(v*d2 + u*x2) + (u*y2)*(u*y2) = 0 := by
      rcases Int.mul_eq_zero.mp hCD with h | h
      · omega
      · exact h
    have hz : (v*v - u*u) * (d2*d2 - (x2*x2 + y2*y2)) = 0 := by
      rw [← hmo, hCD0, hA1, hB1]; simp
    have hvv : v*v - u*u = 0 := by
      rcases Int.mul_eq_zero.mp hz with h | h
      · exact h
      · omega
    have huv' : u = v := by
      by_cases hlt : u < v
      · have := Int.mul_lt_mul' (Int.le_of_lt hlt) hlt hu hv
        omega
      · omega
    subst huv'
    have hx : d2 + x2 = 0 := by
      have : u*(d2 + x2) = 0 := by rw [Int.mul_add]; exact hA1
      rcases Int.mul_eq_zero.mp this with h | h
      · omega
      · exact h
    have hx2 : x2 = -d2 := by omega
    subst hx2
    subst hy2
    have : (-d2)*(-d2) = d2*d2 := Int.neg_mul_neg d2 d2
    omega

def nrm (a b : Int) : Int := a*a + b*b

theorem nrm_nonneg (a b : Int) : 0 ≤ nrm a b := by
  unfold nrm
  have := sq_nonneg' a
  have := sq_nonneg' b
  omega

theorem nrm_mul (p1 p2 q1 q2 : Int) :
    nrm (p1*q1 - p2*q2) (p1*q2 + p2*q1) = nrm p1 p2 * nrm q1 q2 := by
  unfold nrm; lyNorm

def KRe (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 : Int) : Int :=
  Ar*d1*d2 + (Br*x1 - Bi*y1)*d2 + d1*(Cr*x2 - Ci*y2) + (Dr*(x1*x2 - y1*y2) - Di*(x1*y2 + y1*x2))

def KIm (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 : Int) : Int :=
  Ai*d1*d2 + (Br*y1 + Bi*x1)*d2 + d1*(Cr*y2 + Ci*x2) + (Dr*(x1*y2 + y1*x2) + Di*(x1*x2 - y1*y2))

def AsanoHyp (Ar Ai Br Bi Cr Ci Dr Di : Int) : Prop :=
  ∀ x1 y1 d1 x2 y2 d2 : Int, 0 < d1 → 0 < d2 →
    x1*x1 + y1*y1 < d1*d1 → x2*x2 + y2*y2 < d2*d2 →
    ¬ (KRe Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 = 0 ∧
       KIm Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 = 0)

theorem nrm_pos_of_gt {p1 p2 q1 q2 : Int} (h : nrm p1 p2 < nrm q1 q2) : 0 < nrm q1 q2 := by
  have := nrm_nonneg p1 p2
  omega

theorem asano_real_slice_1 (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) (s d : Int) (hd : 0 < d) (hs : s*s < d*d) :
    nrm (Cr*d + Dr*s) (Ci*d + Di*s) ≤ nrm (Ar*d + Br*s) (Ai*d + Bi*s) := by
  apply Int.not_lt.mp
  intro hlt
  have hq := nrm_pos_of_gt hlt
  apply hyp s 0 d (-((Ar*d + Br*s)*(Cr*d + Dr*s) + (Ai*d + Bi*s)*(Ci*d + Di*s)))
    (-((Ai*d + Bi*s)*(Cr*d + Dr*s) - (Ar*d + Br*s)*(Ci*d + Di*s)))
    (nrm (Cr*d + Dr*s) (Ci*d + Di*s)) hd hq (by omega)
  · have hm := nrm_mul (Ar*d + Br*s) (Ai*d + Bi*s) (Cr*d + Dr*s) (-(Ci*d + Di*s))
    have hlt2 := Int.mul_lt_mul_of_pos_right hlt hq
    have e1 : nrm (Cr*d + Dr*s) (-(Ci*d + Di*s)) = nrm (Cr*d + Dr*s) (Ci*d + Di*s) := by
      unfold nrm; lyNorm
    rw [e1] at hm
    unfold nrm at hm hlt2 ⊢
    lyNorm
  · constructor
    · unfold KRe nrm; lyNorm
    · unfold KIm nrm; lyNorm

theorem asano_real_slice_2 (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) (s d : Int) (hd : 0 < d) (hs : s*s < d*d) :
    nrm (Br*d + Dr*s) (Bi*d + Di*s) ≤ nrm (Ar*d + Cr*s) (Ai*d + Ci*s) := by
  apply Int.not_lt.mp
  intro hlt
  have hq := nrm_pos_of_gt hlt
  apply hyp (-((Ar*d + Cr*s)*(Br*d + Dr*s) + (Ai*d + Ci*s)*(Bi*d + Di*s)))
    (-((Ai*d + Ci*s)*(Br*d + Dr*s) - (Ar*d + Cr*s)*(Bi*d + Di*s)))
    (nrm (Br*d + Dr*s) (Bi*d + Di*s)) s 0 d hq hd ?_ (by omega)
  · constructor
    · unfold KRe nrm; lyNorm
    · unfold KIm nrm; lyNorm
  · have hm := nrm_mul (Ar*d + Cr*s) (Ai*d + Ci*s) (Br*d + Dr*s) (-(Bi*d + Di*s))
    have hlt2 := Int.mul_lt_mul_of_pos_right hlt hq
    have e1 : nrm (Br*d + Dr*s) (-(Bi*d + Di*s)) = nrm (Br*d + Dr*s) (Bi*d + Di*s) := by
      unfold nrm; lyNorm
    rw [e1] at hm
    unfold nrm at hm hlt2 ⊢
    lyNorm

theorem asano_norm_bound (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) (s d : Int) (hd : 0 < d) (hs : s*s < d*d) :
    nrm Dr Di * (s*s) ≤ nrm Ar Ai * (d*d) := by
  have h1 := asano_real_slice_1 Ar Ai Br Bi Cr Ci Dr Di hyp s d hd hs
  have h2 := asano_real_slice_1 Ar Ai Br Bi Cr Ci Dr Di hyp (-s) d hd (by
    have : (-s)*(-s) = s*s := Int.neg_mul_neg s s
    omega)
  have h3 := asano_real_slice_2 Ar Ai Br Bi Cr Ci Dr Di hyp s d hd hs
  have h4 := asano_real_slice_2 Ar Ai Br Bi Cr Ci Dr Di hyp (-s) d hd (by
    have : (-s)*(-s) = s*s := Int.neg_mul_neg s s
    omega)
  have hbc : 0 ≤ (nrm Br Bi + nrm Cr Ci) * (d*d - s*s) :=
    Int.mul_nonneg (by have := nrm_nonneg Br Bi; have := nrm_nonneg Cr Ci; omega) (by omega)
  unfold nrm at h1 h2 h3 h4 hbc ⊢
  lyNorm

theorem asano_norm_ineq (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) : nrm Dr Di ≤ nrm Ar Ai := by
  apply Int.not_lt.mp
  intro hlt
  have ha := nrm_nonneg Ar Ai
  have hb := asano_norm_bound Ar Ai Br Bi Cr Ci Dr Di hyp (2 * nrm Ar Ai + 1) (2 * nrm Ar Ai + 2)
    (by omega) (by
      generalize nrm Ar Ai = a at *
      have : 0 ≤ a*a := sq_nonneg' a
      lyNorm)
  generalize nrm Ar Ai = a at *
  generalize nrm Dr Di = dd at *
  have hs : 0 ≤ (2*a + 1)*(2*a + 1) := sq_nonneg' _
  have hm := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ dd by omega) hs
  have hcube : 0 ≤ a*a*a := Int.mul_nonneg (sq_nonneg' a) ha
  lyNorm

theorem asano_origin (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) : 0 < nrm Ar Ai := by
  have h := hyp 0 0 1 0 0 1 (by decide) (by decide) (by decide) (by decide)
  simp only [KRe, KIm] at h
  have h' : ¬ (Ar = 0 ∧ Ai = 0) := by
    intro ⟨e1, e2⟩; apply h; constructor <;> (rw [e1] at *; rw [e2] at *; simp)
  unfold nrm
  have := sq_nonneg' Ar
  have := sq_nonneg' Ai
  by_cases h0 : Ar*Ar + Ai*Ai = 0
  · exfalso; apply h'
    exact ⟨sq_eq_zero' (by have := sq_nonneg' Ar; have := sq_nonneg' Ai; omega),
      sq_eq_zero' (by have := sq_nonneg' Ar; have := sq_nonneg' Ai; omega)⟩
  · omega

theorem asano_contraction (Ar Ai Br Bi Cr Ci Dr Di : Int)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) (x y d : Int) (hd : 0 < d) (hz : x*x + y*y < d*d) :
    ¬ (Ar*d + (Dr*x - Di*y) = 0 ∧ Ai*d + (Dr*y + Di*x) = 0) := by
  intro ⟨e1, e2⟩
  have hDA := asano_norm_ineq Ar Ai Br Bi Cr Ci Dr Di hyp
  have hA := asano_origin Ar Ai Br Bi Cr Ci Dr Di hyp
  have hm := nrm_mul Dr Di x y
  have hr : Dr*x - Di*y = -(Ar*d) := by omega
  have hi : Dr*y + Di*x = -(Ai*d) := by omega
  rw [hr, hi] at hm
  have e3 : nrm (-(Ar*d)) (-(Ai*d)) = nrm Ar Ai * (d*d) := by unfold nrm; lyNorm
  rw [e3] at hm
  have hZ := nrm_nonneg x y
  have hle := Int.mul_le_mul_of_nonneg_right hDA hZ
  have hlt : nrm Ar Ai * nrm x y < nrm Ar Ai * (d*d) :=
    Int.mul_lt_mul_of_pos_left (by unfold nrm; exact hz) hA
  omega

theorem edge_asano_hyp (u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    AsanoHyp v 0 u 0 u 0 v 0 := by
  intro x1 y1 d1 x2 y2 d2 hd1 hd2 h1 h2 ⟨hr, hi⟩
  apply asano_edge_no_zero u v d1 d2 x1 y1 x2 y2 hu huv hv hd1 hd2 h1 h2
  · unfold KRe at hr; lyNorm
  · unfold KIm at hi; lyNorm

theorem nrm_pos_iff_ne (a b : Int) : 0 < nrm a b ↔ ¬ (a = 0 ∧ b = 0) := by
  constructor
  · intro h ⟨ha, hb⟩; subst ha; subst hb; unfold nrm at h; simp at h
  · intro h
    have ha := sq_nonneg' a
    have hb := sq_nonneg' b
    unfold nrm
    by_cases h0 : a*a + b*b = 0
    · exfalso; exact h ⟨sq_eq_zero' (by omega), sq_eq_zero' (by omega)⟩
    · omega

theorem gi_mul_ne_zero (p1 p2 q1 q2 : Int) (hp : ¬ (p1 = 0 ∧ p2 = 0)) (hq : ¬ (q1 = 0 ∧ q2 = 0)) :
    ¬ (p1*q1 - p2*q2 = 0 ∧ p1*q2 + p2*q1 = 0) := by
  rw [← nrm_pos_iff_ne] at hp hq ⊢
  rw [nrm_mul]
  exact Int.mul_pos hp hq

theorem p3_lee_yang (u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (x1 y1 d1 x3 y3 d3 x y d : Int) (hd1 : 0 < d1) (hd3 : 0 < d3) (hd : 0 < d)
    (h1 : x1*x1 + y1*y1 < d1*d1) (h3 : x3*x3 + y3*y3 < d3*d3) (hz : x*x + y*y < d*d) :
    let ar := v*d1 + u*x1
    let ai := u*y1
    let br := u*d1 + v*x1
    let bi := v*y1
    let gr := v*d3 + u*x3
    let gi := u*y3
    let er := u*d3 + v*x3
    let ei := v*y3
    ¬ ((ar*gr - ai*gi)*d + ((br*er - bi*ei)*x - (br*ei + bi*er)*y) = 0 ∧
       (ar*gi + ai*gr)*d + ((br*er - bi*ei)*y + (br*ei + bi*er)*x) = 0) := by
  intro ar ai br bi gr gi er ei
  have hyp : AsanoHyp (ar*gr - ai*gi) (ar*gi + ai*gr) (br*gr - bi*gi) (br*gi + bi*gr)
      (ar*er - ai*ei) (ar*ei + ai*er) (br*er - bi*ei) (br*ei + bi*er) := by
    intro p1 q1 e1 p2 q2 e2 he1 he2 hp1 hp2 hK
    have f1 : ¬ (ar*e1 + (br*p1 - bi*q1) = 0 ∧ ai*e1 + (br*q1 + bi*p1) = 0) := by
      intro ⟨r1, r2⟩
      apply asano_edge_no_zero u v d1 e1 x1 y1 p1 q1 hu huv hv hd1 he1 h1 hp1
      · have : ar*e1 + (br*p1 - bi*q1) = 0 := r1
        simp only [ar, br, bi] at this; lyNorm
      · have : ai*e1 + (br*q1 + bi*p1) = 0 := r2
        simp only [ai, br, bi] at this; lyNorm
    have f2 : ¬ (gr*e2 + (er*p2 - ei*q2) = 0 ∧ gi*e2 + (er*q2 + ei*p2) = 0) := by
      intro ⟨r1, r2⟩
      apply asano_edge_no_zero u v e2 d3 p2 q2 x3 y3 hu huv hv he2 hd3 hp2 h3
      · have : gr*e2 + (er*p2 - ei*q2) = 0 := r1
        simp only [gr, er, ei] at this; lyNorm
      · have : gi*e2 + (er*q2 + ei*p2) = 0 := r2
        simp only [gi, er, ei] at this; lyNorm
    apply gi_mul_ne_zero _ _ _ _ f1 f2
    obtain ⟨k1, k2⟩ := hK
    unfold KRe at k1
    unfold KIm at k2
    constructor
    · lyNorm
    · lyNorm
  exact asano_contraction _ _ _ _ _ _ _ _ hyp x y d hd hz

def cre (a b c d : Int) : Int := a*c - b*d
def cim (a b c d : Int) : Int := a*d + b*c

theorem lee_yang_step1 (Ar Ai Br Bi Cr Ci Dr Di u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di)
    (xj yj dj xk yk dk : Int) (hdj : 0 < dj) (hdk : 0 < dk)
    (hj : xj*xj + yj*yj < dj*dj) (hk : xk*xk + yk*yk < dk*dk)
    (a1r a1i b1r b1i e0r e0i e1r e1i : Int)
    (ha1r : a1r = Ar*dj + (Cr*xj - Ci*yj)) (ha1i : a1i = Ai*dj + (Cr*yj + Ci*xj))
    (hb1r : b1r = Br*dj + (Dr*xj - Di*yj)) (hb1i : b1i = Bi*dj + (Dr*yj + Di*xj))
    (he0r : e0r = v*dk + u*xk) (he0i : e0i = u*yk)
    (he1r : e1r = u*dk + v*xk) (he1i : e1i = v*yk) :
    AsanoHyp (cre a1r a1i e0r e0i) (cim a1r a1i e0r e0i) (cre b1r b1i e0r e0i) (cim b1r b1i e0r e0i)
      (cre a1r a1i e1r e1i) (cim a1r a1i e1r e1i) (cre b1r b1i e1r e1i) (cim b1r b1i e1r e1i) := by
  intro p1 q1 f1 p2 q2 f2 hf1 hf2 hp1 hp2 hK
  have g1 : ¬ (a1r*f1 + (b1r*p1 - b1i*q1) = 0 ∧ a1i*f1 + (b1r*q1 + b1i*p1) = 0) := by
    intro ⟨r1, r2⟩
    apply hyp p1 q1 f1 xj yj dj hf1 hdj hp1 hj
    subst ha1r ha1i hb1r hb1i
    unfold KRe KIm
    constructor
    · lyNorm
    · lyNorm
  have g2 : ¬ (e0r*f2 + (e1r*p2 - e1i*q2) = 0 ∧ e0i*f2 + (e1r*q2 + e1i*p2) = 0) := by
    intro ⟨r1, r2⟩
    apply asano_edge_no_zero u v f2 dk p2 q2 xk yk hu huv hv hf2 hdk hp2 hk
    · subst he0r he1r he1i; lyNorm
    · subst he0i he1r he1i; lyNorm
  apply gi_mul_ne_zero _ _ _ _ g1 g2
  obtain ⟨k1, k2⟩ := hK
  unfold KRe cre cim at k1
  unfold KIm cre cim at k2
  constructor
  · lyNorm
  · lyNorm

theorem lee_yang_edge_step (Ar Ai Br Bi Cr Ci Dr Di u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (hyp : AsanoHyp Ar Ai Br Bi Cr Ci Dr Di) :
    AsanoHyp (v*Ar) (v*Ai) (u*Br) (u*Bi) (u*Cr) (u*Ci) (v*Dr) (v*Di) := by
  intro x y d xw yw e hd he hz hw hK
  have hyp2 : AsanoHyp
      (v*(Ar*d) + u*(Br*x - Bi*y)) (v*(Ai*d) + u*(Br*y + Bi*x))
      (v*(Cr*d) + u*(Dr*x - Di*y)) (v*(Ci*d) + u*(Dr*y + Di*x))
      (u*(Ar*d) + v*(Br*x - Bi*y)) (u*(Ai*d) + v*(Br*y + Bi*x))
      (u*(Cr*d) + v*(Dr*x - Di*y)) (u*(Ci*d) + v*(Dr*y + Di*x)) := by
    intro xj yj dj xk yk dk hdj hdk hj hk hK2
    have h1 := lee_yang_step1 Ar Ai Br Bi Cr Ci Dr Di u v hu huv hv hyp xj yj dj xk yk dk hdj hdk hj hk
      _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    apply asano_contraction _ _ _ _ _ _ _ _ h1 x y d hd hz
    obtain ⟨k1, k2⟩ := hK2
    unfold KRe at k1
    unfold KIm at k2
    unfold cre cim
    constructor
    · lyNorm
    · lyNorm
  apply asano_contraction _ _ _ _ _ _ _ _ hyp2 xw yw e he hw
  obtain ⟨k1, k2⟩ := hK
  unfold KRe at k1
  unfold KIm at k2
  constructor
  · lyNorm
  · lyNorm

structure GI where
  re : Int
  im : Int

theorem GI.ext' {a b : GI} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

def GI.add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def GI.mul (a b : GI) : GI := ⟨a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re⟩
def GI.sc (c : Int) (a : GI) : GI := ⟨c*a.re, c*a.im⟩
def GI.NZ (a : GI) : Prop := ¬ (a.re = 0 ∧ a.im = 0)

structure Pt where
  x : Int
  y : Int
  d : Int

def Pt.z (p : Pt) : GI := ⟨p.x, p.y⟩
def Pt.inDisc (p : Pt) : Prop := 0 < p.d ∧ p.x*p.x + p.y*p.y < p.d*p.d
def e0 : Pt := ⟨0, 0, 1⟩
def e1 : Pt := ⟨1, 0, 0⟩

def upd {n : Nat} (f : Fin n → Pt) (i : Fin n) (p : Pt) : Fin n → Pt :=
  fun k => if k = i then p else f k

theorem upd_same {n : Nat} (f : Fin n → Pt) (i : Fin n) (p : Pt) : upd f i p i = p := by
  simp [upd]

theorem upd_ne {n : Nat} (f : Fin n → Pt) {i k : Fin n} (p : Pt) (h : k ≠ i) : upd f i p k = f k := by
  simp [upd, h]

theorem upd_upd_same {n : Nat} (f : Fin n → Pt) (i : Fin n) (p q : Pt) :
    upd (upd f i p) i q = upd f i q := by
  funext k; unfold upd; by_cases h : k = i <;> simp [h]

theorem upd_comm {n : Nat} (f : Fin n → Pt) {i j : Fin n} (hij : i ≠ j) (p q : Pt) :
    upd (upd f i p) j q = upd (upd f j q) i p := by
  funext k; unfold upd
  by_cases hi : k = i
  · subst hi; simp [hij]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

def LinSlot {n : Nat} (Z : (Fin n → Pt) → GI) (i : Fin n) : Prop :=
  ∀ (pts : Fin n → Pt) (p : Pt),
    Z (upd pts i p) = GI.add (GI.sc p.d (Z (upd pts i e0))) (GI.mul p.z (Z (upd pts i e1)))

def MultiLin {n : Nat} (Z : (Fin n → Pt) → GI) : Prop := ∀ i, LinSlot Z i

def LYProp {n : Nat} (Z : (Fin n → Pt) → GI) : Prop :=
  ∀ pts : Fin n → Pt, (∀ k, (pts k).inDisc) → (Z pts).NZ

def freeSpins : (n : Nat) → (Fin n → Pt) → GI
  | 0, _ => ⟨1, 0⟩
  | n + 1, pts => GI.mul ⟨(pts 0).d + (pts 0).x, (pts 0).y⟩ (freeSpins n (fun k => pts k.succ))

theorem tail_upd_succ {n : Nat} (pts : Fin (n + 1) → Pt) (i : Fin n) (p : Pt) :
    (fun k : Fin n => upd pts i.succ p k.succ) = upd (fun k => pts k.succ) i p := by
  funext k; unfold upd
  by_cases h : k = i
  · subst h; simp
  · have : k.succ ≠ i.succ := fun e => h (Fin.succ_inj.mp e)
    simp [h, this]

theorem tail_upd_zero {n : Nat} (pts : Fin (n + 1) → Pt) (p : Pt) :
    (fun k : Fin n => upd pts 0 p k.succ) = (fun k => pts k.succ) := by
  funext k; unfold upd; simp [Fin.succ_ne_zero]

theorem freeSpins_multiLin : ∀ n : Nat, MultiLin (freeSpins n)
  | 0 => by intro i; exact absurd i.isLt (Nat.not_lt_zero _)
  | n + 1 => by
    intro i
    intro pts p
    cases i using Fin.cases with
    | zero =>
      simp only [freeSpins]
      rw [tail_upd_zero, tail_upd_zero, tail_upd_zero, upd_same, upd_same, upd_same]
      apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z, e0, e1] <;> lyNorm
    | succ i' =>
      simp only [freeSpins]
      rw [tail_upd_succ, tail_upd_succ, tail_upd_succ]
      have h0 : ∀ q : Pt, upd pts i'.succ q 0 = pts 0 := fun q => upd_ne pts q (Fin.succ_ne_zero i').symm
      rw [h0, h0, h0, freeSpins_multiLin n i' (fun k => pts k.succ) p]
      apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z] <;> lyNorm

theorem gi_nz_mul {a b : GI} (ha : a.NZ) (hb : b.NZ) : (GI.mul a b).NZ := by
  unfold GI.NZ GI.mul at *
  exact gi_mul_ne_zero _ _ _ _ ha hb

theorem freeSpins_ly : ∀ n : Nat, LYProp (freeSpins n)
  | 0 => by intro _ _ h; exact absurd h.1 (by simp [freeSpins])
  | n + 1 => by
    intro pts hd
    simp only [freeSpins]
    apply gi_nz_mul
    · obtain ⟨h1, h2⟩ := hd 0
      intro ⟨r, _⟩
      simp only at r
      have hx : -(pts 0).x = (pts 0).d := by omega
      have : (pts 0).x * (pts 0).x = (pts 0).d * (pts 0).d := by
        rw [← hx]; exact (Int.neg_mul_neg _ _).symm
      have := sq_nonneg' (pts 0).y
      omega
    · exact freeSpins_ly n (fun k => pts k.succ) (fun k => hd k.succ)

def addEdge {n : Nat} (Z : (Fin n → Pt) → GI) (i j : Fin n) (u v : Int) : (Fin n → Pt) → GI :=
  fun pts =>
    GI.add
      (GI.add (GI.sc (v * ((pts i).d * (pts j).d)) (Z (upd (upd pts i e0) j e0)))
              (GI.sc (u * (pts j).d) (GI.mul (pts i).z (Z (upd (upd pts i e1) j e0)))))
      (GI.add (GI.sc (u * (pts i).d) (GI.mul (pts j).z (Z (upd (upd pts i e0) j e1))))
              (GI.sc v (GI.mul (GI.mul (pts i).z (pts j).z) (Z (upd (upd pts i e1) j e1)))))

theorem bilin_expand {n : Nat} (Z : (Fin n → Pt) → GI) (hZ : MultiLin Z) {i j : Fin n} (hij : i ≠ j)
    (pts : Fin n → Pt) (p q : Pt) :
    Z (upd (upd pts i p) j q) =
      GI.add
        (GI.add (GI.sc (p.d * q.d) (Z (upd (upd pts i e0) j e0)))
                (GI.sc q.d (GI.mul p.z (Z (upd (upd pts i e1) j e0)))))
        (GI.add (GI.sc p.d (GI.mul q.z (Z (upd (upd pts i e0) j e1))))
                (GI.mul (GI.mul p.z q.z) (Z (upd (upd pts i e1) j e1)))) := by
  rw [hZ j (upd pts i p) q]
  rw [upd_comm pts hij p e0, upd_comm pts hij p e1]
  rw [hZ i (upd pts j e0) p, hZ i (upd pts j e1) p]
  rw [← upd_comm pts hij e0 e0, ← upd_comm pts hij e1 e0, ← upd_comm pts hij e0 e1,
    ← upd_comm pts hij e1 e1]
  apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z] <;> lyNorm

theorem addEdge_ly {n : Nat} (Z : (Fin n → Pt) → GI) (hZ : MultiLin Z) (hly : LYProp Z)
    {i j : Fin n} (hij : i ≠ j) (u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    LYProp (addEdge Z i j u v) := by
  intro pts hd
  have hyp : AsanoHyp (Z (upd (upd pts i e0) j e0)).re (Z (upd (upd pts i e0) j e0)).im
      (Z (upd (upd pts i e1) j e0)).re (Z (upd (upd pts i e1) j e0)).im
      (Z (upd (upd pts i e0) j e1)).re (Z (upd (upd pts i e0) j e1)).im
      (Z (upd (upd pts i e1) j e1)).re (Z (upd (upd pts i e1) j e1)).im := by
    intro x1 y1 d1 x2 y2 d2 hd1 hd2 h1 h2 hK
    have hall : ∀ k, (upd (upd pts i ⟨x1, y1, d1⟩) j ⟨x2, y2, d2⟩ k).inDisc := by
      intro k
      unfold upd
      by_cases hkj : k = j
      · rw [if_pos hkj]; exact ⟨hd2, h2⟩
      · by_cases hki : k = i
        · rw [if_neg hkj, if_pos hki]; exact ⟨hd1, h1⟩
        · rw [if_neg hkj, if_neg hki]; exact hd k
    apply hly _ hall
    rw [bilin_expand Z hZ hij pts]
    obtain ⟨k1, k2⟩ := hK
    unfold KRe at k1
    unfold KIm at k2
    simp only [GI.add, GI.mul, GI.sc, Pt.z]
    constructor
    · lyNorm
    · lyNorm
  have hstep := lee_yang_edge_step _ _ _ _ _ _ _ _ u v hu huv hv hyp
  obtain ⟨hi1, hi2⟩ := hd i
  obtain ⟨hj1, hj2⟩ := hd j
  intro ⟨r1, r2⟩
  apply hstep (pts i).x (pts i).y (pts i).d (pts j).x (pts j).y (pts j).d hi1 hj1 hi2 hj2
  apply And.intro
  · unfold KRe
    simp only [addEdge, GI.add, GI.mul, GI.sc, Pt.z] at r1
    lyNorm
  · unfold KIm
    simp only [addEdge, GI.add, GI.mul, GI.sc, Pt.z] at r2
    lyNorm

theorem upd3_comm {n : Nat} (pts : Fin n → Pt) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (p a b : Pt) :
    upd (upd (upd pts k p) i a) j b = upd (upd (upd pts i a) j b) k p := by
  rw [upd_comm pts hki p a, upd_comm (upd pts i a) hkj p b]

theorem addEdge_multiLin {n : Nat} (Z : (Fin n → Pt) → GI) (hZ : MultiLin Z) {i j : Fin n}
    (hij : i ≠ j) (u v : Int) : MultiLin (addEdge Z i j u v) := by
  intro k pts p
  by_cases hki : k = i
  · subst hki
    have hji : j ≠ k := fun h => hij h.symm
    simp only [addEdge, upd_upd_same, upd_same, upd_ne pts p hji, upd_ne pts e0 hji, upd_ne pts e1 hji]
    apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z, e0, e1] <;> lyNorm
  · by_cases hkj : k = j
    · subst hkj
      simp only [addEdge]
      have hc : ∀ (a b : Pt), upd (upd (upd pts k p) i a) k b = upd (upd pts i a) k b := by
        intro a b
        rw [upd_comm pts hki p a, upd_upd_same]
      have hc0 : ∀ (a b : Pt), upd (upd (upd pts k e0) i a) k b = upd (upd pts i a) k b := by
        intro a b
        rw [upd_comm pts hki e0 a, upd_upd_same]
      have hc1 : ∀ (a b : Pt), upd (upd (upd pts k e1) i a) k b = upd (upd pts i a) k b := by
        intro a b
        rw [upd_comm pts hki e1 a, upd_upd_same]
      have hik : i ≠ k := fun h => hki h.symm
      rw [hc, hc, hc, hc, hc0, hc0, hc0, hc0, hc1, hc1, hc1, hc1]
      rw [upd_same, upd_same, upd_same, upd_ne pts p hik, upd_ne pts e0 hik, upd_ne pts e1 hik]
      apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z, e0, e1] <;> lyNorm
    · simp only [addEdge]
      have hik : i ≠ k := fun h => hki h.symm
      have hjk : j ≠ k := fun h => hkj h.symm
      rw [upd3_comm pts hki hkj p, upd3_comm pts hki hkj p, upd3_comm pts hki hkj p,
        upd3_comm pts hki hkj p, upd3_comm pts hki hkj e0, upd3_comm pts hki hkj e0,
        upd3_comm pts hki hkj e0, upd3_comm pts hki hkj e0, upd3_comm pts hki hkj e1,
        upd3_comm pts hki hkj e1, upd3_comm pts hki hkj e1, upd3_comm pts hki hkj e1]
      rw [hZ k (upd (upd pts i e0) j e0) p, hZ k (upd (upd pts i e1) j e0) p,
        hZ k (upd (upd pts i e0) j e1) p, hZ k (upd (upd pts i e1) j e1) p]
      rw [upd_ne pts p hik, upd_ne pts p hjk, upd_ne pts e0 hik, upd_ne pts e0 hjk,
        upd_ne pts e1 hik, upd_ne pts e1 hjk]
      apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z, e0, e1] <;> lyNorm

structure Edge (n : Nat) where
  i : Fin n
  j : Fin n
  u : Int
  v : Int

def Edge.ferro {n : Nat} (e : Edge n) : Prop := e.i ≠ e.j ∧ 0 ≤ e.u ∧ e.u ≤ e.v ∧ 0 < e.v

def graphZ (n : Nat) : List (Edge n) → (Fin n → Pt) → GI
  | [] => freeSpins n
  | e :: es => addEdge (graphZ n es) e.i e.j e.u e.v

theorem lee_yang_finite_graph (n : Nat) :
    ∀ es : List (Edge n), (∀ e ∈ es, e.ferro) → MultiLin (graphZ n es) ∧ LYProp (graphZ n es)
  | [], _ => ⟨freeSpins_multiLin n, freeSpins_ly n⟩
  | e :: es, h => by
    obtain ⟨hml, hly⟩ := lee_yang_finite_graph n es (fun e' he' => h e' (List.mem_cons_of_mem e he'))
    obtain ⟨hij, hu, huv, hv⟩ := h e List.mem_cons_self
    exact ⟨addEdge_multiLin _ hml hij e.u e.v, addEdge_ly _ hml hly hij e.u e.v hu huv hv⟩

theorem lee_yang_diagonal (n : Nat) (es : List (Edge n)) (h : ∀ e ∈ es, e.ferro)
    (p : Pt) (hp : p.inDisc) : (graphZ n es (fun _ => p)).NZ :=
  (lee_yang_finite_graph n es h).2 _ (fun _ => hp)

def bpt {n : Nat} (σ : Fin n → Bool) : Fin n → Pt := fun k => if σ k then e1 else e0

def Edge.weight {n : Nat} (σ : Fin n → Bool) (e : Edge n) : Int :=
  if σ e.i = σ e.j then e.v else e.u

def weightProd {n : Nat} (σ : Fin n → Bool) : List (Edge n) → Int
  | [] => 1
  | e :: es => e.weight σ * weightProd σ es

theorem upd_self {n : Nat} (f : Fin n → Pt) (i : Fin n) : upd f i (f i) = f := by
  funext k; unfold upd; by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem freeSpins_basis : ∀ (n : Nat) (σ : Fin n → Bool), freeSpins n (bpt σ) = ⟨1, 0⟩
  | 0, _ => rfl
  | n + 1, σ => by
    simp only [freeSpins]
    have ht : (fun k : Fin n => bpt σ k.succ) = bpt (fun k => σ k.succ) := rfl
    rw [ht, freeSpins_basis n (fun k => σ k.succ)]
    unfold bpt
    cases σ 0 <;> simp [GI.mul, e0, e1]

theorem graphZ_basis (n : Nat) (σ : Fin n → Bool) :
    ∀ es : List (Edge n), graphZ n es (bpt σ) = ⟨weightProd σ es, 0⟩
  | [] => by simp only [graphZ, weightProd]; exact freeSpins_basis n σ
  | e :: es => by
    have ih := graphZ_basis n σ es
    have key : upd (upd (bpt σ) e.i (bpt σ e.i)) e.j (bpt σ e.j) = bpt σ := by
      rw [upd_self, upd_self]
    have hi : bpt σ e.i = (if σ e.i then e1 else e0) := rfl
    have hj : bpt σ e.j = (if σ e.j then e1 else e0) := rfl
    simp only [graphZ, addEdge, weightProd, Edge.weight]
    cases hsi : σ e.i <;> cases hsj : σ e.j
    all_goals
      rw [hsi] at hi
      rw [hsj] at hj
      simp only [if_true, if_false, Bool.false_eq_true] at hi hj
      rw [hi, hj] at key
      rw [hi, hj, key, ih]
      apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc, Pt.z, e0, e1, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;> lyNorm

def k3Edges : List (Edge 3) := [⟨0, 1, 1, 2⟩, ⟨1, 2, 1, 2⟩, ⟨0, 2, 1, 2⟩]

theorem k3_graphZ_matches_textbook :
    (graphZ 3 k3Edges (fun _ => ⟨1, 1, 3⟩)).re = 254 ∧ (graphZ 3 k3Edges (fun _ => ⟨1, 1, 3⟩)).im = 106 := by
  decide

theorem k3Edges_ferro : ∀ e ∈ k3Edges, e.ferro := by
  intro e he
  simp only [k3Edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h <;> subst h <;> refine ⟨by decide, by decide, by decide, by decide⟩

def AsanoHypExt (Ar Ai Br Bi Cr Ci Dr Di : Int) : Prop :=
  ∀ x1 y1 d1 x2 y2 d2 : Int, 0 ≤ d1 → 0 ≤ d2 →
    d1*d1 < x1*x1 + y1*y1 → d2*d2 < x2*x2 + y2*y2 →
    ¬ (KRe Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 = 0 ∧
       KIm Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 = 0)

theorem inv_point_exterior (x y d : Int) (hz : x*x + y*y < d*d) (h0 : x*x + y*y ≠ 0) :
    0 ≤ x*x + y*y ∧ (x*x + y*y)*(x*x + y*y) < (d*x)*(d*x) + (-(d*y))*(-(d*y)) := by
  have hn : 0 ≤ x*x + y*y := by have := sq_nonneg' x; have := sq_nonneg' y; omega
  refine ⟨hn, ?_⟩
  have hpos : 0 < x*x + y*y := by omega
  have h := Int.mul_lt_mul_of_pos_right hz hpos
  have e : (d*x)*(d*x) + (-(d*y))*(-(d*y)) = d*d*(x*x + y*y) := by lyNorm
  rw [e]; exact h

theorem inv_point_interior (x y d : Int) (hd : 0 ≤ d) (hz : d*d < x*x + y*y) :
    0 < x*x + y*y ∧ (d*x)*(d*x) + (-(d*y))*(-(d*y)) < (x*x + y*y)*(x*x + y*y) := by
  have hdd : 0 ≤ d*d := sq_nonneg' d
  have hpos : 0 < x*x + y*y := by omega
  refine ⟨hpos, ?_⟩
  have h := Int.mul_lt_mul_of_pos_right hz hpos
  have e : (d*x)*(d*x) + (-(d*y))*(-(d*y)) = d*d*(x*x + y*y) := by lyNorm
  rw [e]; exact h

theorem flip_re_general (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 : Int) :
    KRe Ar Ai Br Bi Cr Ci Dr Di (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2)
      = (x1*x2 - y1*y2) * KRe Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 x2 y2 d2
        + (x1*y2 + y1*x2) * KIm Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 x2 y2 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_im_general (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 x2 y2 d2 : Int) :
    KIm Ar Ai Br Bi Cr Ci Dr Di (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2)
      = (x1*x2 - y1*y2) * KIm Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 x2 y2 d2
        - (x1*y2 + y1*x2) * KRe Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 x2 y2 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_re_left0 (Ar Ai Br Bi Cr Ci Dr Di d1 x2 y2 d2 : Int) :
    KRe Ar Ai Br Bi Cr Ci Dr Di d1 0 0 (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2)
      = x2 * KRe Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 x2 y2 d2
        + y2 * KIm Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 x2 y2 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_im_left0 (Ar Ai Br Bi Cr Ci Dr Di d1 x2 y2 d2 : Int) :
    KIm Ar Ai Br Bi Cr Ci Dr Di d1 0 0 (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2)
      = x2 * KIm Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 x2 y2 d2
        - y2 * KRe Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 x2 y2 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_re_right0 (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 d2 : Int) :
    KRe Ar Ai Br Bi Cr Ci Dr Di (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) d2 0 0
      = x1 * KRe Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 0 0 d2
        + y1 * KIm Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 0 0 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_im_right0 (Ar Ai Br Bi Cr Ci Dr Di x1 y1 d1 d2 : Int) :
    KIm Ar Ai Br Bi Cr Ci Dr Di (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) d2 0 0
      = x1 * KIm Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 0 0 d2
        - y1 * KRe Dr Di Cr Ci Br Bi Ar Ai x1 y1 d1 0 0 d2 := by
  unfold KRe KIm; lyNorm

theorem flip_both0 (Ar Ai Br Bi Cr Ci Dr Di d1 d2 : Int) :
    KRe Ar Ai Br Bi Cr Ci Dr Di d1 0 0 d2 0 0 = KRe Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 0 0 d2 ∧
    KIm Ar Ai Br Bi Cr Ci Dr Di d1 0 0 d2 0 0 = KIm Dr Di Cr Ci Br Bi Ar Ai 0 0 d1 0 0 d2 := by
  unfold KRe KIm; constructor <;> lyNorm

theorem ext_to_int (Ar Ai Br Bi Cr Ci Dr Di : Int) (h : AsanoHypExt Ar Ai Br Bi Cr Ci Dr Di) :
    AsanoHyp Dr Di Cr Ci Br Bi Ar Ai := by
  intro x1 y1 d1 x2 y2 d2 hd1 hd2 h1 h2 hK
  obtain ⟨k1, k2⟩ := hK
  have hd1sq : 0 < d1*d1 := Int.mul_pos hd1 hd1
  have hd2sq : 0 < d2*d2 := Int.mul_pos hd2 hd2
  by_cases z1 : x1*x1 + y1*y1 = 0
  · have ex1 : x1 = 0 := sq_eq_zero' (by have := sq_nonneg' x1; have := sq_nonneg' y1; omega)
    have ey1 : y1 = 0 := sq_eq_zero' (by have := sq_nonneg' x1; have := sq_nonneg' y1; omega)
    subst ex1 ey1
    by_cases z2 : x2*x2 + y2*y2 = 0
    · have ex2 : x2 = 0 := sq_eq_zero' (by have := sq_nonneg' x2; have := sq_nonneg' y2; omega)
      have ey2 : y2 = 0 := sq_eq_zero' (by have := sq_nonneg' x2; have := sq_nonneg' y2; omega)
      subst ex2 ey2
      apply h d1 0 0 d2 0 0 (by decide) (by decide) (by omega) (by omega)
      obtain ⟨f1, f2⟩ := flip_both0 Ar Ai Br Bi Cr Ci Dr Di d1 d2
      exact ⟨f1.trans k1, f2.trans k2⟩
    · obtain ⟨hn2, hx2⟩ := inv_point_exterior x2 y2 d2 h2 z2
      apply h d1 0 0 (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2) (by decide) hn2 (by omega) hx2
      rw [flip_re_left0, flip_im_left0, k1, k2]
      simp
  · obtain ⟨hn1, hx1⟩ := inv_point_exterior x1 y1 d1 h1 z1
    by_cases z2 : x2*x2 + y2*y2 = 0
    · have ex2 : x2 = 0 := sq_eq_zero' (by have := sq_nonneg' x2; have := sq_nonneg' y2; omega)
      have ey2 : y2 = 0 := sq_eq_zero' (by have := sq_nonneg' x2; have := sq_nonneg' y2; omega)
      subst ex2 ey2
      apply h (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) d2 0 0 hn1 (by decide) hx1 (by omega)
      rw [flip_re_right0, flip_im_right0, k1, k2]
      simp
    · obtain ⟨hn2, hx2⟩ := inv_point_exterior x2 y2 d2 h2 z2
      apply h (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2) hn1 hn2 hx1 hx2
      rw [flip_re_general, flip_im_general, k1, k2]
      simp

theorem int_to_ext (Ar Ai Br Bi Cr Ci Dr Di : Int) (h : AsanoHyp Dr Di Cr Ci Br Bi Ar Ai) :
    AsanoHypExt Ar Ai Br Bi Cr Ci Dr Di := by
  intro x1 y1 d1 x2 y2 d2 hd1 hd2 h1 h2 hK
  obtain ⟨k1, k2⟩ := hK
  obtain ⟨hp1, hi1⟩ := inv_point_interior x1 y1 d1 hd1 h1
  obtain ⟨hp2, hi2⟩ := inv_point_interior x2 y2 d2 hd2 h2
  apply h (d1*x1) (-(d1*y1)) (x1*x1 + y1*y1) (d2*x2) (-(d2*y2)) (x2*x2 + y2*y2) hp1 hp2 hi1 hi2
  rw [flip_re_general, flip_im_general, k1, k2]
  simp

theorem lee_yang_edge_step_ext (Ar Ai Br Bi Cr Ci Dr Di u v : Int) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : 0 < v) (hyp : AsanoHypExt Ar Ai Br Bi Cr Ci Dr Di) :
    AsanoHypExt (v*Ar) (v*Ai) (u*Br) (u*Bi) (u*Cr) (u*Ci) (v*Dr) (v*Di) :=
  int_to_ext _ _ _ _ _ _ _ _
    (lee_yang_edge_step Dr Di Cr Ci Br Bi Ar Ai u v hu huv hv (ext_to_int _ _ _ _ _ _ _ _ hyp))

def Pt.outDisc (p : Pt) : Prop := 0 ≤ p.d ∧ p.d*p.d < p.x*p.x + p.y*p.y

def LYExtProp {n : Nat} (Z : (Fin n → Pt) → GI) : Prop :=
  ∀ pts : Fin n → Pt, (∀ k, (pts k).outDisc) → (Z pts).NZ

theorem freeSpins_lyext : ∀ n : Nat, LYExtProp (freeSpins n)
  | 0 => by intro _ _ h; exact absurd h.1 (by simp [freeSpins])
  | n + 1 => by
    intro pts hd
    simp only [freeSpins]
    apply gi_nz_mul
    · obtain ⟨h1, h2⟩ := hd 0
      intro ⟨r, s⟩
      simp only at r s
      have hx : (pts 0).x = -(pts 0).d := by omega
      rw [hx, s] at h2
      have : -(pts 0).d * -(pts 0).d = (pts 0).d * (pts 0).d := Int.neg_mul_neg _ _
      omega
    · exact freeSpins_lyext n (fun k => pts k.succ) (fun k => hd k.succ)

theorem addEdge_lyext {n : Nat} (Z : (Fin n → Pt) → GI) (hZ : MultiLin Z) (hly : LYExtProp Z)
    {i j : Fin n} (hij : i ≠ j) (u v : Int) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    LYExtProp (addEdge Z i j u v) := by
  intro pts hd
  have hyp : AsanoHypExt (Z (upd (upd pts i e0) j e0)).re (Z (upd (upd pts i e0) j e0)).im
      (Z (upd (upd pts i e1) j e0)).re (Z (upd (upd pts i e1) j e0)).im
      (Z (upd (upd pts i e0) j e1)).re (Z (upd (upd pts i e0) j e1)).im
      (Z (upd (upd pts i e1) j e1)).re (Z (upd (upd pts i e1) j e1)).im := by
    intro x1 y1 d1 x2 y2 d2 hd1 hd2 h1 h2 hK
    have hall : ∀ k, (upd (upd pts i ⟨x1, y1, d1⟩) j ⟨x2, y2, d2⟩ k).outDisc := by
      intro k
      unfold upd
      by_cases hkj : k = j
      · rw [if_pos hkj]; exact ⟨hd2, h2⟩
      · by_cases hki : k = i
        · rw [if_neg hkj, if_pos hki]; exact ⟨hd1, h1⟩
        · rw [if_neg hkj, if_neg hki]; exact hd k
    apply hly _ hall
    rw [bilin_expand Z hZ hij pts]
    obtain ⟨k1, k2⟩ := hK
    unfold KRe at k1
    unfold KIm at k2
    simp only [GI.add, GI.mul, GI.sc, Pt.z]
    constructor
    · lyNorm
    · lyNorm
  have hstep := lee_yang_edge_step_ext _ _ _ _ _ _ _ _ u v hu huv hv hyp
  obtain ⟨hi1, hi2⟩ := hd i
  obtain ⟨hj1, hj2⟩ := hd j
  intro ⟨r1, r2⟩
  apply hstep (pts i).x (pts i).y (pts i).d (pts j).x (pts j).y (pts j).d hi1 hj1 hi2 hj2
  apply And.intro
  · unfold KRe
    simp only [addEdge, GI.add, GI.mul, GI.sc, Pt.z] at r1
    lyNorm
  · unfold KIm
    simp only [addEdge, GI.add, GI.mul, GI.sc, Pt.z] at r2
    lyNorm

theorem lee_yang_finite_graph_ext (n : Nat) :
    ∀ es : List (Edge n), (∀ e ∈ es, e.ferro) → LYExtProp (graphZ n es)
  | [], _ => freeSpins_lyext n
  | e :: es, h => by
    have hrest : ∀ e' ∈ es, e'.ferro := fun e' he' => h e' (List.mem_cons_of_mem e he')
    have hml := (lee_yang_finite_graph n es hrest).1
    have hly := lee_yang_finite_graph_ext n es hrest
    obtain ⟨hij, hu, huv, hv⟩ := h e List.mem_cons_self
    exact addEdge_lyext _ hml hly hij e.u e.v hu huv hv

theorem lee_yang_circle_theorem (n : Nat) (es : List (Edge n)) (h : ∀ e ∈ es, e.ferro)
    (p : Pt) (hd : 0 < p.d) (hoff : p.x*p.x + p.y*p.y ≠ p.d*p.d) :
    (graphZ n es (fun _ => p)).NZ := by
  by_cases hin : p.x*p.x + p.y*p.y < p.d*p.d
  · exact (lee_yang_finite_graph n es h).2 _ (fun _ => ⟨hd, hin⟩)
  · exact lee_yang_finite_graph_ext n es h _ (fun _ => ⟨Int.le_of_lt hd, by omega⟩)

def fcons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  fun k => Fin.cases a f k

theorem fcons_zero {α : Type} {n : Nat} (a : α) (f : Fin n → α) : fcons a f 0 = a := by
  simp [fcons]

theorem fcons_succ {α : Type} {n : Nat} (a : α) (f : Fin n → α) (i : Fin n) :
    fcons a f i.succ = f i := by
  simp [fcons]

theorem fcons_tail {α : Type} {n : Nat} (a : α) (f : Fin n → α) :
    (fun k : Fin n => fcons a f k.succ) = f := by
  funext k; exact fcons_succ a f k

theorem fcons_eta {α : Type} {n : Nat} (pts : Fin (n + 1) → α) :
    fcons (pts 0) (fun k => pts k.succ) = pts := by
  funext k
  cases k using Fin.cases with
  | zero => exact fcons_zero _ _
  | succ i => exact fcons_succ _ _ i

theorem upd_fcons_succ {n : Nat} (a : Pt) (f : Fin n → Pt) (i : Fin n) (q : Pt) :
    upd (fcons a f) i.succ q = fcons a (upd f i q) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [upd_ne _ _ (Fin.succ_ne_zero i).symm, fcons_zero, fcons_zero]
  | succ k' =>
    rw [fcons_succ]
    unfold upd
    by_cases h : k' = i
    · subst h; simp
    · have h' : k'.succ ≠ i.succ := fun e => h (Fin.succ_inj.mp e)
      simp [h, h', fcons_succ]

theorem upd_fcons_zero {n : Nat} (a : Pt) (f : Fin n → Pt) (q : Pt) :
    upd (fcons a f) 0 q = fcons q f := by
  funext k
  cases k using Fin.cases with
  | zero => rw [upd_same, fcons_zero]
  | succ k' => rw [upd_ne _ _ (Fin.succ_ne_zero k'), fcons_succ, fcons_succ]

def allSigma : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun k => Fin.elim0 k]
  | n + 1 => (allSigma n).flatMap (fun τ => [fcons false τ, fcons true τ])

def mono : {n : Nat} → (Fin n → Bool) → (Fin n → Pt) → GI
  | 0, _, _ => ⟨1, 0⟩
  | _ + 1, σ, pts => GI.mul (if σ 0 then (pts 0).z else ⟨(pts 0).d, 0⟩)
      (mono (fun k => σ k.succ) (fun k => pts k.succ))

def gsum : List GI → GI
  | [] => ⟨0, 0⟩
  | a :: as => GI.add a (gsum as)

theorem gsum_map_flatMap2 {β γ : Type} (l : List β) (F : γ → GI) (g h : β → γ) :
    gsum ((l.flatMap (fun τ => [g τ, h τ])).map F)
      = GI.add (gsum (l.map (fun τ => F (g τ)))) (gsum (l.map (fun τ => F (h τ)))) := by
  induction l with
  | nil => apply GI.ext' <;> simp [gsum, GI.add]
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
    have hcons : ∀ (x y : GI) (rest : List GI), gsum ([x, y] ++ rest) = GI.add x (GI.add y (gsum rest)) := by
      intro x y rest; rfl
    rw [hcons, ih]
    apply GI.ext' <;> simp only [gsum, GI.add] <;> omega

theorem gsum_map_mul_left {β : Type} (l : List β) (c : GI) (f : β → GI) :
    gsum (l.map (fun τ => GI.mul c (f τ))) = GI.mul c (gsum (l.map f)) := by
  induction l with
  | nil => apply GI.ext' <;> simp [gsum, GI.mul]
  | cons a as ih =>
    simp only [List.map_cons, gsum]
    rw [ih]
    apply GI.ext' <;> simp only [GI.add, GI.mul] <;> lyNorm

theorem bpt_fcons {n : Nat} (b : Bool) (τ : Fin n → Bool) :
    bpt (fcons b τ) = fcons (if b then e1 else e0) (bpt τ) := by
  funext k
  cases k using Fin.cases with
  | zero => simp only [bpt, fcons_zero]
  | succ k' => simp only [bpt, fcons_succ]

theorem mono_fcons {n : Nat} (b : Bool) (τ : Fin n → Bool) (pts : Fin (n + 1) → Pt) :
    mono (fcons b τ) pts
      = GI.mul (if b then (pts 0).z else ⟨(pts 0).d, 0⟩) (mono τ (fun k => pts k.succ)) := by
  simp only [mono]
  rw [fcons_zero, fcons_tail]

theorem multiLin_tail {n : Nat} (Z : (Fin (n + 1) → Pt) → GI) (hZ : MultiLin Z) (a : Pt) :
    MultiLin (fun r : Fin n → Pt => Z (fcons a r)) := by
  intro i r q
  show Z (fcons a (upd r i q)) = GI.add (GI.sc q.d (Z (fcons a (upd r i e0))))
    (GI.mul q.z (Z (fcons a (upd r i e1))))
  rw [← upd_fcons_succ, ← upd_fcons_succ, ← upd_fcons_succ]
  exact hZ i.succ (fcons a r) q

theorem multilinear_expansion : ∀ (n : Nat) (Z : (Fin n → Pt) → GI), MultiLin Z →
    ∀ pts : Fin n → Pt, Z pts = gsum ((allSigma n).map (fun σ => GI.mul (Z (bpt σ)) (mono σ pts)))
  | 0, Z, _, pts => by
    have hp : pts = bpt (fun k => Fin.elim0 k) := funext (fun k => Fin.elim0 k)
    simp only [allSigma, List.map_cons, List.map_nil, gsum, mono]
    rw [← hp]
    apply GI.ext' <;> simp only [GI.add, GI.mul] <;> lyNorm
  | n + 1, Z, hZ, pts => by
    have h0 := multilinear_expansion n (fun r => Z (fcons e0 r)) (multiLin_tail Z hZ e0)
      (fun k => pts k.succ)
    have h1 := multilinear_expansion n (fun r => Z (fcons e1 r)) (multiLin_tail Z hZ e1)
      (fun k => pts k.succ)
    have hsplit : Z pts = GI.add (GI.sc (pts 0).d (Z (fcons e0 (fun k => pts k.succ))))
        (GI.mul (pts 0).z (Z (fcons e1 (fun k => pts k.succ)))) := by
      have := hZ 0 (fcons e0 (fun k => pts k.succ)) (pts 0)
      rw [upd_fcons_zero, upd_fcons_zero, upd_fcons_zero, fcons_eta] at this
      exact this
    rw [hsplit, h0, h1]
    simp only [allSigma]
    rw [gsum_map_flatMap2 (allSigma n) _ (fcons false) (fcons true)]
    simp only [bpt_fcons, mono_fcons, if_true, if_false, Bool.false_eq_true]
    have r0 : ∀ τ : Fin n → Bool,
        GI.mul (Z (fcons e0 (bpt τ))) (GI.mul ⟨(pts 0).d, 0⟩ (mono τ (fun k => pts k.succ)))
          = GI.mul ⟨(pts 0).d, 0⟩ (GI.mul (Z (fcons e0 (bpt τ))) (mono τ (fun k => pts k.succ))) := by
      intro τ; apply GI.ext' <;> simp only [GI.mul] <;> lyNorm
    have r1 : ∀ τ : Fin n → Bool,
        GI.mul (Z (fcons e1 (bpt τ))) (GI.mul (pts 0).z (mono τ (fun k => pts k.succ)))
          = GI.mul (pts 0).z (GI.mul (Z (fcons e1 (bpt τ))) (mono τ (fun k => pts k.succ))) := by
      intro τ; apply GI.ext' <;> simp only [GI.mul] <;> lyNorm
    simp only [r0, r1]
    rw [gsum_map_mul_left, gsum_map_mul_left]
    apply GI.ext' <;> simp only [GI.add, GI.mul, GI.sc] <;> lyNorm

theorem graphZ_is_ising_sum (n : Nat) (es : List (Edge n)) (h : ∀ e ∈ es, e.ferro) (pts : Fin n → Pt) :
    graphZ n es pts
      = gsum ((allSigma n).map (fun σ => GI.mul ⟨weightProd σ es, 0⟩ (mono σ pts))) := by
  rw [multilinear_expansion n (graphZ n es) (lee_yang_finite_graph n es h).1 pts]
  simp only [graphZ_basis]

def treeStep (u v : Int) (r : Int × Int) : Int × Int :=
  ((r.1*v + u*r.2)*(r.1*v + u*r.2), (u*r.1 + v*r.2)*(u*r.1 + v*r.2))

def treeR (u v : Int) : Nat → Int × Int
  | 0 => (v*v, u*u)
  | L + 1 => treeStep u v (treeR u v L)

theorem sq_le_sq_of_le {a b : Int} (h0 : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b :=
  Int.mul_le_mul h h h0 (Int.le_trans h0 h)

theorem treeR_pos (u v : Int) (hu : 0 < u) (hv : 0 < v) : ∀ L, 0 < (treeR u v L).1 ∧ 0 < (treeR u v L).2
  | 0 => ⟨Int.mul_pos hv hv, Int.mul_pos hu hu⟩
  | L + 1 => by
    obtain ⟨hp, hq⟩ := treeR_pos u v hu hv L
    simp only [treeR, treeStep]
    have h1 : 0 < (treeR u v L).1*v + u*(treeR u v L).2 :=
      Int.add_pos (Int.mul_pos hp hv) (Int.mul_pos hu hq)
    have h2 : 0 < u*(treeR u v L).1 + v*(treeR u v L).2 :=
      Int.add_pos (Int.mul_pos hu hp) (Int.mul_pos hv hq)
    exact ⟨Int.mul_pos h1 h1, Int.mul_pos h2 h2⟩

theorem tree_low_temp_step (u v p q : Int) (hu : 0 < u) (huv : 3*u < v) (hp : 0 < p) (hq : 0 < q)
    (hR : (v - u)*(v - u)*q ≤ (2*u)*(2*u)*p) :
    (v - u)*(v - u)*((u*p + v*q)*(u*p + v*q)) ≤ (2*u)*(2*u)*((p*v + u*q)*(p*v + u*q)) := by
  have hsq : 4*u*(v - 2*u) ≤ (v - u)*(v - u) := by
    have : 0 ≤ (v - 3*u)*(v - 3*u) := sq_nonneg' _
    have e : (v - u)*(v - u) - 4*u*(v - 2*u) = (v - 3*u)*(v - 3*u) := by lyNorm
    omega
  have hq0 : 0 ≤ q := Int.le_of_lt hq
  have h1 : 4*u*(v - 2*u)*q ≤ (2*u)*(2*u)*p := by
    have := Int.mul_le_mul_of_nonneg_right hsq hq0
    omega
  have h2 : (v - 2*u)*q ≤ u*p := by
    have e1 : 4*u*(v - 2*u)*q = (4*u)*((v - 2*u)*q) := by lyNorm
    have e2 : (2*u)*(2*u)*p = (4*u)*(u*p) := by lyNorm
    rw [e1, e2] at h1
    exact Int.le_of_mul_le_mul_left h1 (by omega)
  have hX : (v - u)*(u*p + v*q) ≤ (p*v + u*q)*(2*u) := by
    have e : (p*v + u*q)*(2*u) - (v - u)*(u*p + v*q) = (u + v)*(u*p - (v - 2*u)*q) := by lyNorm
    have : 0 ≤ (u + v)*(u*p - (v - 2*u)*q) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hb : 0 ≤ (v - u)*(u*p + v*q) :=
    Int.mul_nonneg (by omega) (Int.le_of_lt (Int.add_pos (Int.mul_pos hu hp) (Int.mul_pos (by omega) hq)))
  have hs := sq_le_sq_of_le hb hX
  have e3 : (v - u)*(u*p + v*q)*((v - u)*(u*p + v*q)) = (v - u)*(v - u)*((u*p + v*q)*(u*p + v*q)) := by
    lyNorm
  have e4 : (p*v + u*q)*(2*u)*((p*v + u*q)*(2*u)) = (2*u)*(2*u)*((p*v + u*q)*(p*v + u*q)) := by
    lyNorm
  omega

theorem tree_spontaneous_magnetization (u v : Int) (hu : 0 < u) (huv : 3*u < v) :
    (2*u)*(2*u) < (v - u)*(v - u) ∧
    ∀ L, (v - u)*(v - u)*(treeR u v L).2 ≤ (2*u)*(2*u)*(treeR u v L).1 := by
  constructor
  · have h : 2*u < v - u := by omega
    exact Int.mul_lt_mul' (Int.le_of_lt h) h (by omega) (by omega)
  · intro L
    induction L with
    | zero =>
      simp only [treeR]
      have h : (v - u)*u ≤ (2*u)*v := by
        have : 0 ≤ (v + u)*u := Int.mul_nonneg (by omega) (by omega)
        have e : (2*u)*v - (v - u)*u = (v + u)*u := by lyNorm
        omega
      have h0 : 0 ≤ (v - u)*u := Int.mul_nonneg (by omega) (by omega)
      have hs := sq_le_sq_of_le h0 h
      have e1 : (v - u)*u*((v - u)*u) = (v - u)*(v - u)*(u*u) := by lyNorm
      have e2 : 2*u*v*(2*u*v) = (2*u)*(2*u)*(v*v) := by lyNorm
      omega
    | succ L ih =>
      obtain ⟨hp, hq⟩ := treeR_pos u v hu (by omega) L
      simp only [treeR, treeStep]
      exact tree_low_temp_step u v _ _ hu huv hp hq ih

theorem tree_high_temp_step (u v p q : Int) (hu : 0 < u) (huv : u ≤ v) (hv3 : v ≤ 3*u)
    (hq : 0 < q) (hpq : q ≤ p) :
    ((p*v + u*q)*(p*v + u*q) - (u*p + v*q)*(u*p + v*q)) * q * (v + u)
      ≤ 2*(v - u)*(p - q)*((u*p + v*q)*(u*p + v*q)) := by
  have e : 2*(v - u)*(p - q)*((u*p + v*q)*(u*p + v*q))
      - ((p*v + u*q)*(p*v + u*q) - (u*p + v*q)*(u*p + v*q)) * q * (v + u)
      = (v - u)*(p - q)*((p - q)*q*(u + v)*(3*u - v) + 2*(u*u)*((p - q)*(p - q))) := by
    lyNorm
  have h1 : 0 ≤ (p - q)*q*(u + v)*(3*u - v) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  have h2 : 0 ≤ 2*(u*u)*((p - q)*(p - q)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (sq_nonneg' u)) (sq_nonneg' _)
  have h3 : 0 ≤ (v - u)*(p - q)*((p - q)*q*(u + v)*(3*u - v) + 2*(u*u)*((p - q)*(p - q))) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  omega

theorem tree_ratio_ge_one (u v : Int) (hu : 0 < u) (huv : u ≤ v) :
    ∀ L, (treeR u v L).2 ≤ (treeR u v L).1
  | 0 => by
    simp only [treeR]
    exact Int.mul_le_mul huv huv (by omega) (by omega)
  | L + 1 => by
    have ih := tree_ratio_ge_one u v hu huv L
    obtain ⟨hp, hq⟩ := treeR_pos u v hu (by omega) L
    simp only [treeR, treeStep]
    have h : u*(treeR u v L).1 + v*(treeR u v L).2 ≤ (treeR u v L).1*v + u*(treeR u v L).2 := by
      have e : (treeR u v L).1*v + u*(treeR u v L).2 - (u*(treeR u v L).1 + v*(treeR u v L).2)
          = (v - u)*((treeR u v L).1 - (treeR u v L).2) := by lyNorm
      have : 0 ≤ (v - u)*((treeR u v L).1 - (treeR u v L).2) := Int.mul_nonneg (by omega) (by omega)
      omega
    exact sq_le_sq_of_le (Int.le_of_lt (Int.add_pos (Int.mul_pos hu hp) (Int.mul_pos (by omega) hq))) h

theorem tree_high_temp_decay (u v : Int) (hu : 0 < u) (huv : u ≤ v) (hv3 : v ≤ 3*u) (L : Nat) :
    ((treeR u v (L + 1)).1 - (treeR u v (L + 1)).2) * (treeR u v L).2 * (v + u)
      ≤ 2*(v - u)*((treeR u v L).1 - (treeR u v L).2) * (treeR u v (L + 1)).2 := by
  obtain ⟨hp, hq⟩ := treeR_pos u v hu (by omega) L
  have hge := tree_ratio_ge_one u v hu huv L
  simp only [treeR, treeStep]
  exact tree_high_temp_step u v _ _ hu huv hv3 hq hge

theorem tree_high_temp_iterated (u v : Int) (hu : 0 < u) (huv : u ≤ v) (hv3 : v ≤ 3*u) :
    ∀ L : Nat, ((treeR u v L).1 - (treeR u v L).2) * (treeR u v 0).2 * (v + u)^L
      ≤ (2*(v - u))^L * ((treeR u v 0).1 - (treeR u v 0).2) * (treeR u v L).2
  | 0 => by simp
  | L + 1 => by
    have ih := tree_high_temp_iterated u v hu huv hv3 L
    have hs := tree_high_temp_decay u v hu huv hv3 L
    obtain ⟨_, hqL⟩ := treeR_pos u v hu (by omega) L
    obtain ⟨_, hq0⟩ := treeR_pos u v hu (by omega) 0
    obtain ⟨_, hq1⟩ := treeR_pos u v hu (by omega) (L + 1)
    have hD := tree_ratio_ge_one u v hu huv (L + 1)
    generalize (treeR u v (L + 1)).1 - (treeR u v (L + 1)).2 = D1 at *
    generalize (treeR u v L).1 - (treeR u v L).2 = DL at *
    generalize (treeR u v 0).1 - (treeR u v 0).2 = D0 at *
    generalize (treeR u v (L + 1)).2 = q1 at *
    generalize (treeR u v L).2 = qL at *
    generalize (treeR u v 0).2 = q0 at *
    have hk : 0 ≤ 2*(v - u) := by omega
    have hvu : 0 ≤ v + u := by omega
    have hpowv : 0 ≤ (v + u)^L := Int.pow_nonneg hvu
    have hm1 : D1 * qL * (v + u) * (q0 * (v + u)^L) ≤ 2*(v - u) * DL * q1 * (q0 * (v + u)^L) :=
      Int.mul_le_mul_of_nonneg_right hs (Int.mul_nonneg (by omega) hpowv)
    have hm2 : 2*(v - u) * q1 * (DL * q0 * (v + u)^L) ≤ 2*(v - u) * q1 * ((2*(v - u))^L * D0 * qL) :=
      Int.mul_le_mul_of_nonneg_left ih (Int.mul_nonneg hk (by omega))
    have hgoal : qL * (D1 * q0 * (v + u)^(L + 1)) ≤ qL * ((2*(v - u))^(L + 1) * D0 * q1) := by
      have e1 : qL * (D1 * q0 * (v + u)^(L + 1)) = D1 * qL * (v + u) * (q0 * (v + u)^L) := by
        rw [Int.pow_succ]; lyNorm
      have e2 : 2*(v - u) * DL * q1 * (q0 * (v + u)^L) = 2*(v - u) * q1 * (DL * q0 * (v + u)^L) := by
        lyNorm
      have e3 : qL * ((2*(v - u))^(L + 1) * D0 * q1) = 2*(v - u) * q1 * ((2*(v - u))^L * D0 * qL) := by
        rw [Int.pow_succ]; lyNorm
      rw [e1, e3]
      rw [e2] at hm1
      exact Int.le_trans hm1 hm2
    exact Int.le_of_mul_le_mul_left hgoal hqL

theorem asano_edge_instance :
    ¬ ∃ x1 y1 x2 y2 : Int, x1*x1 + y1*y1 < 4 ∧ x2*x2 + y2*y2 < 9 ∧
      2*2*3 + 1*x1*3 + 1*2*x2 + 2*(x1*x2 - y1*y2) = 0 ∧
      1*y1*3 + 1*2*y2 + 2*(x1*y2 + y1*x2) = 0 := by
  intro ⟨x1, y1, x2, y2, h1, h2, h3, h4⟩
  exact asano_edge_no_zero 1 2 2 3 x1 y1 x2 y2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega)

end DiscreteMath.Statistical.LeeYangFinite
