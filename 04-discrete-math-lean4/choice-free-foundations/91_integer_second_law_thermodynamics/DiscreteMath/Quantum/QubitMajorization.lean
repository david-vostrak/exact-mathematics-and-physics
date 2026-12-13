-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Quantum.QubitMajorization

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem two_by_two_char_product (a d l1 l2 br bi : Int)
    (hs : l1 + l2 = a + d) (hp : l1 * l2 = a * d - (br * br + bi * bi)) :
    (l1 - a) * (l1 - d) = br * br + bi * bi := by
  have e1 : l1 * (a + d) = l1 * (l1 + l2) := by rw [hs]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at e1 hp ⊢
  ac_nf at e1 hp ⊢
  omega

theorem nonneg_of_sum_prod (x y : Int) (hs : 0 ≤ x + y) (hp : 0 ≤ x * y) : 0 ≤ x ∧ 0 ≤ y := by
  refine ⟨?_, ?_⟩
  · refine Int.not_lt.mp (fun hx => ?_)
    have hy : 0 < y := by omega
    have := Int.mul_neg_of_neg_of_pos hx hy
    omega
  · refine Int.not_lt.mp (fun hy => ?_)
    have hx : 0 < x := by omega
    have := Int.mul_neg_of_neg_of_pos hy hx
    rw [Int.mul_comm] at this
    omega

theorem schur_horn_2x2_gauss (a d l1 l2 br bi : Int) (hord : l2 ≤ l1)
    (hs : l1 + l2 = a + d) (hp : l1 * l2 = a * d - (br * br + bi * bi)) :
    a ≤ l1 ∧ d ≤ l1 ∧ l2 ≤ a ∧ l2 ≤ d := by
  have hprod := two_by_two_char_product a d l1 l2 br bi hs hp
  have hn : 0 ≤ br * br + bi * bi := Int.add_nonneg (sq_nonneg' br) (sq_nonneg' bi)
  have h := nonneg_of_sum_prod (l1 - a) (l1 - d) (by omega) (by rw [hprod]; exact hn)
  obtain ⟨hx, hy⟩ := h
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem purity_spectral_eq_entrywise (a d l1 l2 br bi : Int)
    (hs : l1 + l2 = a + d) (hp : l1 * l2 = a * d - (br * br + bi * bi)) :
    l1 * l1 + l2 * l2 = a * a + d * d + (br * br + bi * bi) + (br * br + bi * bi) := by
  have e1 : (l1 + l2) * (l1 + l2) = (a + d) * (a + d) := by rw [hs]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at e1 hp ⊢
  ac_nf at e1 hp ⊢
  omega

theorem dephasing_purity_le (a d br bi : Int) :
    a * a + d * d ≤ a * a + d * d + (br * br + bi * bi) + (br * br + bi * bi) := by
  have hn : 0 ≤ br * br + bi * bi := Int.add_nonneg (sq_nonneg' br) (sq_nonneg' bi)
  omega

theorem t_transform_majorized (x1 x2 p q : Int) (hx : x2 ≤ x1) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    q * x2 ≤ p * x1 + (q - p) * x2 ∧ p * x1 + (q - p) * x2 ≤ q * x1 ∧
    (p * x1 + (q - p) * x2) + ((q - p) * x1 + p * x2) = q * (x1 + x2) := by
  have h1 : 0 ≤ p * (x1 - x2) := Int.mul_nonneg hp0 (by omega)
  have h2 : 0 ≤ (q - p) * (x1 - x2) := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at h1 h2 ⊢
  ac_nf at h1 h2 ⊢
  exact ⟨by omega, by omega, by omega⟩

structure GI where
  re : Int
  im : Int
deriving DecidableEq

def GI.mul (z w : GI) : GI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def GI.add (z w : GI) : GI := ⟨z.re + w.re, z.im + w.im⟩
def GI.smul (k : Int) (z : GI) : GI := ⟨k * z.re, k * z.im⟩

def hermM : Fin 3 → Fin 3 → GI
  | 0, 0 => ⟨2, 0⟩ | 0, 1 => ⟨0, 1⟩ | 0, 2 => ⟨0, 0⟩
  | 1, 0 => ⟨0, -1⟩ | 1, 1 => ⟨2, 0⟩ | 1, 2 => ⟨0, 0⟩
  | 2, 0 => ⟨0, 0⟩ | 2, 1 => ⟨0, 0⟩ | 2, 2 => ⟨1, 0⟩

def mv (m : Fin 3 → Fin 3 → GI) (v : Fin 3 → GI) (i : Fin 3) : GI :=
  GI.add (GI.add (GI.mul (m i 0) (v 0)) (GI.mul (m i 1) (v 1))) (GI.mul (m i 2) (v 2))

def ev1 : Fin 3 → GI | 0 => ⟨1, 0⟩ | 1 => ⟨0, -1⟩ | 2 => ⟨0, 0⟩
def ev2 : Fin 3 → GI | 0 => ⟨1, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨0, 0⟩
def ev3 : Fin 3 → GI | 0 => ⟨0, 0⟩ | 1 => ⟨0, 0⟩ | 2 => ⟨1, 0⟩

def majorizes3 (l1 l2 l3 x1 x2 x3 : Int) : Bool :=
  decide (x1 ≤ l1) && decide (x1 + x2 ≤ l1 + l2) && decide (x1 + x2 + x3 = l1 + l2 + l3)

theorem witness_3x3_gauss_schur_horn :
    (mv hermM ev1 0 = GI.smul 3 (ev1 0) ∧ mv hermM ev1 1 = GI.smul 3 (ev1 1) ∧ mv hermM ev1 2 = GI.smul 3 (ev1 2)) ∧
    (mv hermM ev2 0 = GI.smul 1 (ev2 0) ∧ mv hermM ev2 1 = GI.smul 1 (ev2 1) ∧ mv hermM ev2 2 = GI.smul 1 (ev2 2)) ∧
    (mv hermM ev3 0 = GI.smul 1 (ev3 0) ∧ mv hermM ev3 1 = GI.smul 1 (ev3 1) ∧ mv hermM ev3 2 = GI.smul 1 (ev3 2)) ∧
    majorizes3 3 1 1 2 2 1 = true ∧ majorizes3 2 2 1 3 1 1 = false := by
  decide

theorem gauss_su2_norm_identity (a1 a2 b1 b2 x1 x2 y1 y2 : Int) :
    (a1*x1 - a2*x2 - b1*y1 - b2*y2) * (a1*x1 - a2*x2 - b1*y1 - b2*y2)
    + (a1*x2 + a2*x1 - b1*y2 + b2*y1) * (a1*x2 + a2*x1 - b1*y2 + b2*y1)
    + (b1*x1 - b2*x2 + a1*y1 + a2*y2) * (b1*x1 - b2*x2 + a1*y1 + a2*y2)
    + (b1*x2 + b2*x1 + a1*y2 - a2*y1) * (b1*x2 + b2*x1 + a1*y2 - a2*y1)
    = (a1*a1 + a2*a2 + b1*b1 + b2*b2) * (x1*x1 + x2*x2 + y1*y1 + y2*y2) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg] 
  ac_nf
  omega

theorem gauss_rational_unitary_preserves_norm (a1 a2 b1 b2 q x1 x2 y1 y2 : Int)
    (hu : a1*a1 + a2*a2 + b1*b1 + b2*b2 = q * q) :
    (a1*x1 - a2*x2 - b1*y1 - b2*y2) * (a1*x1 - a2*x2 - b1*y1 - b2*y2)
    + (a1*x2 + a2*x1 - b1*y2 + b2*y1) * (a1*x2 + a2*x1 - b1*y2 + b2*y1)
    + (b1*x1 - b2*x2 + a1*y1 + a2*y2) * (b1*x1 - b2*x2 + a1*y1 + a2*y2)
    + (b1*x2 + b2*x1 + a1*y2 - a2*y1) * (b1*x2 + b2*x1 + a1*y2 - a2*y1)
    = (q * q) * (x1*x1 + x2*x2 + y1*y1 + y2*y2) := by
  rw [gauss_su2_norm_identity, hu]

theorem witness_unitary_3_4i_over_5 : (3:Int)*3 + 0*0 + 0*0 + 4*4 = 5 * 5 := by decide

theorem symplectic_form_scaled_by_det (m11 m12 m21 m22 u1 u2 v1 v2 : Int) :
    (m11*u1 + m12*u2) * (m21*v1 + m22*v2) - (m21*u1 + m22*u2) * (m11*v1 + m12*v2)
    = (m11*m22 - m12*m21) * (u1*v2 - u2*v1) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  ac_nf
  omega

theorem symplectic_preserved_mod_p (p m11 m12 m21 m22 u1 u2 v1 v2 : Int)
    (hdet : (m11*m22 - m12*m21) % p = 1 % p) :
    ((m11*u1 + m12*u2) * (m21*v1 + m22*v2) - (m21*u1 + m22*u2) * (m11*v1 + m12*v2)) % p
    = (u1*v2 - u2*v1) % p := by
  rw [symplectic_form_scaled_by_det, Int.mul_emod, hdet, ← Int.mul_emod, Int.one_mul]

def omegaF3 (u1 u2 v1 v2 : Fin 3) : Fin 3 := u1 * v2 - u2 * v1

def isotropicLineCount : Nat :=
  ((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a, b)).filter
    (fun (a, b) => (a, b) ≠ ((0 : Fin 3), (0 : Fin 3)) && (a = 1 || (a = 0 && b = 1))) |>.length

theorem witness_F3_lagrangian_lines : isotropicLineCount = 4 := by decide

theorem witness_F3_symplectic_alternating :
    ∀ u1 u2 : Fin 3, omegaF3 u1 u2 u1 u2 = 0 := by decide

theorem qubit_majorization_iff_purity (T l1 l2 m1 m2 : Int)
    (hl : l1 + l2 = T) (hm : m1 + m2 = T) (hlo : l2 ≤ l1) (hmo : m2 ≤ m1) :
    m1 ≤ l1 ↔ m1 * m1 + m2 * m2 ≤ l1 * l1 + l2 * l2 := by
  have key : (l1 * l1 + l2 * l2) - (m1 * m1 + m2 * m2) = (l1 - m1) * (l1 - m2) + (l1 - m1) * (l1 - m2) := by
    have e2 : l2 = m1 + m2 - l1 := by omega
    subst e2
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add]
    ac_nf
    omega
  constructor
  · intro h
    have hp : 0 ≤ (l1 - m1) * (l1 - m2) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro h
    refine Int.not_lt.mp (fun hlt => ?_)
    have hneg : (l1 - m1) * (l1 - m2) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    omega

theorem doubly_stochastic_row_bound (q b1 b2 b3 l1 l2 l3 : Int)
    (hrow : b1 + b2 + b3 = q) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) :
    b1 * l1 + b2 * l2 + b3 * l3 ≤ q * l1 := by
  have p2 : 0 ≤ b2 * (l1 - l2) := Int.mul_nonneg h2 (by omega)
  have p3 : 0 ≤ b3 * (l1 - l3) := Int.mul_nonneg h3 (by omega)
  have e : b1 = q - b2 - b3 := by omega
  subst e
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at p2 p3 ⊢
  ac_nf at p2 p3 ⊢
  omega

theorem doubly_stochastic_pair_bound (q r1 r2 r3 s1 s2 s3 t1 t2 l1 l2 l3 : Int)
    (hr : r1 + r2 + r3 = q) (hs : s1 + s2 + s3 = q)
    (hc1 : r1 + s1 + t1 = q) (hc2 : r2 + s2 + t2 = q)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) :
    (r1 * l1 + r2 * l2 + r3 * l3) + (s1 * l1 + s2 * l2 + s3 * l3) ≤ q * l1 + q * l2 := by
  have p1 : 0 ≤ t1 * (l1 - l3) := Int.mul_nonneg ht1 (by omega)
  have p2 : 0 ≤ t2 * (l2 - l3) := Int.mul_nonneg ht2 (by omega)
  have e1 : r1 = q - s1 - t1 := by omega
  have e2 : r2 = q - s2 - t2 := by omega
  have e3 : r3 = q - r1 - r2 := by omega
  have e4 : s3 = q - s1 - s2 := by omega
  rw [e3, e4, e1, e2]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add] at p1 p2 ⊢
  ac_nf at p1 p2 ⊢
  omega

theorem diag_of_unitary_conjugation (u1r u1i u2r u2i u3r u3i l1 l2 l3 : Int) :
    GI.add (GI.add (GI.mul (GI.mul ⟨u1r, u1i⟩ ⟨l1, 0⟩) ⟨u1r, -u1i⟩)
                   (GI.mul (GI.mul ⟨u2r, u2i⟩ ⟨l2, 0⟩) ⟨u2r, -u2i⟩))
           (GI.mul (GI.mul ⟨u3r, u3i⟩ ⟨l3, 0⟩) ⟨u3r, -u3i⟩)
    = ⟨(u1r * u1r + u1i * u1i) * l1 + (u2r * u2r + u2i * u2i) * l2 + (u3r * u3r + u3i * u3i) * l3, 0⟩ := by
  simp only [GI.add, GI.mul, GI.mk.injEq]
  constructor
  · simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero] <;> ac_nf <;> omega
  · simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.mul_neg, Int.neg_mul] <;> ac_nf <;> omega

def tr2 (a d br bi : Int) : Int := a * a + d * d + (br * br + bi * bi) + (br * br + bi * bi)
def det2 (a d br bi : Int) : Int := a * d - (br * br + bi * bi)

theorem witness_qubit_majorization_decided_without_eigenvalues :
    tr2 3 1 1 1 = 14 ∧ tr2 2 2 1 0 = 10 ∧ det2 3 1 1 1 = 1 ∧ det2 2 2 1 0 = 3 := by decide

theorem bern (N k : Nat) (h : 1 ≤ N) : N ^ k * (N - k) ≤ N * (N - 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : N * (N - 1) ^ (k + 1) = (N - 1) * (N * (N - 1) ^ k) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [e1]
    have h2 : (N - 1) * (N ^ k * (N - k)) ≤ (N - 1) * (N * (N - 1) ^ k) := Nat.mul_le_mul_left _ ih
    refine Nat.le_trans ?_ h2
    have h3 : N * (N - (k + 1)) ≤ (N - 1) * (N - k) := by
      rcases Nat.lt_or_ge N (k + 1) with hl | hl
      · have : N - (k + 1) = 0 := by omega
        rw [this, Nat.mul_zero]; exact Nat.zero_le _
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
        have a1 : k + 1 + m - (k + 1) = m := by omega
        have a2 : k + 1 + m - 1 = k + m := by omega
        have a3 : k + 1 + m - k = m + 1 := by omega
        rw [a1, a2, a3]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        ac_nf
        omega
    have h4 : N ^ k * (N * (N - (k + 1))) ≤ N ^ k * ((N - 1) * (N - k)) := Nat.mul_le_mul_left _ h3
    rw [Nat.pow_succ]
    calc N ^ k * N * (N - (k + 1)) = N ^ k * (N * (N - (k + 1))) := by ac_rfl
      _ ≤ N ^ k * ((N - 1) * (N - k)) := h4
      _ = (N - 1) * (N ^ k * (N - k)) := by ac_rfl

theorem polyI (k : Int) : ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) + (k*k*k + (k*k + k*k + k*k) + (k + k + k + k) + 1 + 1 + 1) = (k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul] <;> ac_nf <;> omega

theorem polyN (k : Nat) : ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) ≤ (k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1) := by
  have h := polyI (k : Int)
  have h1 := Int.natCast_nonneg (k*k*k)
  have h2 := Int.natCast_nonneg (k*k)
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1 h2 ⊢
  omega

theorem log_convex_step (k : Nat) : (k + 1) ^ (2 * k + 2) ≤ (k + 1 + 1) ^ (k + 2) * k ^ k := by
  have hN : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.le_add_left 1 k) (Nat.le_add_left 1 k)
  have hb := bern ((k + 1) * (k + 1)) k hN
  have hNm1 : (k + 1) * (k + 1) - 1 = (k + 1 + 1) * k := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hNmk : (k + 1) * (k + 1) - k = k * k + k + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  rw [hNm1, hNmk] at hb
  have lhs : (k + 1) ^ (2 * k + 2) = ((k + 1) * (k + 1)) ^ k * ((k + 1) * (k + 1)) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, Nat.pow_mul, Nat.pow_succ, Nat.pow_two]
  have rhs : (k + 1 + 1) ^ (k + 2) * k ^ k = (k + 1 + 1) * (k + 1 + 1) * ((k + 1 + 1) * k) ^ k := by
    rw [Nat.mul_pow, Nat.pow_add, Nat.pow_two]; ac_rfl
  rw [lhs, rhs]
  have poly := polyN k
  have hpos : 0 < (k + 1) * (k + 1) := hN
  refine Nat.le_of_mul_le_mul_left (c := (k + 1) * (k + 1)) ?_ hpos
  generalize hNg : (k + 1) * (k + 1) = N at hb poly ⊢
  generalize hPg : N ^ k = P at hb ⊢
  generalize hQg : ((k + 1 + 1) * k) ^ k = Q at hb ⊢
  have s2 : P * (N * N) ≤ P * ((k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1)) := Nat.mul_le_mul_left _ poly
  have s3 : (k + 1 + 1) * (k + 1 + 1) * (P * (k * k + k + 1)) ≤ (k + 1 + 1) * (k + 1 + 1) * (N * Q) := Nat.mul_le_mul_left _ hb
  calc N * (P * N) = P * (N * N) := by ac_rfl
    _ ≤ P * ((k + 1 + 1) * (k + 1 + 1) * (k * k + k + 1)) := s2
    _ = (k + 1 + 1) * (k + 1 + 1) * (P * (k * k + k + 1)) := by ac_rfl
    _ ≤ (k + 1 + 1) * (k + 1 + 1) * (N * Q) := s3
    _ = N * ((k + 1 + 1) * (k + 1 + 1) * Q) := by ac_rfl

theorem pow_self_ratio_mono_aux (b : Nat) (hb : 1 ≤ b) (n : Nat) :
    b ^ b * (b + n - 1) ^ (b + n - 1) ≤ (b + n) ^ (b + n) * (b - 1) ^ (b - 1) := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.mul_comm]; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, b + n = k + 1 := ⟨b + n - 1, by omega⟩
    rw [hk] at ih
    rw [show b + (n + 1) = k + 1 + 1 by omega]
    have st := log_convex_step k
    have e1 : (k + 1) ^ (2 * k + 2) = (k + 1) ^ (k + 1) * (k + 1) ^ (k + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have e2 : k + 1 - 1 = k := by omega
    have e3 : k + 1 + 1 - 1 = k + 1 := by omega
    have e4 : k + 2 = k + 1 + 1 := by omega
    rw [e1, e4] at st
    rw [e2] at ih
    rw [e3]
    have hA : 0 < (k + 1) ^ (k + 1) := Nat.pow_pos (by omega)
    refine Nat.le_of_mul_le_mul_left (c := (k + 1) ^ (k + 1)) ?_ hA
    generalize (k + 1) ^ (k + 1) = A at st ih hA ⊢
    generalize b ^ b = B at ih ⊢
    generalize k ^ k = C at st ih
    generalize (b - 1) ^ (b - 1) = D at ih ⊢
    generalize (k + 1 + 1) ^ (k + 1 + 1) = E at st ⊢
    have s1 : B * (A * A) ≤ B * (E * C) := Nat.mul_le_mul_left _ st
    have s2 : E * (B * C) ≤ E * (A * D) := Nat.mul_le_mul_left _ ih
    calc A * (B * A) = B * (A * A) := by ac_rfl
      _ ≤ B * (E * C) := s1
      _ = E * (B * C) := by ac_rfl
      _ ≤ E * (A * D) := s2
      _ = A * (E * D) := by ac_rfl

theorem pow_self_ratio_mono (b : Nat) (hb : 1 ≤ b) (a : Nat) (hab : b ≤ a) :
    b ^ b * (a - 1) ^ (a - 1) ≤ a ^ a * (b - 1) ^ (b - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact pow_self_ratio_mono_aux b hb n

theorem robin_hood_unit_transfer (x y : Nat) (hy : 1 ≤ y) (hxy : y ≤ x + 1) :
    x ^ x * y ^ y ≤ (x + 1) ^ (x + 1) * (y - 1) ^ (y - 1) := by
  have h := pow_self_ratio_mono y hy (x + 1) hxy
  rw [show x + 1 - 1 = x by omega] at h
  rw [Nat.mul_comm]; exact h

theorem qubit_omega_monotone_aux (q x : Nat) (hx : q ≤ x + x) (n : Nat) (hq : x + n ≤ q) :
    x ^ x * (q - x) ^ (q - x) ≤ (x + n) ^ (x + n) * (q - (x + n)) ^ (q - (x + n)) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have ih' := ih (by omega)
    have rh := robin_hood_unit_transfer (x + n) (q - (x + n)) (by omega) (by omega)
    rw [show q - (x + n) - 1 = q - (x + (n + 1)) by omega, show x + n + 1 = x + (n + 1) by omega] at rh
    exact Nat.le_trans ih' rh

theorem qubit_omega_monotone (q x x' : Nat) (hx : q ≤ x + x) (hxx : x ≤ x') (hq : x' ≤ q) :
    x ^ x * (q - x) ^ (q - x) ≤ x' ^ x' * (q - x') ^ (q - x') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hxx
  exact qubit_omega_monotone_aux q x hx n hq

theorem qubit_dephasing_entropy_order (q a d l1 l2 : Nat) (br bi : Int)
    (hq : a + d = q) (hl : l1 + l2 = q) (hord : l2 ≤ l1)
    (hp : (l1 : Int) * (l2 : Int) = (a : Int) * (d : Int) - (br * br + bi * bi)) :
    a ^ a * d ^ d ≤ l1 ^ l1 * l2 ^ l2 := by
  have hsh := schur_horn_2x2_gauss (a : Int) (d : Int) (l1 : Int) (l2 : Int) br bi
    (by omega) (by omega) hp
  obtain ⟨h1, h2, _, _⟩ := hsh
  have ha : a ≤ l1 := by omega
  have hd : d ≤ l1 := by omega
  have el : q - l1 = l2 := by omega
  rcases Nat.le_total d a with hda | had
  · have m := qubit_omega_monotone q a l1 (by omega) ha (by omega)
    rw [show q - a = d by omega, el] at m
    exact m
  · have m := qubit_omega_monotone q d l1 (by omega) hd (by omega)
    rw [show q - d = a by omega, el] at m
    rw [Nat.mul_comm]; exact m

theorem witness_dephasing_raises_entropy_rho_3_i_over_6 :
    (4 : Int) * 2 = 3 * 3 - (0 * 0 + 1 * 1) ∧ 3 ^ 3 * 3 ^ 3 = 729 ∧ 4 ^ 4 * 2 ^ 2 = 1024 ∧
    3 ^ 3 * 3 ^ 3 < 4 ^ 4 * 2 ^ 2 := by decide

end DiscreteMath.Quantum.QubitMajorization
