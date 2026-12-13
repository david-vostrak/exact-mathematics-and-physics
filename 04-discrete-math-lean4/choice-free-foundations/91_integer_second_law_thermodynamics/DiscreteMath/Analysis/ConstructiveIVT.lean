-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Analysis.ConstructiveIVT

macro "ivtNorm" : tactic => `(tactic| (
  (try simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *);
  (all_goals try simp only [← Int.mul_assoc, Int.reduceMul] at *);
  all_goals omega))

def evalHP : List Int → Int → Int → Int × Int
  | [], _, _ => (0, 1)
  | c :: ps, a, b => (c * (evalHP ps a b).2 + a * (evalHP ps a b).1, b * (evalHP ps a b).2)

def V (P : List Int) (a b : Int) : Int := (evalHP P a b).1

theorem evalHP_hom (t a b : Int) : ∀ P : List Int,
    (evalHP P (t*a) (t*b)).2 = t^P.length * (evalHP P a b).2 ∧
    t * (evalHP P (t*a) (t*b)).1 = t^P.length * (evalHP P a b).1
  | [] => by simp [evalHP]
  | c :: ps => by
    obtain ⟨h2, h1⟩ := evalHP_hom t a b ps
    simp only [evalHP, List.length_cons]
    rw [Int.pow_succ]
    generalize (evalHP ps (t*a) (t*b)).2 = W' at *
    generalize (evalHP ps (t*a) (t*b)).1 = V' at *
    generalize (evalHP ps a b).2 = W at *
    generalize (evalHP ps a b).1 = V0 at *
    generalize t^ps.length = T at *
    constructor
    · rw [h2]; ivtNorm
    · have e : t * (c * W' + t * a * V') = t * c * W' + t * a * (t * V') := by ivtNorm
      rw [e, h1, h2]; ivtNorm

theorem evalHP_emod (p a b : Int) : ∀ P : List Int,
    (evalHP P a b).1 % p = (evalHP P (a % p) (b % p)).1 % p ∧
    (evalHP P a b).2 % p = (evalHP P (a % p) (b % p)).2 % p
  | [] => by simp [evalHP]
  | c :: ps => by
    obtain ⟨h1, h2⟩ := evalHP_emod p a b ps
    simp only [evalHP]
    generalize (evalHP ps a b).1 = V0 at *
    generalize (evalHP ps a b).2 = W at *
    generalize (evalHP ps (a % p) (b % p)).1 = V' at *
    generalize (evalHP ps (a % p) (b % p)).2 = W' at *
    constructor
    · rw [Int.add_emod (c * W), Int.mul_emod c W, Int.mul_emod a V0, h1, h2,
        Int.add_emod (c * W'), Int.mul_emod c W', Int.mul_emod (a % p) V', Int.emod_emod]
    · rw [Int.mul_emod b W, h2, Int.mul_emod (b % p) W', Int.emod_emod]

theorem pow_ne_zero' (t : Int) (ht : t ≠ 0) : ∀ k : Nat, t^k ≠ 0
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_ne_zero (pow_ne_zero' t ht k) ht

theorem no_nonzero_zero (P : List Int) (p : Nat) (hp : 2 ≤ p)
    (hcheck : ∀ r s : Fin p, V P (r.val : Int) (s.val : Int) % (p : Int) = 0 → r.val = 0 ∧ s.val = 0) :
    ∀ n : Nat, ∀ r s : Int, r.natAbs + s.natAbs ≤ n → V P r s = 0 → r = 0 ∧ s = 0
  | 0, r, s, hn, _ => ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
  | n + 1, r, s, hn, h => by
    have hpz : (0 : Int) < (p : Int) := by omega
    have hm := (evalHP_emod (p : Int) r s P).1
    have hr0 : 0 ≤ r % (p : Int) := Int.emod_nonneg r (by omega)
    have hr1 : r % (p : Int) < p := Int.emod_lt_of_pos r hpz
    have hs0 : 0 ≤ s % (p : Int) := Int.emod_nonneg s (by omega)
    have hs1 : s % (p : Int) < p := Int.emod_lt_of_pos s hpz
    have hc := hcheck ⟨(r % (p : Int)).toNat, by omega⟩ ⟨(s % (p : Int)).toNat, by omega⟩ (by
      simp only [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hs0]
      unfold V
      rw [← hm]
      unfold V at h
      rw [h]; simp)
    simp only at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hrm : r % (p : Int) = 0 := by omega
    have hsm : s % (p : Int) = 0 := by omega
    have er : r = (p : Int) * (r / (p : Int)) := by have := Int.mul_ediv_add_emod r (p : Int); omega
    have es : s = (p : Int) * (s / (p : Int)) := by have := Int.mul_ediv_add_emod s (p : Int); omega
    generalize r / (p : Int) = r' at er
    generalize s / (p : Int) = s' at es
    have hh := (evalHP_hom (p : Int) r' s' P).2
    rw [← er, ← es] at hh
    unfold V at h
    rw [h, Int.mul_zero] at hh
    have hv : V P r' s' = 0 := by
      rcases Int.mul_eq_zero.mp hh.symm with h0 | h0
      · exact absurd h0 (pow_ne_zero' _ (by omega) _)
      · exact h0
    by_cases hz : r = 0 ∧ s = 0
    · exact hz
    · have har : r.natAbs = p * r'.natAbs := by rw [er, Int.natAbs_mul]; rfl
      have has : s.natAbs = p * s'.natAbs := by rw [es, Int.natAbs_mul]; rfl
      have h2r : 2 * r'.natAbs ≤ r.natAbs := by rw [har]; exact Nat.mul_le_mul_right _ hp
      have h2s : 2 * s'.natAbs ≤ s.natAbs := by rw [has]; exact Nat.mul_le_mul_right _ hp
      have hpos : 0 < r.natAbs + s.natAbs := by
        apply Nat.pos_of_ne_zero
        intro h0
        apply hz
        exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
      obtain ⟨hr', hs'⟩ := no_nonzero_zero P p hp hcheck n r' s' (by omega) hv
      exact ⟨by rw [er, hr']; simp, by rw [es, hs']; simp⟩

theorem chebyshev_unit_circle (a b y : Int) (hy : y*y = 4*b*b - a*a) :
    a*a + y*y = 4*b*b ∧ (a*a - y*y) - 2*a*a + 4*b*b = 0 ∧ 2*a*y - 2*a*y = 0 := by
  refine ⟨by omega, by ivtNorm, by ivtNorm⟩

theorem sq_nonneg' (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem W_eq (a b : Int) : ∀ P : List Int, (evalHP P a b).2 = b^P.length
  | [] => by simp [evalHP]
  | c :: ps => by
    simp only [evalHP, List.length_cons]
    rw [W_eq a b ps, Int.pow_succ, Int.mul_comm]

theorem V_double (P : List Int) (x e : Int) :
    2 * V P (2*x) (2*e) = 2^P.length * V P x e :=
  (evalHP_hom 2 x e P).2

theorem sign_double (P : List Int) (x y e : Int) :
    (V P (2*x) (2*e) * V P (2*y) (2*e) ≤ 0) ↔ (V P x e * V P y e ≤ 0) := by
  have h1 := V_double P x e
  have h2 := V_double P y e
  generalize V P (2*x) (2*e) = L' at *
  generalize V P (2*y) (2*e) = H' at *
  generalize V P x e = L at *
  generalize V P y e = H at *
  have hp : (0 : Int) < (2:Int)^P.length := Int.pow_pos (by decide)
  generalize (2:Int)^P.length = T at *
  have e1 : (2*L')*(2*H') = (T*L)*(T*H) := by rw [h1, h2]
  have e2 : (2*L')*(2*H') = 4*(L'*H') := by ivtNorm
  have e3 : (T*L)*(T*H) = (T*T)*(L*H) := by ivtNorm
  have hTT : 0 < T*T := Int.mul_pos hp hp
  constructor
  · intro h
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_pos hTT hlt
    omega
  · intro h
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hTT) h
    omega

def lvl (A B : Int) (k : Nat) (j : Int) : Int := A * 2^k + j * (B - A)

def bis (P : List Int) (A B D : Int) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if V P (lvl A B (k+1) (2 * bis P A B D k)) (D * 2^(k+1))
        * V P (lvl A B (k+1) (2 * bis P A B D k + 1)) (D * 2^(k+1)) ≤ 0
    then 2 * bis P A B D k else 2 * bis P A B D k + 1

theorem lvl_two (A B : Int) (k : Nat) (j : Int) : lvl A B (k+1) (2*j) = 2 * lvl A B k j := by
  unfold lvl; rw [Int.pow_succ]; ivtNorm

theorem lvl_two_succ (A B : Int) (k : Nat) (j : Int) :
    lvl A B (k+1) (2*j + 2) = 2 * lvl A B k (j + 1) := by
  unfold lvl; rw [Int.pow_succ]; ivtNorm

theorem lvl_width (A B : Int) (k : Nat) (j : Int) : lvl A B k (j + 1) = lvl A B k j + (B - A) := by
  unfold lvl; ivtNorm

theorem den_two (D : Int) (k : Nat) : D * 2^(k+1) = 2 * (D * 2^k) := by
  rw [Int.pow_succ]; ivtNorm

theorem bis_invariant (P : List Int) (A B D : Int)
    (h0 : V P A D * V P B D ≤ 0) : ∀ k : Nat,
    V P (lvl A B k (bis P A B D k)) (D * 2^k) * V P (lvl A B k (bis P A B D k + 1)) (D * 2^k) ≤ 0 ∧
    0 ≤ bis P A B D k ∧ bis P A B D k + 1 ≤ 2^k
  | 0 => by
    simp only [bis, lvl, Int.pow_zero, Int.mul_one, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul]
    have e : A + (B - A) = B := by omega
    rw [e]; exact ⟨h0, by decide, by decide⟩
  | k + 1 => by
    obtain ⟨hI, hj0, hj1⟩ := bis_invariant P A B D h0 k
    have hp : (2 : Int)^(k+1) = 2 * 2^k := by rw [Int.pow_succ]; ivtNorm
    generalize hj : bis P A B D k = j at *
    have hLH : V P (lvl A B (k+1) (2*j)) (D * 2^(k+1)) * V P (lvl A B (k+1) (2*j+2)) (D * 2^(k+1)) ≤ 0 := by
      rw [lvl_two, lvl_two_succ, den_two]
      exact (sign_double P _ _ _).mpr hI
    simp only [bis, hj]
    by_cases hc : V P (lvl A B (k+1) (2 * j)) (D * 2^(k+1))
        * V P (lvl A B (k+1) (2 * j + 1)) (D * 2^(k+1)) ≤ 0
    · rw [if_pos hc]
      exact ⟨hc, by omega, by omega⟩
    · rw [if_neg hc]
      refine ⟨?_, by omega, by omega⟩
      have e : 2 * j + 1 + 1 = 2 * j + 2 := by omega
      rw [e]
      generalize V P (lvl A B (k+1) (2*j)) (D * 2^(k+1)) = L at *
      generalize V P (lvl A B (k+1) (2*j+1)) (D * 2^(k+1)) = M at *
      generalize V P (lvl A B (k+1) (2*j+2)) (D * 2^(k+1)) = H at *
      have hLM : 0 < L * M := by omega
      apply Int.not_lt.mp
      intro hMH
      have h1 := Int.mul_pos hLM hMH
      have e2 : (L*M)*(M*H) = (M*M)*(L*H) := by ivtNorm
      have h3 := Int.mul_nonpos_of_nonneg_of_nonpos (sq_nonneg' M) hLH
      omega

theorem bis_step (P : List Int) (A B D : Int) (k : Nat) :
    bis P A B D (k+1) = 2 * bis P A B D k ∨ bis P A B D (k+1) = 2 * bis P A B D k + 1 := by
  simp only [bis]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bis_nested_step (P : List Int) (A B D : Int) (hAB : A ≤ B) (k : Nat) :
    2 * lvl A B k (bis P A B D k) ≤ lvl A B (k+1) (bis P A B D (k+1)) ∧
    lvl A B (k+1) (bis P A B D (k+1) + 1) ≤ 2 * lvl A B k (bis P A B D k + 1) := by
  generalize hj : bis P A B D k = j
  rcases bis_step P A B D k with h | h <;> rw [hj] at h <;> rw [h]
  · rw [lvl_two, lvl_width (k := k+1) (j := 2*j), lvl_two, lvl_width]
    constructor <;> omega
  · have e : 2 * j + 1 + 1 = 2 * j + 2 := by omega
    rw [e, lvl_two_succ, lvl_width (k := k+1) (j := 2*j), lvl_two, lvl_width]
    constructor <;> omega

theorem bis_nested (P : List Int) (A B D : Int) (hAB : A ≤ B) (k : Nat) : ∀ t : Nat,
    lvl A B k (bis P A B D k) * 2^t ≤ lvl A B (k+t) (bis P A B D (k+t)) ∧
    lvl A B (k+t) (bis P A B D (k+t) + 1) ≤ lvl A B k (bis P A B D k + 1) * 2^t
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ih1, ih2⟩ := bis_nested P A B D hAB k t
    obtain ⟨s1, s2⟩ := bis_nested_step P A B D hAB (k+t)
    have e : k + (t + 1) = k + t + 1 := by omega
    rw [e, Int.pow_succ]
    constructor
    · have e2 : lvl A B k (bis P A B D k) * (2^t * 2) = 2 * (lvl A B k (bis P A B D k) * 2^t) := by
        rw [Int.mul_comm (2^t) 2, Int.mul_left_comm]
      rw [e2]; omega
    · have e2 : lvl A B k (bis P A B D k + 1) * (2^t * 2) = 2 * (lvl A B k (bis P A B D k + 1) * 2^t) := by
        rw [Int.mul_comm (2^t) 2, Int.mul_left_comm]
      rw [e2]; omega

theorem bis_contained (P : List Int) (A B D : Int) (hAB : A ≤ B) (k : Nat) :
    A * 2^k ≤ lvl A B k (bis P A B D k) ∧
    lvl A B k (bis P A B D k) + (B - A) = lvl A B k (bis P A B D k + 1) ∧
    lvl A B k (bis P A B D k + 1) ≤ B * 2^k := by
  obtain ⟨h1, h2⟩ := bis_nested P A B D hAB 0 k
  simp only [Nat.zero_add, bis, lvl, Int.pow_zero, Int.mul_one, Int.zero_mul, Int.add_zero,
    Int.zero_add, Int.one_mul] at h1 h2
  have e : A + (B - A) = B := by omega
  rw [e] at h2
  exact ⟨h1, (lvl_width A B k _).symm, h2⟩

theorem bis_cauchy (P : List Int) (A B D : Int) (hAB : A ≤ B) (k t : Nat) :
    lvl A B k (bis P A B D k) * 2^t ≤ lvl A B (k+t) (bis P A B D (k+t)) ∧
    lvl A B (k+t) (bis P A B D (k+t)) ≤ lvl A B k (bis P A B D k) * 2^t + (B - A) * 2^t := by
  obtain ⟨h1, h2⟩ := bis_nested P A B D hAB k t
  have w1 := lvl_width A B (k+t) (bis P A B D (k+t))
  have w2 := lvl_width A B k (bis P A B D k)
  rw [w2, Int.add_mul] at h2
  refine ⟨h1, Int.le_trans ?_ h2⟩
  rw [w1]
  exact Int.le_add_of_nonneg_right (Int.sub_nonneg_of_le hAB)

def Bn (R E : Nat) : List Int → Nat
  | [] => 0
  | c :: ps => c.natAbs * E^ps.length + R * Bn R E ps

def Ln (R E : Nat) : List Int → Nat
  | [] => 0
  | _ :: ps => Bn R E ps + R * Ln R E ps

theorem V_bound (X E : Int) (R : Nat) (hX : X.natAbs ≤ R) :
    ∀ P : List Int, (V P X E).natAbs ≤ Bn R E.natAbs P
  | [] => by simp [V, evalHP, Bn]
  | c :: ps => by
    have ih := V_bound X E R hX ps
    unfold V at ih ⊢
    simp only [evalHP, Bn]
    rw [W_eq]
    have t1 := Int.natAbs_add_le (c * E^ps.length) (X * (evalHP ps X E).1)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at t1
    have t2 := Nat.mul_le_mul hX ih
    omega

theorem V_lip (X Y E : Int) (R : Nat) (hX : X.natAbs ≤ R) (hY : Y.natAbs ≤ R) :
    ∀ P : List Int, (V P X E - V P Y E).natAbs ≤ (X - Y).natAbs * Ln R E.natAbs P
  | [] => by simp [V, evalHP, Ln]
  | c :: ps => by
    have ih := V_lip X Y E R hX hY ps
    have hb := V_bound X E R hX ps
    unfold V at ih hb ⊢
    simp only [evalHP, Ln]
    rw [W_eq, W_eq]
    generalize (evalHP ps X E).1 = VX at *
    generalize (evalHP ps Y E).1 = VY at *
    have e : c * E^ps.length + X * VX - (c * E^ps.length + Y * VY) = (X - Y) * VX + Y * (VX - VY) := by
      ivtNorm
    rw [e]
    have t1 := Int.natAbs_add_le ((X - Y) * VX) (Y * (VX - VY))
    rw [Int.natAbs_mul, Int.natAbs_mul] at t1
    have t2 := Nat.mul_le_mul_left (X - Y).natAbs hb
    have t3 := Nat.mul_le_mul hY ih
    have e2 : (X - Y).natAbs * (Bn R E.natAbs ps + R * Ln R E.natAbs ps)
        = (X - Y).natAbs * Bn R E.natAbs ps + R * ((X - Y).natAbs * Ln R E.natAbs ps) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    omega

theorem Bn_hom (R E s : Nat) : ∀ P : List Int, s * Bn (R*s) (E*s) P = s^P.length * Bn R E P
  | [] => by simp [Bn]
  | c :: ps => by
    have ih := Bn_hom R E s ps
    simp only [Bn, List.length_cons]
    rw [Nat.mul_pow, Nat.pow_succ, Nat.mul_add, Nat.mul_add]
    have e : s * (R * s * Bn (R * s) (E * s) ps) = R * s * (s * Bn (R * s) (E * s) ps) := by
      rw [Nat.mul_left_comm]
    rw [e, ih]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem Ln_hom (R E s : Nat) : ∀ P : List Int, s * s * Ln (R*s) (E*s) P = s^P.length * Ln R E P
  | [] => by simp [Ln]
  | c :: ps => by
    have ih := Ln_hom R E s ps
    have hb := Bn_hom R E s ps
    simp only [Ln, List.length_cons]
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add]
    have e1 : s * s * Bn (R * s) (E * s) ps = s * (s * Bn (R * s) (E * s) ps) := Nat.mul_assoc _ _ _
    have e2 : s * s * (R * s * Ln (R * s) (E * s) ps) = R * s * (s * s * Ln (R * s) (E * s) ps) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [e1, hb, e2, ih]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem abs_le_of_sign_change (L H : Int) (h : L * H ≤ 0) : L.natAbs ≤ (L - H).natAbs := by
  by_cases hL : 0 < L
  · have hH : H ≤ 0 := by
      apply Int.not_lt.mp; intro hH; have := Int.mul_pos hL hH; omega
    omega
  · by_cases hL' : L < 0
    · have hH : 0 ≤ H := by
        apply Int.not_lt.mp; intro hH
        have := Int.mul_pos (show 0 < -L by omega) (show 0 < -H by omega)
        have e : -L * -H = L * H := Int.neg_mul_neg L H
        omega
      omega
    · have : L = 0 := by omega
      subst this; simp

theorem bis_value_bound (P : List Int) (A B D : Int) (R0 : Nat) (hAB : A ≤ B)
    (hA : A.natAbs ≤ R0) (hB : B.natAbs ≤ R0) (h0 : V P A D * V P B D ≤ 0) (k : Nat) :
    (V P (lvl A B k (bis P A B D k)) (D * 2^k)).natAbs
      ≤ (B - A).natAbs * Ln (R0 * 2^k) (D * 2^k).natAbs P := by
  obtain ⟨hI, _, _⟩ := bis_invariant P A B D h0 k
  obtain ⟨c1, c2, c3⟩ := bis_contained P A B D hAB k
  have hpk : (0:Int) < 2^k := Int.pow_pos (by decide)
  have hR : ((R0 * 2^k : Nat) : Int) = (R0 : Int) * 2^k := by simp
  have hAk : (A * 2^k).natAbs ≤ R0 * 2^k := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_right _ hA
  have hBk : (B * 2^k).natAbs ≤ R0 * 2^k := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_right _ hB
  have hX : (lvl A B k (bis P A B D k)).natAbs ≤ R0 * 2^k := by omega
  have hY : (lvl A B k (bis P A B D k + 1)).natAbs ≤ R0 * 2^k := by omega
  have hl := V_lip _ _ (D * 2^k) (R0 * 2^k) hX hY P
  have hs := abs_le_of_sign_change _ _ hI
  have hw : (lvl A B k (bis P A B D k) - lvl A B k (bis P A B D k + 1)).natAbs = (B - A).natAbs := by
    omega
  rw [hw] at hl
  exact Nat.le_trans hs hl

theorem bis_lipschitz (P : List Int) (A B D : Int) (R0 : Nat) (hAB : A ≤ B)
    (hA : A.natAbs ≤ R0) (hB : B.natAbs ≤ R0) (h0 : V P A D * V P B D ≤ 0) (k : Nat) :
    2^k * 2^k * (V P (lvl A B k (bis P A B D k)) (D * 2^k)).natAbs
      ≤ (B - A).natAbs * (2^k)^P.length * Ln R0 D.natAbs P := by
  have hb := bis_value_bound P A B D R0 hAB hA hB h0 k
  have hh := Ln_hom R0 D.natAbs (2^k) P
  have hD : (D * 2^k).natAbs = D.natAbs * 2^k := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  rw [hD] at hb
  have := Nat.mul_le_mul_left (2^k * 2^k) hb
  calc 2^k * 2^k * (V P (lvl A B k (bis P A B D k)) (D * 2^k)).natAbs
      ≤ 2^k * 2^k * ((B - A).natAbs * Ln (R0 * 2^k) (D.natAbs * 2^k) P) := this
    _ = (B - A).natAbs * (2^k * 2^k * Ln (R0 * 2^k) (D.natAbs * 2^k) P) := by
        rw [Nat.mul_left_comm]
    _ = (B - A).natAbs * ((2^k)^P.length * Ln R0 D.natAbs P) := by rw [hh]
    _ = (B - A).natAbs * (2^k)^P.length * Ln R0 D.natAbs P := (Nat.mul_assoc _ _ _).symm

theorem roots_apart (P Q : List Int) (A1 B1 A2 B2 D : Int) (h1 : A1 ≤ B1) (h2 : A2 ≤ B2)
    (hsep : B1 < A2) (k l : Nat) :
    lvl A1 B1 k (bis P A1 B1 D k + 1) * 2^l ≤ B1 * 2^k * 2^l ∧
    B1 * 2^k * 2^l < A2 * 2^k * 2^l ∧
    A2 * 2^k * 2^l ≤ lvl A2 B2 l (bis Q A2 B2 D l) * 2^k := by
  obtain ⟨_, _, c1⟩ := bis_contained P A1 B1 D h1 k
  obtain ⟨c2, _, _⟩ := bis_contained Q A2 B2 D h2 l
  have hk : (0:Int) < 2^k := Int.pow_pos (by decide)
  have hl : (0:Int) < 2^l := Int.pow_pos (by decide)
  refine ⟨Int.mul_le_mul_of_nonneg_right c1 (Int.le_of_lt hl), ?_, ?_⟩
  · exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right hsep hk) hl
  · have := Int.mul_le_mul_of_nonneg_right c2 (Int.le_of_lt hk)
    have e : A2 * 2^k * 2^l = A2 * 2^l * 2^k := by ivtNorm
    omega

theorem cubic_irreducible (p0 p1 p2 p3 : Int) (hp3 : p3 ≠ 0)
    (hnr : ∀ r s : Int, V [p0, p1, p2, p3] r s = 0 → r = 0 ∧ s = 0)
    (c q0 q1 r0 r1 r2 : Int) (hc : 0 < c)
    (e3 : c * p3 = q1 * r2) (e2 : c * p2 = q1 * r1 + q0 * r2)
    (e1 : c * p1 = q1 * r0 + q0 * r1) (e0 : c * p0 = q0 * r0) : False := by
  have hv : c * V [p0, p1, p2, p3] (-q0) q1 = 0 := by
    simp only [V, evalHP]
    have : c * (p0 * (q1 * (q1 * (q1 * 1))) + -q0 * (p1 * (q1 * (q1 * 1)) + -q0 * (p2 * (q1 * 1)
        + -q0 * (p3 * 1 + -q0 * 0))))
        = (c * p0) * (q1*q1*q1) - (c * p1) * (q0*q1*q1) + (c * p2) * (q0*q0*q1) - (c * p3) * (q0*q0*q0) := by
      ivtNorm
    rw [this, e0, e1, e2, e3]
    ivtNorm
  have hv0 : V [p0, p1, p2, p3] (-q0) q1 = 0 := by
    rcases Int.mul_eq_zero.mp hv with h | h
    · omega
    · exact h
  obtain ⟨_, hq1⟩ := hnr _ _ hv0
  rw [hq1, Int.zero_mul] at e3
  rcases Int.mul_eq_zero.mp e3 with h | h
  · omega
  · exact hp3 h

theorem K33_cubic_irreducible (c q0 q1 r0 r1 r2 : Int) (hc : 0 < c)
    (e3 : c * 256 = q1 * r2) (e2 : c * 192 = q1 * r1 + q0 * r2)
    (e1 : c * (-600) = q1 * r0 + q0 * r1) (e0 : c * (-239) = q0 * r0) : False :=
  cubic_irreducible (-239) (-600) 192 256 (by decide)
    (fun r s h => no_nonzero_zero [(-239), (-600), 192, 256] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h)
    c q0 q1 r0 r1 r2 hc e3 e2 e1 e0

theorem P6_cubic_irreducible (c q0 q1 r0 r1 r2 : Int) (hc : 0 < c)
    (e3 : c * 16 = q1 * r2) (e2 : c * 32 = q1 * r1 + q0 * r2)
    (e1 : c * (-1) = q1 * r0 + q0 * r1) (e0 : c * (-11) = q0 * r0) : False :=
  cubic_irreducible (-11) (-1) 32 16 (by decide)
    (fun r s h => no_nonzero_zero [(-11), (-1), 32, 16] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h)
    c q0 q1 r0 r1 r2 hc e3 e2 e1 e0

theorem K4_root1_bracket :
    V [(-13), 4, 8] (-1624285) 1048576 * V [(-13), 4, 8] (-1624284) 1048576 ≤ 0 := by decide

theorem K4_root2_bracket :
    V [(-13), 4, 8] 1099996 1048576 * V [(-13), 4, 8] 1099997 1048576 ≤ 0 := by decide

theorem K4_root1_constructive (k : Nat) :
    2^k * 2^k * (V [(-13), 4, 8] (lvl (-1624285) (-1624284) k
        (bis [(-13), 4, 8] (-1624285) (-1624284) 1048576 k)) (1048576 * 2^k)).natAbs
      ≤ 1 * (2^k)^3 * Ln 1624285 1048576 [(-13), 4, 8] :=
  bis_lipschitz [(-13), 4, 8] (-1624285) (-1624284) 1048576 1624285 (by decide) (by decide)
    (by decide) K4_root1_bracket k

theorem K4_roots_apart (k l : Nat) :
    lvl (-1624285) (-1624284) k (bis [(-13), 4, 8] (-1624285) (-1624284) 1048576 k + 1) * 2^l
        < lvl 1099996 1099997 l (bis [(-13), 4, 8] 1099996 1099997 1048576 l) * 2^k := by
  obtain ⟨h1, h2, h3⟩ := roots_apart [(-13), 4, 8] [(-13), 4, 8] (-1624285) (-1624284) 1099996 1099997
    1048576 (by decide) (by decide) (by decide) k l
  omega

end DiscreteMath.Analysis.ConstructiveIVT
