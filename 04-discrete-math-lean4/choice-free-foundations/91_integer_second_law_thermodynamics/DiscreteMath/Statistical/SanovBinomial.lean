-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Statistical.SanovBinomial

def binS (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => f (j + 1) + binS f j

def bin : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, j => binS (bin k) j

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem bin_zero_left (j : Nat) : bin 0 j = 1 := by cases j <;> rfl

theorem bin_zero_right (k : Nat) : bin k 0 = 1 := by cases k <;> rfl

theorem bin_fact : ∀ n k j, k + j = n → bin k j * fact k * fact j = fact (k + j) := by
  intro n
  induction n with
  | zero =>
    intro k j h
    have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk
    subst hj
    decide
  | succ n ih =>
    intro k j h
    cases k with
    | zero =>
      rw [bin_zero_left, Nat.zero_add]
      simp only [fact, Nat.one_mul]
    | succ k =>
      cases j with
      | zero =>
        rw [bin_zero_right, Nat.add_zero]
        simp only [fact, Nat.one_mul, Nat.mul_one]
      | succ j =>
        have h1 := ih k (j + 1) (by omega)
        have h2 := ih (k + 1) j (by omega)
        show (bin k (j + 1) + bin (k + 1) j) * fact (k + 1) * fact (j + 1) = fact (k + 1 + (j + 1))
        have e1 : fact (k + 1) = (k + 1) * fact k := rfl
        have e2 : fact (j + 1) = (j + 1) * fact j := rfl
        have e3 : fact (k + 1 + (j + 1)) = (k + j + 2) * fact (k + (j + 1)) := by
          rw [show k + 1 + (j + 1) = (k + (j + 1)) + 1 by omega]
          rfl
        have e4 : k + 1 + j = k + (j + 1) := by omega
        rw [e4] at h2
        rw [e3, Nat.add_mul, Nat.add_mul]
        have t1 : bin k (j + 1) * fact (k + 1) * fact (j + 1)
            = (k + 1) * (bin k (j + 1) * fact k * fact (j + 1)) := by
          rw [e1]; ac_rfl
        have t2 : bin (k + 1) j * fact (k + 1) * fact (j + 1)
            = (j + 1) * (bin (k + 1) j * fact (k + 1) * fact j) := by
          rw [e2]; ac_rfl
        rw [t1, t2, h1, h2, ← Nat.add_mul]
        congr 1
        omega

theorem bin_ratio (i l : Nat) : bin (i + 1) l * (i + 1) = bin i (l + 1) * (l + 1) := by
  have h1 := bin_fact (i + 1 + l) (i + 1) l rfl
  have h2 := bin_fact (i + (l + 1)) i (l + 1) rfl
  have e : i + 1 + l = i + (l + 1) := by omega
  rw [e] at h1
  have hpos : 0 < fact i * fact l := Nat.mul_pos (fact_pos i) (fact_pos l)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have a1 : bin (i + 1) l * (i + 1) * (fact i * fact l) = bin (i + 1) l * fact (i + 1) * fact l := by
    show _ = bin (i + 1) l * ((i + 1) * fact i) * fact l
    ac_rfl
  have a2 : bin i (l + 1) * (l + 1) * (fact i * fact l) = bin i (l + 1) * fact i * fact (l + 1) := by
    show _ = bin i (l + 1) * fact i * ((l + 1) * fact l)
    ac_rfl
  rw [a1, a2, h1, h2]

def AS (F : Nat → Nat → Nat) : Nat → Nat
  | 0 => F 0 0
  | n + 1 => F 0 (n + 1) + AS (fun k j => F (k + 1) j) n

theorem AS_congr : ∀ (n : Nat) (F G : Nat → Nat → Nat),
    (∀ k j, k + j = n → F k j = G k j) → AS F n = AS G n := by
  intro n
  induction n with
  | zero => intro F G h; exact h 0 0 rfl
  | succ n ih =>
    intro F G h
    simp only [AS]
    rw [h 0 (n + 1) (by omega), ih (fun k j => F (k + 1) j) (fun k j => G (k + 1) j)
      (fun k j hkj => h (k + 1) j (by omega))]

theorem AS_add : ∀ (n : Nat) (F G : Nat → Nat → Nat),
    AS (fun k j => F k j + G k j) n = AS F n + AS G n := by
  intro n
  induction n with
  | zero => intro F G; rfl
  | succ n ih =>
    intro F G
    simp only [AS]
    rw [ih (fun k j => F (k + 1) j) (fun k j => G (k + 1) j)]
    omega

theorem AS_mul : ∀ (n : Nat) (c : Nat) (F : Nat → Nat → Nat),
    AS (fun k j => c * F k j) n = c * AS F n := by
  intro n
  induction n with
  | zero => intro c F; rfl
  | succ n ih =>
    intro c F
    simp only [AS]
    rw [ih c (fun k j => F (k + 1) j), Nat.mul_add]

theorem AS_succ_right : ∀ (n : Nat) (F : Nat → Nat → Nat),
    AS F (n + 1) = AS (fun k j => F k (j + 1)) n + F (n + 1) 0 := by
  intro n
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    show F 0 (n + 2) + AS (fun k j => F (k + 1) j) (n + 1)
      = F 0 (n + 1 + 1) + AS (fun k j => F (k + 1) (j + 1)) n + F (n + 1 + 1) 0
    rw [ih (fun k j => F (k + 1) j), ← Nat.add_assoc]

theorem AS_le : ∀ (n : Nat) (F : Nat → Nat → Nat) (M : Nat),
    (∀ k j, k + j = n → F k j ≤ M) → AS F n ≤ (n + 1) * M := by
  intro n
  induction n with
  | zero => intro F M h; simp only [AS, Nat.zero_add, Nat.one_mul]; exact h 0 0 rfl
  | succ n ih =>
    intro F M h
    simp only [AS]
    have h1 := h 0 (n + 1) (by omega)
    have h2 := ih (fun k j => F (k + 1) j) M (fun k j hkj => h (k + 1) j (by omega))
    rw [Nat.succ_mul]
    omega

theorem le_AS : ∀ (n : Nat) (F : Nat → Nat → Nat) (k j : Nat), k + j = n → F k j ≤ AS F n := by
  intro n
  induction n with
  | zero =>
    intro F k j h
    have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk
    subst hj
    exact Nat.le_refl _
  | succ n ih =>
    intro F k j h
    simp only [AS]
    cases k with
    | zero =>
      rw [show j = n + 1 by omega]
      exact Nat.le_add_right _ _
    | succ k =>
      exact Nat.le_trans (ih (fun k j => F (k + 1) j) k j (by omega)) (Nat.le_add_left _ _)

def T (a b : Nat) (k j : Nat) : Nat := bin k j * a ^ k * b ^ j

def TA (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, j => bin k j * a ^ (k + 1) * b ^ j

def TB (a b : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, j + 1 => bin k j * a ^ k * b ^ (j + 1)

theorem pascal_split (a b k j : Nat) (h : 0 < k + j) : T a b k j = TA a b k j + TB a b k j := by
  cases k with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp only [T, TA, TB, bin_zero_left, Nat.zero_add]
  | succ k =>
    cases j with
    | zero => simp only [T, TA, TB, bin_zero_right, Nat.add_zero]
    | succ j =>
      simp only [T, TA, TB]
      rw [show bin (k + 1) (j + 1) = bin k (j + 1) + bin (k + 1) j from rfl, Nat.add_mul, Nat.add_mul]

theorem binomial : ∀ (a b n : Nat), AS (T a b) n = (a + b) ^ n := by
  intro a b n
  induction n with
  | zero =>
    show bin 0 0 * a ^ 0 * b ^ 0 = (a + b) ^ 0
    simp only [Nat.pow_zero]
    rfl
  | succ n ih =>
    rw [AS_congr (n + 1) (T a b) (fun k j => TA a b k j + TB a b k j)
      (fun k j h => pascal_split a b k j (by omega)), AS_add]
    have hA : AS (TA a b) (n + 1) = a * AS (T a b) n := by
      show TA a b 0 (n + 1) + AS (fun k j => TA a b (k + 1) j) n = _
      rw [← AS_mul]
      simp only [TA, Nat.zero_add]
      apply AS_congr
      intro k j _
      simp only [T, Nat.pow_succ]
      ac_rfl
    have hB : AS (TB a b) (n + 1) = b * AS (T a b) n := by
      rw [AS_succ_right]
      simp only [TB, Nat.add_zero]
      rw [← AS_mul]
      apply AS_congr
      intro k j _
      simp only [T, Nat.pow_succ]
      ac_rfl
    rw [hA, hB, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

theorem sanov_upper_general (a b k j : Nat) : bin k j * a ^ k * b ^ j ≤ (a + b) ^ (k + j) := by
  rw [← binomial]
  exact le_AS (k + j) (T a b) k j rfl

theorem sanov_upper (k j : Nat) : bin k j * k ^ k * j ^ j ≤ (k + j) ^ (k + j) :=
  sanov_upper_general k j k j

theorem term_ratio (a b i l : Nat) :
    T a b (i + 1) l * ((i + 1) * b) = T a b i (l + 1) * ((l + 1) * a) := by
  have r := bin_ratio i l
  simp only [T, Nat.pow_succ]
  calc bin (i + 1) l * (a ^ i * a) * b ^ l * ((i + 1) * b)
      = (bin (i + 1) l * (i + 1)) * (a ^ i * a) * (b ^ l * b) := by ac_rfl
    _ = (bin i (l + 1) * (l + 1)) * (a ^ i * a) * (b ^ l * b) := by rw [r]
    _ = bin i (l + 1) * a ^ i * (b ^ l * b) * ((l + 1) * a) := by ac_rfl

theorem step_up (k j i l : Nat) (h : i + l + 1 = k + j) (hik : i < k) :
    T k j i (l + 1) ≤ T k j (i + 1) l := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [T, Nat.zero_pow (Nat.succ_pos l), Nat.mul_zero]
    exact Nat.zero_le _
  · obtain ⟨r, hr⟩ : ∃ r, k = i + 1 + r := ⟨k - (i + 1), by omega⟩
    have hl : l = r + j := by omega
    have hineq : (i + 1) * j ≤ (l + 1) * k := by
      rw [hl, hr, Nat.mul_comm (i + 1) j]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hp : 0 < (i + 1) * j := Nat.mul_pos (Nat.succ_pos i) hj
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [term_ratio]
    exact Nat.mul_le_mul_left _ hineq

theorem step_down (k j i l : Nat) (h : i + l + 1 = k + j) (hki : k ≤ i) :
    T k j (i + 1) l ≤ T k j i (l + 1) := by
  obtain ⟨r, hr⟩ : ∃ r, i = k + r := ⟨i - k, by omega⟩
  have hj : j = l + 1 + r := by omega
  have hineq : (l + 1) * k ≤ (i + 1) * j := by
    rw [hj, hr, Nat.mul_comm (l + 1) k]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hp : 0 < (i + 1) * j := Nat.mul_pos (Nat.succ_pos i) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [term_ratio]
  exact Nat.mul_le_mul_left _ hineq

theorem max_term_left (k j : Nat) : ∀ d i l, i + d = k → l = j + d → T k j i l ≤ T k j k j := by
  intro d
  induction d with
  | zero =>
    intro i l h1 h2
    rw [show i = k by omega, show l = j by omega]
    exact Nat.le_refl _
  | succ d ih =>
    intro i l h1 h2
    rw [show l = (j + d) + 1 by omega]
    exact Nat.le_trans (step_up k j i (j + d) (by omega) (by omega)) (ih (i + 1) (j + d) (by omega) rfl)

theorem max_term_right (k j : Nat) : ∀ d i l, i = k + d → l + d = j → T k j i l ≤ T k j k j := by
  intro d
  induction d with
  | zero =>
    intro i l h1 h2
    rw [show i = k by omega, show l = j by omega]
    exact Nat.le_refl _
  | succ d ih =>
    intro i l h1 h2
    rw [show i = (k + d) + 1 by omega]
    exact Nat.le_trans (step_down k j (k + d) l (by omega) (by omega)) (ih (k + d) (l + 1) rfl (by omega))

theorem max_term (k j i l : Nat) (h : i + l = k + j) : T k j i l ≤ T k j k j := by
  rcases Nat.le_total i k with hik | hki
  · exact max_term_left k j (k - i) i l (by omega) (by omega)
  · exact max_term_right k j (i - k) i l (by omega) (by omega)

theorem sanov_lower (k j : Nat) :
    (k + j) ^ (k + j) ≤ (k + j + 1) * (bin k j * k ^ k * j ^ j) := by
  rw [← binomial]
  exact AS_le (k + j) (T k j) (T k j k j) (fun i l h => max_term k j i l h)

theorem scale_self_pow (m k : Nat) : (m * k) ^ (m * k) = m ^ (m * k) * (k ^ k) ^ m := by
  rw [Nat.mul_pow]
  congr 1
  rw [Nat.mul_comm m k, Nat.pow_mul]

theorem sanov_scaled (m k j : Nat) :
    bin (m * k) (m * j) * (k ^ k * j ^ j) ^ m ≤ ((k + j) ^ (k + j)) ^ m ∧
    ((k + j) ^ (k + j)) ^ m ≤ (m * (k + j) + 1) * (bin (m * k) (m * j) * (k ^ k * j ^ j) ^ m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.one_mul]
    exact ⟨Nat.le_of_eq (bin_zero_left 0), Nat.le_of_eq (bin_zero_left 0).symm⟩
  · have hu := sanov_upper (m * k) (m * j)
    have hl := sanov_lower (m * k) (m * j)
    have e : m * k + m * j = m * (k + j) := (Nat.mul_add m k j).symm
    rw [e, scale_self_pow, scale_self_pow, scale_self_pow] at hu hl
    have hM : 0 < m ^ (m * k) * m ^ (m * j) := Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hm)
    have ee : m ^ (m * (k + j)) = m ^ (m * k) * m ^ (m * j) := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [ee] at hu hl
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hM
      calc m ^ (m * k) * m ^ (m * j) * (bin (m * k) (m * j) * (k ^ k * j ^ j) ^ m)
          = bin (m * k) (m * j) * (m ^ (m * k) * (k ^ k) ^ m) * (m ^ (m * j) * (j ^ j) ^ m) := by
            rw [Nat.mul_pow]; ac_rfl
        _ ≤ _ := hu
    · apply Nat.le_of_mul_le_mul_left _ hM
      calc m ^ (m * k) * m ^ (m * j) * ((k + j) ^ (k + j)) ^ m ≤ _ := hl
        _ = m ^ (m * k) * m ^ (m * j)
            * ((m * (k + j) + 1) * (bin (m * k) (m * j) * (k ^ k * j ^ j) ^ m)) := by
            rw [Nat.mul_pow]; ac_rfl

theorem bin_pos (k j : Nat) : 0 < bin k j := by
  have h := bin_fact (k + j) k j rfl
  rcases Nat.eq_zero_or_pos (bin k j) with h0 | hp
  · rw [h0, Nat.zero_mul, Nat.zero_mul] at h
    have := fact_pos (k + j)
    omega
  · exact hp

theorem bernoulli_nat (a k : Nat) : a ^ k * (a + k) ≤ (a + 1) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : a * (a + (k + 1)) ≤ (a + k) * (a + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm k a]
      omega
    calc a ^ (k + 1) * (a + (k + 1)) = a ^ k * (a * (a + (k + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a ^ k * ((a + k) * (a + 1)) := Nat.mul_le_mul_left _ step
      _ = (a ^ k * (a + k)) * (a + 1) := by rw [Nat.mul_assoc]
      _ ≤ ((a + 1) ^ k * a) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = (a + 1) ^ (k + 1) * a := by rw [Nat.pow_succ, Nat.mul_right_comm]

theorem two_mul_pow_self (P : Nat) (hP : 0 < P) : 2 * P ^ P ≤ (P + 1) ^ P := by
  have h := bernoulli_nat P P
  apply Nat.le_of_mul_le_mul_right _ hP
  calc 2 * P ^ P * P = P ^ P * (P + P) := by
        rw [show P + P = 2 * P by omega]
        ac_rfl
    _ ≤ (P + 1) ^ P * P := h

theorem exp_growth (P t : Nat) (hP : 0 < P) : 2 ^ t * P ^ (P * t) ≤ (P + 1) ^ (P * t) := by
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (two_mul_pow_self P hP) t

theorem sq_le_two_pow : ∀ d : Nat, (d + 4) * (d + 4) ≤ 2 ^ (d + 4) := by
  intro d
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 4 = (d + 4) + 1 by omega, Nat.pow_succ]
    have h : (d + 4 + 1) * (d + 4 + 1) ≤ (d + 4) * (d + 4) * 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have : 4 * d ≤ d * d + 8 * d := by omega
      omega
    exact Nat.le_trans h (Nat.mul_le_mul_right 2 ih)

theorem poly_lt_two_pow (P n : Nat) : P * (P * n + 4) * n + 1 < 2 ^ (P * n + 4) := by
  have h := sq_le_two_pow (P * n)
  have e : P * (P * n + 4) * n = (P * n) * (P * n + 4) := by ac_rfl
  rw [e]
  have : (P * n) * (P * n + 4) + 1 < (P * n + 4) * (P * n + 4) := by
    rw [Nat.add_mul (P * n) 4 (P * n + 4)]
    omega
  omega

theorem dominance_core (n P P' W W' X : Nat) (hP0 : 0 < P) (hPP : P < P') (hW : 0 < W)
    (hup : W' * P' ^ (P * (P * n + 4)) ≤ X)
    (hlow : X ≤ (P * (P * n + 4) * n + 1) * (W * P ^ (P * (P * n + 4)))) : W' < W := by
  have g1 : 2 ^ (P * n + 4) * P ^ (P * (P * n + 4)) ≤ P' ^ (P * (P * n + 4)) :=
    Nat.le_trans (exp_growth P (P * n + 4) hP0) (Nat.pow_le_pow_left hPP _)
  have g2 := poly_lt_two_pow P n
  have hPm : 0 < P ^ (P * (P * n + 4)) := Nat.pow_pos hP0
  have g3 : (P * (P * n + 4) * n + 1) * (W * P ^ (P * (P * n + 4)))
      < 2 ^ (P * n + 4) * P ^ (P * (P * n + 4)) * W := by
    have := Nat.mul_lt_mul_of_pos_right g2 (Nat.mul_pos hW hPm)
    calc _ < 2 ^ (P * n + 4) * (W * P ^ (P * (P * n + 4))) := this
      _ = _ := by ac_rfl
  have g4 : 2 ^ (P * n + 4) * P ^ (P * (P * n + 4)) * W ≤ P' ^ (P * (P * n + 4)) * W :=
    Nat.mul_le_mul_right W g1
  have g5 : W' * P' ^ (P * (P * n + 4)) < W * P' ^ (P * (P * n + 4)) := by
    rw [Nat.mul_comm W]
    omega
  exact Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt g5 (Nat.mul_le_mul_right _ hle))

theorem type_dominance (k j k' j' : Nat) (hn : k' + j' = k + j)
    (hP : k ^ k * j ^ j < k' ^ k' * j' ^ j') :
    bin ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4) * k')
        ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4) * j')
      < bin ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4) * k)
        ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4) * j) := by
  have hP0 : 0 < k ^ k * j ^ j := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hk; subst hj; decide
      · subst hk; exact Nat.mul_pos (by decide) (Nat.pow_pos hj)
    · rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; exact Nat.mul_pos (Nat.pow_pos hk) (by decide)
      · exact Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hj)
  have up := (sanov_scaled ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4)) k' j').1
  have low := (sanov_scaled ((k ^ k * j ^ j) * ((k ^ k * j ^ j) * (k + j) + 4)) k j).2
  rw [hn] at up
  exact dominance_core (k + j) (k ^ k * j ^ j) (k' ^ k' * j' ^ j') _ _ _ hP0 hP (bin_pos _ _) up low

example : bin 2 3 = 10 := by decide
example : bin (1 * (1 * 2 + 4) * 2) (1 * (1 * 2 + 4) * 0) < bin (1 * (1 * 2 + 4) * 1) (1 * (1 * 2 + 4) * 1) := by decide
example : bin 2 3 * 2 ^ 2 * 3 ^ 3 ≤ 5 ^ 5 ∧ 5 ^ 5 ≤ 6 * (bin 2 3 * 2 ^ 2 * 3 ^ 3) := by decide

end DiscreteMath.Statistical.SanovBinomial
