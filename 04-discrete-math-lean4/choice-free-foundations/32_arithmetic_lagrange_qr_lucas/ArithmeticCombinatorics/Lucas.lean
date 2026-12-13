/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/Lucas.lean
  Pillar 3: Universal Lucas's Binomial Theorem for all primes `p` and all `n, k : Nat`,
  proved via Vandermonde's identity, prime binomial divisibility (Freshman's Dream),
  and base-`p` digit induction — zero Mathlib, zero Classical.choice.
-/
import ArithmeticCombinatorics.Core

namespace ArithmeticCombinatorics

/-! ### Binomial Coefficients and Basic Identities -/

/-- Standard binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (Nat.lt_succ_self m)]

theorem binom_mul_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp [binom, fact]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        rw [binom_self]
        simp [fact]
      · have hle1 : j ≤ m := by omega
        have hle2 : j + 1 ≤ m := by omega
        have ih1 := ih j hle1
        have ih2 := ih (j + 1) hle2
        have hsub : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        have hfact_sub : fact (m - j) = (m - j) * fact (m - (j + 1)) := by
          have : m - j = (m - (j + 1)) + 1 := hsub2
          cases hmj : m - j with
          | zero => omega
          | succ t =>
            have ht : t = m - (j + 1) := by omega
            subst ht
            rfl
        rw [hsub, binom_succ_succ, Nat.add_mul]
        have t1 : binom m j * (fact (j + 1) * fact (m - j)) = (j + 1) * fact m := by
          calc binom m j * (fact (j + 1) * fact (m - j))
              = binom m j * (((j + 1) * fact j) * fact (m - j)) := rfl
            _ = (j + 1) * (binom m j * (fact j * fact (m - j))) := by
                  rw [Nat.mul_assoc (j + 1), Nat.mul_left_comm]
            _ = (j + 1) * fact m := by rw [ih1]
        have t2 : binom m (j + 1) * (fact (j + 1) * fact (m - j)) = (m - j) * fact m := by
          calc binom m (j + 1) * (fact (j + 1) * fact (m - j))
              = binom m (j + 1) * (fact (j + 1) * ((m - j) * fact (m - (j + 1)))) := by
                  rw [hfact_sub]
            _ = (m - j) * (binom m (j + 1) * (fact (j + 1) * fact (m - (j + 1)))) := by
                  rw [Nat.mul_left_comm (fact (j + 1)) (m - j), Nat.mul_left_comm]
            _ = (m - j) * fact m := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (j + 1) + (m - j) = m + 1 := by omega
        rw [hsum]
        rfl

/-- **Freshman's Dream Binomial Divisibility**:
    For every prime `p` and `0 < k < p`, `p ∣ C(p, k)`. -/
theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have hmul := binom_mul_fact p k (Nat.le_of_lt hkp)
  have hpfact : p ∣ fact p := dvd_fact_of_pos_le (prime_pos hp) (Nat.le_refl p)
  rw [← hmul] at hpfact
  cases prime_dvd_mul hp hpfact with
  | inl hd => exact hd
  | inr hd =>
    exfalso
    cases prime_dvd_mul hp hd with
    | inl hdk => exact prime_not_dvd_fact hp hkp hdk
    | inr hdmk => exact prime_not_dvd_fact hp (by omega) hdmk

/-! ### Vandermonde's Convolution Identity -/

/-- **Vandermonde's Identity**: `C(a + b, k) = ∑_{i=0}^k C(a, i) * C(b, k - i)`. -/
theorem vandermonde_binom (a b k : Nat) :
    binom (a + b) k = sumRange (k + 1) (fun i => binom a i * binom b (k - i)) := by
  induction b generalizing k with
  | zero =>
    rw [Nat.add_zero]
    have hsingle := sumRange_single (n := k + 1) (j := k) (Nat.lt_succ_self k)
      (fun i => binom a i * binom 0 (k - i))
      (fun i hi hne => by
        have hlt : 0 < k - i := by omega
        rw [binom_eq_zero_of_lt hlt, Nat.mul_zero])
    rw [hsingle, Nat.sub_self, binom_zero_right, Nat.mul_one]
  | succ m ih =>
    cases k with
    | zero =>
      simp [sumRange, binom_zero_right]
    | succ j =>
      have hab : a + (m + 1) = (a + m) + 1 := by omega
      rw [hab, binom_succ_succ, ih j, ih (j + 1)]
      -- Split off the last term i = j + 1 of the second sum
      have hsplit : sumRange (j + 2) (fun i => binom a i * binom m (j + 1 - i)) =
          sumRange (j + 1) (fun i => binom a i * binom m (j + 1 - i)) +
          binom a (j + 1) * binom m 0 := by
        show sumRange (j + 1) (fun i => binom a i * binom m (j + 1 - i)) +
            binom a (j + 1) * binom m (j + 1 - (j + 1)) = _
        rw [Nat.sub_self]
      rw [hsplit, ← Nat.add_assoc, ← sumRange_add]
      have hcomb : sumRange (j + 1)
            (fun i => binom a i * binom m (j - i) + binom a i * binom m (j + 1 - i)) =
          sumRange (j + 1) (fun i => binom a i * binom (m + 1) (j + 1 - i)) := by
        apply sumRange_congr
        intro i hi
        have hsub : j + 1 - i = (j - i) + 1 := by omega
        rw [hsub, binom_succ_succ, Nat.mul_add]
      rw [hcomb]
      show sumRange (j + 1) (fun i => binom a i * binom (m + 1) (j + 1 - i)) +
          binom a (j + 1) * binom m 0 =
        sumRange (j + 1) (fun i => binom a i * binom (m + 1) (j + 1 - i)) +
          binom a (j + 1) * binom (m + 1) (j + 1 - (j + 1))
      rw [Nat.sub_self, binom_zero_right, binom_zero_right]

/-! ### Two-Term Sum Helper & Base-p Multiple Reduction -/

/-- Sum over `0 .. n-1` where all terms except `j1` and `j2` (`j1 < j2 < n`) are `0 mod p`. -/
theorem sumRange_two_mod {n j1 j2 p : Nat} (h12 : j1 < j2) (h2n : j2 < n) (f : Nat → Nat)
    (hzero : ∀ i, i < n → i ≠ j1 → i ≠ j2 → f i % p = 0) :
    sumRange n f % p = (f j1 + f j2) % p := by
  let g : Nat → Nat := fun i => if i = j1 ∨ i = j2 then f i else 0
  have hmod : sumRange n f % p = sumRange n g % p := by
    apply sumRange_mod
    intro i hi
    dsimp only [g]
    by_cases h1 : i = j1
    · simp [h1]
    · by_cases h2 : i = j2
      · simp [h2]
      · simp [h1, h2, hzero i hi h1 h2]
  rw [hmod]
  -- Evaluate sumRange n g directly by splitting g = g1 + g2
  let g1 : Nat → Nat := fun i => if i = j1 then f i else 0
  let g2 : Nat → Nat := fun i => if i = j2 then f i else 0
  have hgsplit : sumRange n g = sumRange n g1 + sumRange n g2 := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro i _
    dsimp only [g, g1, g2]
    by_cases h1 : i = j1
    · subst h1
      have hne : i ≠ j2 := Nat.ne_of_lt h12
      simp [hne]
    · by_cases h2 : i = j2
      · subst h2
        have hne : i ≠ j1 := Nat.ne_of_gt h12
        simp [hne]
      · simp [h1, h2]
  have hs1 : sumRange n g1 = f j1 := by
    have := sumRange_single (n := n) (j := j1) (by omega) g1 (fun i _ hne => by simp [g1, hne])
    simpa [g1] using this
  have hs2 : sumRange n g2 = f j2 := by
    have := sumRange_single (n := n) (j := j2) h2n g2 (fun i _ hne => by simp [g2, hne])
    simpa [g2] using this
  rw [hgsplit, hs1, hs2]

/-- **Freshman's Dream Multiple-of-`p` Binomial Reduction**:
    For every prime `p` and all `q, k : Nat`,
    `C(q * p, k) ≡ (if p ∣ k then C(q, k / p) else 0) (mod p)`. -/
theorem binom_mul_p_mod (p q k : Nat) (hp : IsPrime p) :
    binom (q * p) k % p = (if k % p = 0 then binom q (k / p) else 0) % p := by
  have hp_pos : 0 < p := prime_pos hp
  induction q generalizing k with
  | zero =>
    rw [Nat.zero_mul]
    cases k with
    | zero =>
      simp [binom]
    | succ j =>
      rw [binom_zero_succ]
      split
      · next hmod =>
        have hdiv_pos : 0 < (j + 1) / p := by
          have hdvd : p ∣ j + 1 := Nat.dvd_of_mod_eq_zero hmod
          rcases hdvd with ⟨m, hm⟩
          have hmpos : 0 < m := by
            by_cases hm0 : m = 0
            · subst hm0; omega
            · omega
          have hdiv : (j + 1) / p = m := by
            rw [hm, Nat.mul_div_cancel_left _ hp_pos]
          omega
        rw [binom_eq_zero_of_lt hdiv_pos]
      · rfl
  | succ m ih =>
    have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hmul, vandermonde_binom (m * p) p k]
    by_cases hkp : k < p
    · -- Only i = k can be nonzero mod p (since k - i < p for all i ≤ k)
      have hsingle_mod : sumRange (k + 1) (fun i => binom (m * p) i * binom p (k - i)) % p =
          (binom (m * p) k * binom p 0) % p := by
        let g : Nat → Nat := fun i => if i = k then binom (m * p) i * binom p (k - i) else 0
        have hm1 : sumRange (k + 1) (fun i => binom (m * p) i * binom p (k - i)) % p =
            sumRange (k + 1) g % p := by
          apply sumRange_mod
          intro i hi
          dsimp only [g]
          by_cases hik : i = k
          · simp [hik]
          · simp only [hik, ↓reduceIte, Nat.zero_mod]
            have hdvd : p ∣ binom p (k - i) := prime_dvd_binom hp (by omega) (by omega)
            have hmul_dvd : p ∣ binom (m * p) i * binom p (k - i) :=
              Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
            exact Nat.mod_eq_zero_of_dvd hmul_dvd
        rw [hm1]
        have hs := sumRange_single (n := k + 1) (j := k) (Nat.lt_succ_self k) g
          (fun i _ hne => by simp [g, hne])
        simpa [g] using congrArg (· % p) hs
      rw [hsingle_mod, binom_zero_right, Nat.mul_one, ih k]
      cases k with
      | zero =>
        simp [binom_zero_right]
      | succ j =>
        have hmod_ne : (j + 1) % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hkp]; omega
        simp [hmod_ne]
    · -- k ≥ p: only i = k - p and i = k survive mod p!
      have hge : p ≤ k := by omega
      have htwo := sumRange_two_mod (n := k + 1) (j1 := k - p) (j2 := k) (p := p)
        (by omega) (Nat.lt_succ_self k)
        (fun i => binom (m * p) i * binom p (k - i))
        (fun i hi hne1 hne2 => by
          by_cases hgt : p < k - i
          · rw [binom_eq_zero_of_lt hgt, Nat.mul_zero, Nat.zero_mod]
          · have hdvd : p ∣ binom p (k - i) := prime_dvd_binom hp (by omega) (by omega)
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)))
      rw [htwo]
      have hsubp : k - (k - p) = p := by omega
      rw [hsubp, binom_self, Nat.sub_self, binom_zero_right, Nat.mul_one, Nat.mul_one]
      rw [Nat.add_mod, ih (k - p), ih k, ← Nat.add_mod]
      by_cases hmod0 : k % p = 0
      · have hmod0' : (k - p) % p = 0 := by
          have hk_eq : k = (k - p) + p := by omega
          have h1 : k % p = ((k - p) + p) % p := congrArg (· % p) hk_eq
          rw [Nat.add_mod_right] at h1
          omega
        simp only [hmod0, hmod0', ↓reduceIte]
        have hdiv_eq : k / p = (k - p) / p + 1 := by
          have hk_eq : k = (k - p) + p := by omega
          calc k / p
              = ((k - p) + p) / p := congrArg (· / p) hk_eq
            _ = (k - p) / p + 1 := Nat.add_div_right (k - p) hp_pos
        rw [hdiv_eq, binom_succ_succ]
      · have hmodne' : (k - p) % p ≠ 0 := by
          have hk_eq : k = (k - p) + p := by omega
          have h1 : k % p = ((k - p) + p) % p := congrArg (· % p) hk_eq
          rw [Nat.add_mod_right] at h1
          omega
        simp [hmod0, hmodne']

/-! ### Pillar 3: Universal Lucas's Binomial Theorem -/

/-- **THEOREM 3A — Universal Lucas's Binomial Theorem (Single-Step Base-`p` Congruence)**:
    For EVERY prime `p` and ALL `n, k : Nat`,
    `C(n, k) ≡ C(n / p, k / p) * C(n % p, k % p) (mod p)`. -/
theorem lucas_theorem_all_p_nk (p n k : Nat) (hp : IsPrime p) :
    binom n k % p = (binom (n / p) (k / p) * binom (n % p) (k % p)) % p := by
  have hp_pos : 0 < p := prime_pos hp
  have hn_split : n = (n / p) * p + (n % p) := by
    have := Nat.div_add_mod n p
    rw [Nat.mul_comm] at this
    exact this.symm
  have h1 : binom n k = sumRange (k + 1) (fun i => binom ((n / p) * p) i * binom (n % p) (k - i)) := by
    rw [← vandermonde_binom (n / p * p) (n % p) k, ← hn_split]
  rw [h1]
  let g : Nat → Nat := fun i =>
    (if i % p = 0 then binom (n / p) (i / p) else 0) * binom (n % p) (k - i)
  have hmod_sum : sumRange (k + 1) (fun i => binom ((n / p) * p) i * binom (n % p) (k - i)) % p =
      sumRange (k + 1) g % p := by
    apply sumRange_mod
    intro i _
    dsimp only [g]
    rw [Nat.mul_mod, binom_mul_p_mod p (n / p) i hp, ← Nat.mul_mod]
  rw [hmod_sum]
  let j := (k / p) * p
  have hj_le : j ≤ k := by
    have := Nat.div_add_mod k p
    rw [Nat.mul_comm] at this
    omega
  have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj_le
  have hsingle : sumRange (k + 1) g = g j := by
    apply sumRange_single hj_lt g
    intro i hi hne
    dsimp only [g]
    by_cases himod : i % p = 0
    · -- i is a multiple of p, i ≤ k, and i ≠ (k/p)*p, so i / p < k / p, hence k - i ≥ p > n % p!
      have hi_eq : i = (i / p) * p := by
        have := Nat.div_add_mod i p
        rw [Nat.mul_comm] at this
        omega
      have hi_div_le : i / p ≤ k / p := Nat.div_le_div_right (Nat.le_of_lt_succ hi)
      have hi_div_ne : i / p ≠ k / p := by
        intro heq
        apply hne
        dsimp only [j]
        rw [hi_eq, heq]
      have hi_div_lt : i / p < k / p := by omega
      have hki_ge_p : p ≤ k - i := by
        have hstep : (i / p + 1) * p ≤ (k / p) * p :=
          Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi_div_lt)
        have hsucc : (i / p + 1) * p = i + p := by
          rw [Nat.add_mul, Nat.one_mul, ← hi_eq]
        omega
      have hnmod_lt : n % p < p := Nat.mod_lt n hp_pos
      rw [binom_eq_zero_of_lt (by omega : n % p < k - i), Nat.mul_zero]
    · simp [himod]
  rw [hsingle]
  dsimp only [g, j]
  have hj_mod : ((k / p) * p) % p = 0 := Nat.mul_mod_left (k / p) p
  have hj_div : ((k / p) * p) / p = k / p := Nat.mul_div_cancel (k / p) hp_pos
  have hk_sub : k - (k / p) * p = k % p := by
    have := Nat.div_add_mod k p
    rw [Nat.mul_comm] at this
    omega
  simp only [hj_mod, ↓reduceIte, hj_div, hk_sub]

/-- Recursive base-`p` digit binomial product `∏_i C(n_i, k_i)`. -/
def lucasDigitProd (p n k : Nat) : Nat :=
  if hp : p < 2 then 0
  else if h0 : n + k = 0 then 1
  else
    have : n / p + k / p < n + k := by
      by_cases hn : n = 0
      · have hkpos : 0 < k := by omega
        have hkd : k / p < k := Nat.div_lt_self hkpos (by omega)
        subst hn; simp; omega
      · have hnd : n / p < n := Nat.div_lt_self (by omega) (by omega)
        have hkd : k / p ≤ k := Nat.div_le_self k p
        omega
    binom (n % p) (k % p) * lucasDigitProd p (n / p) (k / p)
termination_by n + k

/-- **THEOREM 3B — Iterated Base-`p` Lucas Product Theorem**:
    For EVERY prime `p` and ALL `n, k : Nat`,
    `C(n, k) ≡ ∏_i C(n_i, k_i) (mod p)` across all base-`p` digits. -/
theorem lucas_theorem_base_p_digits (p n k : Nat) (hp : IsPrime p) :
    binom n k % p = lucasDigitProd p n k % p := by
  have hp2 : 2 ≤ p := hp.1
  unfold lucasDigitProd
  have hnotlt : ¬ (p < 2) := by omega
  simp only [hnotlt, ↓reduceDIte]
  by_cases h0 : n + k = 0
  · simp only [h0, ↓reduceDIte]
    have hn0 : n = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hn0; subst hk0; rfl
  · simp only [h0, ↓reduceDIte]
    have hlt : n / p + k / p < n + k := by
      by_cases hn : n = 0
      · have hkpos : 0 < k := by omega
        have hkd : k / p < k := Nat.div_lt_self hkpos (by omega)
        subst hn; simp; omega
      · have hnd : n / p < n := Nat.div_lt_self (by omega) (by omega)
        have hkd : k / p ≤ k := Nat.div_le_self k p
        omega
    have ih := lucas_theorem_base_p_digits p (n / p) (k / p) hp
    rw [lucas_theorem_all_p_nk p n k hp]
    rw [Nat.mul_comm (binom (n / p) (k / p))]
    rw [Nat.mul_mod, ih, ← Nat.mul_mod]
termination_by n + k

/-- **Corollary 3C — Digit-Carry Divisibility Criterion**:
    If the least-significant base-`p` digit of `k` exceeds that of `n`, then `p ∣ C(n, k)`. -/
theorem prime_dvd_binom_of_mod_gt {p n k : Nat} (hp : IsPrime p) (hgt : n % p < k % p) :
    p ∣ binom n k := by
  apply Nat.dvd_of_mod_eq_zero
  rw [lucas_theorem_all_p_nk p n k hp, binom_eq_zero_of_lt hgt, Nat.mul_zero, Nat.zero_mod]

end ArithmeticCombinatorics
