/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/Core.lean
  Choice-free, Init-only number theory and finite combinatorics foundations.
  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
-/

namespace ArithmeticCombinatorics

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

theorem prime_ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 :=
  Nat.ne_of_gt (prime_pos hp)

theorem prime_ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have h := hp.1
  omega

theorem prime_odd_of_ne_two {p : Nat} (hp : IsPrime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  have hmod : p % 2 = 0 ∨ p % 2 = 1 := by omega
  cases hmod with
  | inr h1 => exact h1
  | inl h0 =>
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    cases hp.2 2 hdvd with
    | inl h => omega
    | inr h => exact absurd h.symm h2

theorem prime_ge_three_of_odd {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have h := hp.1
  omega

/-- Auxiliary search for the smallest divisor `≥ d` of `n`. -/
def minFacAux (n d : Nat) : Nat :=
  if h : d < n then
    if n % d = 0 then d
    else minFacAux n (d + 1)
  else n
termination_by n - d

/-- Smallest divisor `≥ 2` of `n` (for `n ≥ 2`, the smallest prime factor of `n`). -/
def minFac (n : Nat) : Nat :=
  if n < 2 then n else minFacAux n 2

theorem minFacAux_ge (n d : Nat) (hd : d ≤ n) : d ≤ minFacAux n d := by
  unfold minFacAux
  split
  · next hlt =>
    split
    · exact Nat.le_refl d
    · have hrec := minFacAux_ge n (d + 1) (Nat.succ_le_of_lt hlt)
      exact Nat.le_trans (Nat.le_succ d) hrec
  · exact hd
termination_by n - d

theorem minFacAux_le (n d : Nat) : minFacAux n d ≤ n := by
  unfold minFacAux
  split
  · next hlt =>
    split
    · exact Nat.le_of_lt hlt
    · exact minFacAux_le n (d + 1)
  · exact Nat.le_refl n
termination_by n - d

theorem minFacAux_dvd (n d : Nat) : minFacAux n d ∣ n := by
  unfold minFacAux
  split
  · split
    · next hmod => exact Nat.dvd_of_mod_eq_zero hmod
    · exact minFacAux_dvd n (d + 1)
  · exact Nat.dvd_refl n
termination_by n - d

theorem minFacAux_minimal (n d k : Nat) (hdk : d ≤ k) (hk : k ∣ n) (hkpos : 0 < k) :
    minFacAux n d ≤ k := by
  unfold minFacAux
  split
  · next hlt =>
    split
    · exact hdk
    · next hne =>
      have hk_ne_d : k ≠ d := by
        intro heq
        rw [heq] at hk
        exact hne (Nat.mod_eq_zero_of_dvd hk)
      have hsucc : d + 1 ≤ k := by omega
      exact minFacAux_minimal n (d + 1) k hsucc hk hkpos
  · next hge =>
    by_cases hn0 : n = 0
    · subst hn0; omega
    · have hkn : k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hk
      omega
termination_by n - d

theorem minFac_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ minFac n := by
  unfold minFac
  split
  · omega
  · exact minFacAux_ge n 2 hn

theorem minFac_le {n : Nat} (hn : 2 ≤ n) : minFac n ≤ n := by
  unfold minFac
  split
  · omega
  · exact minFacAux_le n 2

theorem minFac_dvd {n : Nat} (hn : 2 ≤ n) : minFac n ∣ n := by
  unfold minFac
  split
  · omega
  · exact minFacAux_dvd n 2

theorem minFac_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minFac n) := by
  refine ⟨minFac_ge_two hn, ?_⟩
  intro d hd
  have hdn : d ∣ n := Nat.dvd_trans hd (minFac_dvd hn)
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0
      have hm0 : minFac n = 0 := Nat.eq_zero_of_zero_dvd hd
      have h2 := minFac_ge_two hn
      omega
    · exact Nat.pos_of_ne_zero h0
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · have hd2 : 2 ≤ d := by omega
    have hmin : minFac n ≤ d := by
      unfold minFac
      split
      · omega
      · exact minFacAux_minimal n 2 d hd2 hdn hd_pos
    have hdm : d ≤ minFac n := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) (minFac_ge_two hn)) hd
    exact Or.inr (Nat.le_antisymm hdm hmin)

theorem isPrime_iff_minFac (p : Nat) : IsPrime p ↔ 2 ≤ p ∧ minFac p = p := by
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    have hdvd := minFac_dvd hp.1
    have hge := minFac_ge_two hp.1
    cases hp.2 (minFac p) hdvd with
    | inl h1 => omega
    | inr hp' => exact hp'
  · intro ⟨h2, hmf⟩
    rw [← hmf]
    exact minFac_prime h2

instance instDecidableIsPrime (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (2 ≤ p ∧ minFac p = p) (isPrime_iff_minFac p).symm

/-! ### Constructive Extended Euclidean Algorithm and Bézout Identity -/

/-- Constructive extended Euclidean algorithm returning `(x, y, g)` with `a*x + b*y = g = gcd a b`. -/
def extGcd (a b : Nat) : Int × Int × Nat :=
  if hb : b = 0 then
    (1, 0, a)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    let res := extGcd b (a % b)
    (res.2.1, res.1 - ((a / b : Nat) : Int) * res.2.1, res.2.2)
termination_by b

theorem extGcd_spec (a b : Nat) :
    let res := extGcd a b
    (a : Int) * res.1 + (b : Int) * res.2.1 = (res.2.2 : Int) ∧ res.2.2 = Nat.gcd a b := by
  unfold extGcd
  split
  · next hb =>
    subst hb
    constructor
    · simp
    · simp
  · next hb =>
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := extGcd_spec b (a % b)
    dsimp only at ih ⊢
    constructor
    · have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
        omega
      have h1 : (a : Int) * (extGcd b (a % b)).2.1 +
          (b : Int) * ((extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2.1) =
          (b : Int) * (extGcd b (a % b)).1 + ((a % b : Nat) : Int) * (extGcd b (a % b)).2.1 := by
        rw [hdiv]
        -- Pure ring algebra over Int
        rw [Int.add_mul, Int.mul_sub, Int.mul_assoc]
        omega
      rw [h1]
      exact ih.1
    · rw [ih.2]
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
termination_by b

theorem bezout (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  have h := extGcd_spec a b
  exact ⟨(extGcd a b).1, (extGcd a b).2.1, by rw [h.1, h.2]⟩

theorem int_dvd_of_nat_dvd {a b : Nat} (h : a ∣ b) : (a : Int) ∣ (b : Int) := by
  rcases h with ⟨k, rfl⟩
  exact ⟨(k : Int), by omega⟩

theorem nat_dvd_of_int_dvd {a b : Nat} (h : (a : Int) ∣ (b : Int)) : a ∣ b := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have h1 : (b : Int) = (a : Int) * k := hk
  have h2 : ((a * k.natAbs : Nat) : Int) = (a : Int) * (k.natAbs : Int) := by omega
  by_cases ha : a = 0
  · subst ha; simp at hk; omega
  · have hk_nonneg : 0 ≤ k := by
      by_cases hneg : k < 0
      · have : (a : Int) * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) hneg
        omega
      · omega
    have hk_eq : (k.natAbs : Int) = k := Int.natAbs_of_nonneg hk_nonneg
    rw [hk_eq] at h2
    omega

/-- Gauss's coprime divisibility lemma (from Bézout). -/
theorem coprime_dvd_of_dvd_mul_left {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) :
    a ∣ c := by
  rcases bezout a b with ⟨x, y, hxy⟩
  rw [hg] at hxy
  have hdc : (a : Int) ∣ ((b * c : Nat) : Int) := int_dvd_of_nat_dvd hd
  rcases hdc with ⟨k, hk⟩
  have hmul : (c : Int) = (a : Int) * (x * (c : Int) + k * y) := by
    have h1 : ((a : Int) * x + (b : Int) * y) * (c : Int) = (c : Int) := by
      rw [hxy]; omega
    have hbc : (b : Int) * (c : Int) = (a : Int) * k := by
      have : ((b * c : Nat) : Int) = (b : Int) * (c : Int) := by simp
      omega
    calc (c : Int)
        = ((a : Int) * x + (b : Int) * y) * (c : Int) := h1.symm
      _ = (a : Int) * x * (c : Int) + (b : Int) * y * (c : Int) := Int.add_mul _ _ _
      _ = (a : Int) * (x * (c : Int)) + ((b : Int) * (c : Int)) * y := by
          rw [Int.mul_assoc, Int.mul_right_comm (b : Int) y (c : Int)]
      _ = (a : Int) * (x * (c : Int)) + ((a : Int) * k) * y := by rw [hbc]
      _ = (a : Int) * (x * (c : Int)) + (a : Int) * (k * y) := by rw [Int.mul_assoc]
      _ = (a : Int) * (x * (c : Int) + k * y) := (Int.mul_add _ _ _).symm
  exact nat_dvd_of_int_dvd ⟨x * (c : Int) + k * y, hmul⟩

theorem coprime_dvd_of_dvd_mul_right {a b c : Nat} (hg : Nat.gcd a c = 1) (hd : a ∣ b * c) :
    a ∣ b := by
  rw [Nat.mul_comm] at hd
  exact coprime_dvd_of_dvd_mul_left hg hd

theorem coprime_mul_dvd {a b n : Nat} (hg : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hg) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem coprime_mul_left {a b c : Nat} (hac : Nat.gcd a c = 1) (hbc : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  rcases bezout a c with ⟨x1, y1, h1⟩
  rcases bezout b c with ⟨x2, y2, h2⟩
  rw [hac] at h1
  rw [hbc] at h2
  let g := Nat.gcd (a * b) c
  have hgab : g ∣ a * b := Nat.gcd_dvd_left (a * b) c
  have hgc : g ∣ c := Nat.gcd_dvd_right (a * b) c
  have hig1 : (g : Int) ∣ (a : Int) * (b : Int) := by
    have := int_dvd_of_nat_dvd hgab
    simpa using this
  have hig2 : (g : Int) ∣ (c : Int) := int_dvd_of_nat_dvd hgc
  have hcomb : ((a : Int) * x1 + (c : Int) * y1) * ((b : Int) * x2 + (c : Int) * y2) = 1 := by
    rw [h1, h2]; rfl
  rcases hig1 with ⟨k1, hk1⟩
  rcases hig2 with ⟨k2, hk2⟩
  have h1dvd : (g : Int) ∣ (1 : Int) := by
    refine ⟨k1 * (x1 * x2) + k2 * (y1 * ((b : Int) * x2) + ((a : Int) * x1) * y2 + (c : Int) * (y1 * y2)), ?_⟩
    calc (1 : Int)
        = ((a : Int) * x1 + (c : Int) * y1) * ((b : Int) * x2 + (c : Int) * y2) := hcomb.symm
      _ = ((a : Int) * x1) * ((b : Int) * x2) + ((a : Int) * x1) * ((c : Int) * y2) +
          (((c : Int) * y1) * ((b : Int) * x2) + ((c : Int) * y1) * ((c : Int) * y2)) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
      _ = ((a : Int) * (b : Int)) * (x1 * x2) +
          (c : Int) * (y1 * ((b : Int) * x2) + ((a : Int) * x1) * y2 + (c : Int) * (y1 * y2)) := by
            have e1 : ((a : Int) * x1) * ((b : Int) * x2) = ((a : Int) * (b : Int)) * (x1 * x2) := by
              rw [Int.mul_assoc, Int.mul_left_comm x1 (b : Int) x2, ← Int.mul_assoc]
            have e2 : ((a : Int) * x1) * ((c : Int) * y2) = (c : Int) * (((a : Int) * x1) * y2) := by
              rw [Int.mul_left_comm ((a : Int) * x1) (c : Int) y2]
            have e3 : ((c : Int) * y1) * ((b : Int) * x2) = (c : Int) * (y1 * ((b : Int) * x2)) := by
              rw [Int.mul_assoc]
            have e4 : ((c : Int) * y1) * ((c : Int) * y2) = (c : Int) * ((c : Int) * (y1 * y2)) := by
              rw [Int.mul_assoc, Int.mul_left_comm y1 (c : Int) y2]
            rw [e1, e2, e3, e4]
            rw [Int.mul_add, Int.mul_add]
            omega
      _ = ((g : Int) * k1) * (x1 * x2) +
          ((g : Int) * k2) * (y1 * ((b : Int) * x2) + ((a : Int) * x1) * y2 + (c : Int) * (y1 * y2)) := by
            rw [hk1]
            exact congrArg (fun z => ((g : Int) * k1) * (x1 * x2) +
              z * (y1 * ((b : Int) * x2) + ((a : Int) * x1) * y2 + (c : Int) * (y1 * y2))) hk2
      _ = (g : Int) * (k1 * (x1 * x2) +
          k2 * (y1 * ((b : Int) * x2) + ((a : Int) * x1) * y2 + (c : Int) * (y1 * y2))) := by
            rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
  have hgnat : g ∣ 1 := nat_dvd_of_int_dvd h1dvd
  exact Nat.eq_one_of_dvd_one hgnat

/-- Euclid's Lemma: if a prime divides a product, it divides one of the factors. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a = 1 ∨ Nat.gcd p a = p := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  cases hg with
  | inr hgp =>
    left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a
  | inl hg1 =>
    right
    exact coprime_dvd_of_dvd_mul_left hg1 hd

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hg : Nat.gcd a p = 1 ∨ Nat.gcd a p = p := hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p)
  cases hg with
  | inl h1 => exact h1
  | inr hgp =>
    exfalso
    apply hnd
    rw [← hgp]
    exact Nat.gcd_dvd_left a p

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  apply prime_coprime_of_not_dvd hp
  intro hd
  have hle : p ≤ a := Nat.le_of_dvd ha0 hd
  omega

theorem prime_not_dvd_of_pos_lt {p a : Nat} (ha0 : 0 < a) (hap : a < p) : ¬ (p ∣ a) := by
  intro hd
  have hle : p ≤ a := Nat.le_of_dvd ha0 hd
  omega

/-! ### Constructive Modular Inverse -/

/-- Constructive modular inverse of `a` modulo `m` via `extGcd`. -/
def modInv (a m : Nat) : Nat :=
  if m = 0 then 0
  else
    let x := (extGcd a m).1
    (x % (m : Int)).toNat

theorem modInv_lt {a m : Nat} (hm : 0 < m) : modInv a m < m := by
  unfold modInv
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp only [hm0, ↓reduceIte]
  have hpos : (0 : Int) < (m : Int) := by omega
  have hlt : (extGcd a m).1 % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hpos
  have hnn : 0 ≤ (extGcd a m).1 % (m : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpos)
  omega

theorem modInv_mul_mod {a m : Nat} (hm : 0 < m) (hg : Nat.gcd a m = 1) :
    (a * modInv a m) % m = 1 % m := by
  unfold modInv
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp only [hm0, ↓reduceIte]
  have hspec := extGcd_spec a m
  dsimp only at hspec ⊢
  let x := (extGcd a m).1
  let y := (extGcd a m).2.1
  have hbez : (a : Int) * x + (m : Int) * y = 1 := by
    change (a : Int) * (extGcd a m).1 + (m : Int) * (extGcd a m).2.1 = 1
    rw [hspec.1, hspec.2, hg]; rfl
  have hpos : (0 : Int) < (m : Int) := by omega
  have hnn : 0 ≤ x % (m : Int) := Int.emod_nonneg x (Int.ne_of_gt hpos)
  have htoNat : (((x % (m : Int)).toNat : Nat) : Int) = x % (m : Int) := Int.toNat_of_nonneg hnn
  have hmod_int : ((a : Int) * (x % (m : Int))) % (m : Int) = (1 : Int) % (m : Int) := by
    have h1 : ((a : Int) * (x % (m : Int))) % (m : Int) = ((a : Int) * x) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : (a : Int) * x = 1 + (m : Int) * (-y) := by
      have : (m : Int) * (-y) = -((m : Int) * y) := Int.mul_neg _ _
      omega
    rw [h1, h2, Int.add_mul_emod_self_left]
  have hlhs : ((((a * (x % (m : Int)).toNat) % m : Nat)) : Int) =
      ((a : Int) * (x % (m : Int))) % (m : Int) := by
    rw [← htoNat]
    simp [Int.natCast_emod, Int.natCast_mul]
  have hrhs : (((1 % m : Nat)) : Int) = (1 : Int) % (m : Int) := by
    simp [Int.natCast_emod]
  change (a * (x % (m : Int)).toNat) % m = 1 % m
  omega

theorem mul_modInv_mod {a m : Nat} (hm : 0 < m) (hg : Nat.gcd a m = 1) :
    (modInv a m * a) % m = 1 % m := by
  rw [Nat.mul_comm]
  exact modInv_mul_mod hm hg

theorem mod_mul_cancel_left {a x y m : Nat} (hm : 0 < m) (hg : Nat.gcd a m = 1)
    (heq : (a * x) % m = (a * y) % m) : x % m = y % m := by
  have hinv := mul_modInv_mod hm hg
  calc x % m
      = (1 * x) % m := by simp
    _ = ((1 % m) * x) % m := by rw [Nat.mod_mul_mod]
    _ = (((modInv a m * a) % m) * x) % m := by rw [hinv]
    _ = (modInv a m * a * x) % m := by rw [Nat.mod_mul_mod]
    _ = (modInv a m * (a * x)) % m := by rw [Nat.mul_assoc]
    _ = (modInv a m * ((a * x) % m)) % m := by rw [Nat.mul_mod_mod]
    _ = (modInv a m * ((a * y) % m)) % m := by rw [heq]
    _ = (modInv a m * (a * y)) % m := by rw [Nat.mul_mod_mod]
    _ = (modInv a m * a * y) % m := by rw [Nat.mul_assoc]
    _ = (((modInv a m * a) % m) * y) % m := by rw [Nat.mod_mul_mod]
    _ = ((1 % m) * y) % m := by rw [hinv]
    _ = (1 * y) % m := by rw [Nat.mod_mul_mod]
    _ = y % m := by simp

theorem modInv_unique {a y m : Nat} (hm : 0 < m) (hg : Nat.gcd a m = 1)
    (hy : y < m) (heq : (a * y) % m = 1 % m) : y = modInv a m := by
  have hinv := modInv_mul_mod hm hg
  have hcancel : y % m = modInv a m % m :=
    mod_mul_cancel_left hm hg (by rw [heq, hinv])
  rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (modInv_lt hm)] at hcancel
  exact hcancel

/-! ### Factorial, Finite Sums, Finite Products, and Choice-Free Nodup Lists -/

/-- Standard factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem prime_not_dvd_fact {p n : Nat} (hp : IsPrime p) (hn : n < p) : ¬ (p ∣ fact n) := by
  induction n with
  | zero =>
    unfold fact
    intro hd
    have h1 : p = 1 := Nat.eq_one_of_dvd_one hd
    exact prime_ne_one hp h1
  | succ k ih =>
    unfold fact
    intro hd
    cases prime_dvd_mul hp hd with
    | inl hk =>
      exact prime_not_dvd_of_pos_lt (Nat.succ_pos k) hn hk
    | inr hf =>
      exact ih (Nat.lt_of_succ_lt hn) hf

theorem dvd_fact_of_pos_le {d n : Nat} (hd0 : 0 < d) (hdn : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold fact
    by_cases h : d = k + 1
    · rw [h]; exact Nat.dvd_mul_right (k + 1) (fact k)
    · have hle : d ≤ k := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (fact k) (k + 1))

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Finite product `∏_{i=0}^{n-1} f i`. -/
def prodRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

/-- Sum of elements of a `List Nat`. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Product of elements of a `List Nat`. -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih]
    dsimp only
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    unfold sumRange
    rw [ih, Nat.mul_add]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    unfold sumRange
    rw [ih, Nat.add_mul]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    unfold sumRange
    rw [ih, Nat.succ_mul]

theorem sumRange_mod (n p : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i % p = g i % p) :
    sumRange n f % p = sumRange n g % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [Nat.add_mod, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), ← Nat.add_mod]

theorem sumRange_single {n j : Nat} (hj : j < n) (f : Nat → Nat)
    (hzero : ∀ i, i < n → i ≠ j → f i = 0) :
    sumRange n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases hkj : k = j
    · subst hkj
      have hprev : sumRange k f = 0 := by
        have h1 := sumRange_congr (n := k) (f := f) (g := fun _ => 0)
          (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [h1, sumRange_const, Nat.mul_zero]
      rw [hprev, Nat.zero_add]
    · have hjk : j < k := by omega
      have hfk : f k = 0 := hzero k (Nat.lt_succ_self k) hkj
      rw [hfk, Nat.add_zero]
      exact ih hjk (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)

theorem prodRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prodRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodRange_mul (n : Nat) (f g : Nat → Nat) :
    prodRange n (fun i => f i * g i) = prodRange n f * prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prodRange
    rw [ih]
    rw [Nat.mul_assoc, Nat.mul_left_comm (prodRange k g) (f k) (g k), ← Nat.mul_assoc]

theorem prodRange_const (n c : Nat) : prodRange n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prodRange
    rw [ih, Nat.pow_succ]

theorem prodRange_mod (n p : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i % p = g i % p) :
    prodRange n f % p = prodRange n g % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prodRange
    rw [Nat.mul_mod, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), ← Nat.mul_mod]

theorem prodRange_succ_eq_fact (n : Nat) : prodRange n (fun i => i + 1) = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold prodRange fact
    rw [ih, Nat.mul_comm]

theorem sumList_append (L1 L2 : List Nat) : sumList (L1 ++ L2) = sumList L1 + sumList L2 := by
  induction L1 with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem prodList_append (L1 L2 : List Nat) : prodList (L1 ++ L2) = prodList L1 * prodList L2 := by
  induction L1 with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Nat.mul_assoc]

theorem prodList_map_range (n : Nat) (f : Nat → Nat) :
    prodList ((List.range n).map f) = prodRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, prodList_append, ih]
    simp [prodList, prodRange]

theorem sumList_map_range (n : Nat) (f : Nat → Nat) :
    sumList ((List.range n).map f) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumList_append, ih]
    simp [sumList, sumRange]

/-- Choice-free pairwise-distinctness predicate on `List Nat`. -/
inductive Nodup : List Nat → Prop
  | nil : Nodup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → Nodup xs → Nodup (x :: xs)

/-- Choice-free element erasure on `List Nat`. -/
def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseNat x ys

theorem prodList_erase {x : Nat} {L : List Nat} (hx : x ∈ L) :
    prodList L = x * prodList (eraseNat x L) := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [eraseNat, prodList]
    · have hxys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hyx
        | tail _ h => exact h
      simp [eraseNat, hyx, prodList]
      rw [ih hxys]
      rw [Nat.mul_left_comm]

theorem sumList_erase {x : Nat} {L : List Nat} (hx : x ∈ L) :
    sumList L = x + sumList (eraseNat x L) := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [eraseNat, sumList]
    · have hxys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hyx
        | tail _ h => exact h
      simp [eraseNat, hyx, sumList]
      rw [ih hxys]
      omega

theorem length_erase_of_mem {x : Nat} {L : List Nat} (hx : x ∈ L) :
    (eraseNat x L).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [eraseNat]
    · have hxys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hyx
        | tail _ h => exact h
      simp [eraseNat, hyx]
      have := ih hxys
      omega

theorem mem_of_mem_erase {x y : Nat} {L : List Nat} (hy : y ∈ eraseNat x L) : y ∈ L := by
  induction L with
  | nil => simp [eraseNat] at hy
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      simp [eraseNat] at hy
      exact List.mem_cons_of_mem z hy
    · simp [eraseNat, hzx] at hy
      cases hy with
      | inl h => subst h; exact List.mem_cons_self
      | inr h => exact List.mem_cons_of_mem z (ih h)

theorem not_mem_erase_of_nodup {x : Nat} {L : List Nat} (hn : Nodup L) : x ∉ eraseNat x L := by
  induction hn with
  | nil => simp [eraseNat]
  | cons hnot hnd ih =>
    rename_i y ys
    by_cases hyx : y = x
    · subst hyx
      simp [eraseNat]
      exact hnot
    · simp [eraseNat, hyx]
      exact ⟨fun h => hyx h.symm, ih⟩

theorem mem_erase_of_ne {x y : Nat} {L : List Nat} (hy : y ∈ L) (hne : y ≠ x) :
    y ∈ eraseNat x L := by
  induction L with
  | nil => cases hy
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      simp [eraseNat]
      cases hy with
      | head => exact absurd rfl hne
      | tail _ h => exact h
    · simp [eraseNat, hzx]
      cases hy with
      | head => exact Or.inl rfl
      | tail _ h => exact Or.inr (ih h)

theorem nodup_erase {x : Nat} {L : List Nat} (hn : Nodup L) : Nodup (eraseNat x L) := by
  induction hn with
  | nil => exact Nodup.nil
  | cons hnot hnd ih =>
    rename_i y ys
    by_cases hyx : y = x
    · subst hyx
      simp [eraseNat]
      exact hnd
    · simp [eraseNat, hyx]
      refine Nodup.cons ?_ ih
      intro hmem
      exact hnot (mem_of_mem_erase hmem)

theorem nodup_sublist_length_le {L M : List Nat} (hL : Nodup L) (hsub : ∀ x, x ∈ L → x ∈ M) :
    L.length ≤ M.length := by
  induction hL generalizing M with
  | nil => exact Nat.zero_le _
  | cons hnot hnd ih =>
    rename_i x xs
    have hxM : x ∈ M := hsub x List.mem_cons_self
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseNat x M := by
      intro y hy
      have hyx : y ≠ x := fun heq => hnot (heq ▸ hy)
      exact mem_erase_of_ne (hsub y (List.mem_cons_of_mem x hy)) hyx
    have hle := ih hsub'
    have hlen := length_erase_of_mem hxM
    simp
    omega

theorem nodup_same_length_prod {L M : List Nat} (hL : Nodup L) (hM : Nodup M)
    (hsub : ∀ x, x ∈ L → x ∈ M) (hlen : L.length = M.length) :
    prodList L = prodList M := by
  induction hL generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons hnot hnd ih =>
    rename_i x xs
    have hxM : x ∈ M := hsub x List.mem_cons_self
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseNat x M := by
      intro y hy
      have hyx : y ≠ x := fun heq => hnot (heq ▸ hy)
      exact mem_erase_of_ne (hsub y (List.mem_cons_of_mem x hy)) hyx
    have hlenM := length_erase_of_mem hxM
    have hlen' : xs.length = (eraseNat x M).length := by
      have hxs : (x :: xs).length = xs.length + 1 := rfl
      omega
    have hprod_eq := ih (nodup_erase hM) hsub' hlen'
    rw [prodList_erase hxM]
    simp only [prodList, hprod_eq]

theorem nodup_same_length_sum {L M : List Nat} (hL : Nodup L) (hM : Nodup M)
    (hsub : ∀ x, x ∈ L → x ∈ M) (hlen : L.length = M.length) :
    sumList L = sumList M := by
  induction hL generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons hnot hnd ih =>
    rename_i x xs
    have hxM : x ∈ M := hsub x List.mem_cons_self
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseNat x M := by
      intro y hy
      have hyx : y ≠ x := fun heq => hnot (heq ▸ hy)
      exact mem_erase_of_ne (hsub y (List.mem_cons_of_mem x hy)) hyx
    have hlenM := length_erase_of_mem hxM
    have hlen' : xs.length = (eraseNat x M).length := by
      have hxs : (x :: xs).length = xs.length + 1 := rfl
      omega
    have hsum_eq := ih (nodup_erase hM) hsub' hlen'
    rw [sumList_erase hxM]
    simp only [sumList, hsum_eq]

theorem nodup_append_of_disjoint {L1 L2 : List Nat} (h1 : Nodup L1) (h2 : Nodup L2)
    (hdisj : ∀ x, x ∈ L1 → x ∉ L2) : Nodup (L1 ++ L2) := by
  induction h1 with
  | nil => exact h2
  | cons hnot hnd ih =>
    rename_i x xs
    refine Nodup.cons ?_ (ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy)))
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h => exact hnot h
    | inr h => exact hdisj x List.mem_cons_self h

theorem nodup_map_inj {L : List Nat} {f : Nat → Nat} (hL : Nodup L)
    (hinj : ∀ a b, a ∈ L → b ∈ L → f a = f b → a = b) : Nodup (L.map f) := by
  induction hL with
  | nil => exact Nodup.nil
  | cons hnot hnd ih =>
    rename_i x xs
    refine Nodup.cons ?_ (ih (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)))
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx : y = x := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hfy
    exact hnot (hyx ▸ hy)

theorem nodup_range (n : Nat) : Nodup (List.range n) := by
  induction n with
  | zero => exact Nodup.nil
  | succ k ih =>
    rw [List.range_succ]
    refine nodup_append_of_disjoint ih (Nodup.cons (by simp) Nodup.nil) ?_
    intro x hx hmem
    have hxk : x < k := List.mem_range.mp hx
    simp at hmem
    omega

/-- Constructive Pigeonhole Principle: a duplicate-free list of naturals `< n` has length `≤ n`. -/
theorem pigeonhole_nodup_lt {L : List Nat} {n : Nat} (hL : Nodup L) (hlt : ∀ x, x ∈ L → x < n) :
    L.length ≤ n := by
  have h := nodup_sublist_length_le hL (M := List.range n) (fun x hx => List.mem_range.mpr (hlt x hx))
  simpa using h

/-- Constructive common-element finder between two lists (decidable without Choice). -/
def findCommon : List Nat → List Nat → Option Nat
  | [], _ => none
  | x :: xs, T => if x ∈ T then some x else findCommon xs T

theorem findCommon_some_spec {S T : List Nat} {x : Nat} (h : findCommon S T = some x) :
    x ∈ S ∧ x ∈ T := by
  induction S with
  | nil => simp [findCommon] at h
  | cons y ys ih =>
    unfold findCommon at h
    split at h
    · next hy =>
      injection h with hyx
      subst hyx
      exact ⟨List.mem_cons_self, hy⟩
    · next _ =>
      have ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem y h1, h2⟩

theorem findCommon_none_disjoint {S T : List Nat} (h : findCommon S T = none) :
    ∀ x, x ∈ S → x ∉ T := by
  induction S with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    unfold findCommon at h
    split at h
    · simp at h
    · next hy =>
      intro x hx
      cases hx with
      | head => exact hy
      | tail _ hxs => exact ih h x hxs

/-- Constructive Pigeonhole Intersection: two duplicate-free lists of elements `< n`
    whose combined length exceeds `n` share a computable common element. -/
theorem pigeonhole_common {S T : List Nat} {n : Nat}
    (hS : Nodup S) (hT : Nodup T)
    (hSlt : ∀ x, x ∈ S → x < n) (hTlt : ∀ x, x ∈ T → x < n)
    (hlen : n < S.length + T.length) :
    ∃ x, findCommon S T = some x ∧ x ∈ S ∧ x ∈ T := by
  cases hfc : findCommon S T with
  | some x =>
    have ⟨h1, h2⟩ := findCommon_some_spec hfc
    exact ⟨x, rfl, h1, h2⟩
  | none =>
    exfalso
    have hdisj := findCommon_none_disjoint hfc
    have hnodup : Nodup (S ++ T) := nodup_append_of_disjoint hS hT hdisj
    have hall : ∀ x, x ∈ S ++ T → x < n := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hSlt x h
      | inr h => exact hTlt x h
    have hle := pigeonhole_nodup_lt hnodup hall
    simp at hle
    omega

end ArithmeticCombinatorics
