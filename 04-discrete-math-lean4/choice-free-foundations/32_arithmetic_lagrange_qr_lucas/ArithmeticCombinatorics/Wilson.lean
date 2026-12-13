/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/Wilson.lean
  Pillar 2: Universal Wilson's Theorem (all primes), Wilson's Converse,
  Fermat's Little Theorem, Fermat's Two-Square Lemma (p ≡ 1 mod 4), and
  Euler's Criterion for Quadratic Residues — all via constructive finite
  involution pairing with zero Mathlib and zero Classical.choice.
-/
import ArithmeticCombinatorics.Core

namespace ArithmeticCombinatorics

/-! ### Constructive Involution-Pairing Product Theorem -/

/-- If `f` is a fixed-point-free involution on a duplicate-free list `L` with
    `(x * f x) % p = c % p` for all `x ∈ L`, then `L.length` is even and
    `prodList L % p = (c ^ (L.length / 2)) % p`. -/
theorem involution_pairing_prod (L : List Nat) (f : Nat → Nat) (p c : Nat)
    (hnd : Nodup L)
    (hclosed : ∀ x, x ∈ L → f x ∈ L)
    (hinv : ∀ x, x ∈ L → f (f x) = x)
    (hnofix : ∀ x, x ∈ L → f x ≠ x)
    (hprod : ∀ x, x ∈ L → (x * f x) % p = c % p) :
    L.length % 2 = 0 ∧ prodList L % p = (c ^ (L.length / 2)) % p := by
  match L with
  | [] =>
    exact ⟨rfl, rfl⟩
  | x :: rest =>
    cases hnd with
    | cons hxnot hnd_rest =>
      have hfx_in : f x ∈ x :: rest := hclosed x List.mem_cons_self
      have hfx_ne : f x ≠ x := hnofix x List.mem_cons_self
      have hfx_rest : f x ∈ rest := by
        cases List.mem_cons.mp hfx_in with
        | inl h => exact absurd h hfx_ne
        | inr h => exact h
      let L' := eraseNat (f x) rest
      have hlen_er : L'.length + 1 = rest.length := length_erase_of_mem hfx_rest
      have hlen_eq : (x :: rest).length = L'.length + 2 := by
        have : (x :: rest).length = rest.length + 1 := rfl
        omega
      have hnd' : Nodup L' := nodup_erase hnd_rest
      have hsubL : ∀ y, y ∈ L' → y ∈ x :: rest :=
        fun y hy => List.mem_cons_of_mem x (mem_of_mem_erase hy)
      have hclosed' : ∀ y, y ∈ L' → f y ∈ L' := by
        intro y hy
        have hy_rest : y ∈ rest := mem_of_mem_erase hy
        have hy_ne_x : y ≠ x := fun heq => hxnot (heq ▸ hy_rest)
        have hy_ne_fx : y ≠ f x := fun heq =>
          not_mem_erase_of_nodup hnd_rest (heq ▸ hy)
        have hfy_in : f y ∈ x :: rest := hclosed y (hsubL y hy)
        have hfy_ne_x : f y ≠ x := by
          intro hEq
          have h1 : f (f y) = f x := congrArg f hEq
          rw [hinv y (hsubL y hy)] at h1
          exact hy_ne_fx h1
        have hfy_rest : f y ∈ rest := by
          cases List.mem_cons.mp hfy_in with
          | inl h => exact absurd h hfy_ne_x
          | inr h => exact h
        have hfy_ne_fx : f y ≠ f x := by
          intro hEq
          have h1 : f (f y) = f (f x) := congrArg f hEq
          rw [hinv y (hsubL y hy), hinv x List.mem_cons_self] at h1
          exact hy_ne_x h1
        exact mem_erase_of_ne hfy_rest hfy_ne_fx
      have hinv' : ∀ y, y ∈ L' → f (f y) = y := fun y hy => hinv y (hsubL y hy)
      have hnofix' : ∀ y, y ∈ L' → f y ≠ y := fun y hy => hnofix y (hsubL y hy)
      have hprod' : ∀ y, y ∈ L' → (y * f y) % p = c % p := fun y hy => hprod y (hsubL y hy)
      have hlt : L'.length < (x :: rest).length := by omega
      have ⟨heven', hmod'⟩ := involution_pairing_prod L' f p c hnd' hclosed' hinv' hnofix' hprod'
      refine ⟨by omega, ?_⟩
      have hprod_split : prodList (x :: rest) = (x * f x) * prodList L' := by
        simp only [prodList]
        rw [prodList_erase hfx_rest, Nat.mul_assoc]
      have hdiv_eq : (x :: rest).length / 2 = L'.length / 2 + 1 := by omega
      rw [hprod_split, hdiv_eq, Nat.pow_succ, Nat.mul_comm (c ^ (L'.length / 2)) c]
      calc ((x * f x) * prodList L') % p
          = (((x * f x) % p) * (prodList L' % p)) % p := Nat.mul_mod _ _ _
        _ = ((c % p) * (c ^ (L'.length / 2) % p)) % p := by
              rw [hprod x List.mem_cons_self, hmod']
        _ = (c * c ^ (L'.length / 2)) % p := (Nat.mul_mod _ _ _).symm
termination_by L.length

/-! ### Contiguous Integer Range Helpers -/

/-- Contiguous list `[a, a+1, ..., a+k-1]`. -/
def listRangeFrom (a k : Nat) : List Nat :=
  (List.range k).map (fun i => a + i)

theorem mem_listRangeFrom {a k x : Nat} :
    x ∈ listRangeFrom a k ↔ a ≤ x ∧ x < a + k := by
  unfold listRangeFrom
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hik : i < k := List.mem_range.mp hi
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    refine List.mem_map.mpr ⟨x - a, List.mem_range.mpr (by omega), by omega⟩

theorem nodup_listRangeFrom (a k : Nat) : Nodup (listRangeFrom a k) := by
  unfold listRangeFrom
  apply nodup_map_inj (nodup_range k)
  intro i j _ _ h
  omega

theorem length_listRangeFrom (a k : Nat) : (listRangeFrom a k).length = k := by
  simp [listRangeFrom]

theorem prodList_listRangeFrom_one (n : Nat) : prodList (listRangeFrom 1 n) = fact n := by
  unfold listRangeFrom
  rw [prodList_map_range]
  have h : prodRange n (fun i => 1 + i) = prodRange n (fun i => i + 1) :=
    prodRange_congr (fun i _ => Nat.add_comm 1 i)
  rw [h, prodRange_succ_eq_fact]

theorem fact_eq_mul_pred (m : Nat) (hm : 0 < m) : fact m = m * fact (m - 1) := by
  cases m with
  | zero => omega
  | succ k => rfl

theorem fact_eq_prod_two_to_pred (p : Nat) (hp : 3 ≤ p) :
    fact (p - 1) = (p - 1) * prodList (listRangeFrom 2 (p - 3)) := by
  have h2 : fact (p - 1) = (p - 1) * fact (p - 2) := by
    have := fact_eq_mul_pred (p - 1) (by omega)
    simpa [show p - 1 - 1 = p - 2 by omega] using this
  rw [h2]
  congr 1
  have h3 : p - 2 = (p - 3) + 1 := by omega
  rw [← prodList_listRangeFrom_one (p - 2)]
  unfold listRangeFrom
  rw [prodList_map_range, prodList_map_range]
  -- Show prodRange (k + 1) (1 + ·) = prodRange k (2 + ·)
  have hshift : ∀ k, prodRange (k + 1) (fun i => 1 + i) = prodRange k (fun i => 2 + i) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      unfold prodRange
      rw [ih]
      dsimp only
      have h12 : 1 + (m + 1) = 2 + m := by omega
      rw [h12]
  rw [h3, hshift (p - 3)]

/-! ### Pillar 2A: Universal Wilson's Theorem -/

/-- **THEOREM 2A — Universal Wilson's Theorem**:
    For EVERY prime `p`, `(p - 1)! ≡ p - 1 (mod p)`. -/
theorem wilson_theorem_all_primes (p : Nat) (hp : IsPrime p) :
    fact (p - 1) % p = p - 1 := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · have hodd : p % 2 = 1 := prime_odd_of_ne_two hp hp2
    have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
    have hp_pos : 0 < p := prime_pos hp
    let L := listRangeFrom 2 (p - 3)
    have hnd : Nodup L := nodup_listRangeFrom 2 (p - 3)
    have hmem_iff : ∀ x, x ∈ L ↔ 2 ≤ x ∧ x ≤ p - 2 := by
      intro x
      rw [mem_listRangeFrom]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
    let f : Nat → Nat := fun x => modInv x p
    have hprod_one : ∀ x, x ∈ L → (x * f x) % p = 1 % p := by
      intro x hx
      have ⟨h2, hle⟩ := (hmem_iff x).mp hx
      have hcop : Nat.gcd x p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
      exact modInv_mul_mod hp_pos hcop
    have hclosed : ∀ x, x ∈ L → f x ∈ L := by
      intro x hx
      have ⟨h2, hle⟩ := (hmem_iff x).mp hx
      have hlt : f x < p := modInv_lt hp_pos
      have hmul : (x * f x) % p = 1 := by
        rw [hprod_one x hx, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have hne0 : f x ≠ 0 := by
        intro h0; rw [h0, Nat.mul_zero, Nat.zero_mod] at hmul; omega
      have hne1 : f x ≠ 1 := by
        intro h1
        rw [h1, Nat.mul_one, Nat.mod_eq_of_lt (by omega : x < p)] at hmul
        omega
      have hne_pred : f x ≠ p - 1 := by
        intro hpm1
        rw [hpm1] at hmul
        have hsq : ((p - 1) * (p - 1)) % p = 1 := by
          have hid : (p - 1) * (p - 1) = 1 + p * (p - 2) := by
            have : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
              have hp1 : (p - 1) + 1 = p := by omega
              calc (p - 1) * (p - 1) + 2 * p
                  = (p - 1) * (p - 1) + (p - 1) + (p - 1) + 2 := by omega
                _ = (p - 1) * ((p - 1) + 1) + ((p - 1) + 1) + 1 := by
                      rw [Nat.mul_add, Nat.mul_one]; omega
                _ = (p - 1) * p + p + 1 := by rw [hp1]
                _ = ((p - 1) + 1) * p + 1 := by rw [Nat.add_mul, Nat.one_mul]
                _ = p * p + 1 := by rw [hp1]
            have hmul2 : p * (p - 2) + 2 * p = p * p := by
              have : p * (p - 2) + p * 2 = p * ((p - 2) + 2) := (Nat.mul_add p (p - 2) 2).symm
              have hsub : (p - 2) + 2 = p := by omega
              rw [hsub] at this
              rw [Nat.mul_comm 2 p]
              exact this
            omega
          rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p)]
        have hcop_pm1 : Nat.gcd (p - 1) p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
        have hcancel := mod_mul_cancel_left (a := p - 1) (x := x) (y := p - 1) hp_pos hcop_pm1
          (by rw [Nat.mul_comm (p - 1) x, hmul, hsq])
        rw [Nat.mod_eq_of_lt (by omega : x < p), Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hcancel
        omega
      exact (hmem_iff (f x)).mpr ⟨by omega, by omega⟩
    have hinv : ∀ x, x ∈ L → f (f x) = x := by
      intro x hx
      have ⟨h2, hle⟩ := (hmem_iff x).mp hx
      have ⟨h2', hle'⟩ := (hmem_iff (f x)).mp (hclosed x hx)
      have hcop_fx : Nat.gcd (f x) p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
      have hmul : (f x * x) % p = 1 % p := by
        rw [Nat.mul_comm]; exact hprod_one x hx
      exact (modInv_unique hp_pos hcop_fx (by omega : x < p) hmul).symm
    have hnofix : ∀ x, x ∈ L → f x ≠ x := by
      intro x hx hfix
      have ⟨h2, hle⟩ := (hmem_iff x).mp hx
      have hmul : (x * x) % p = 1 := by
        have h1 := hprod_one x hx
        rw [hfix, Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
        exact h1
      have hdvd : p ∣ x * x - 1 := by
        have h1 : x * x ≥ 1 := Nat.mul_pos (by omega) (by omega)
        have hmod : (x * x - 1) % p = 0 := by
          have : x * x = (x * x - 1) + 1 := by omega
          have hdiv := Nat.div_add_mod (x * x) p
          rw [hmul] at hdiv
          have : x * x - 1 = p * (x * x / p) := by omega
          rw [this, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hmod
      have hfact_diff : (x - 1) * (x + 1) = x * x - 1 := by
        have h1 : (x - 1) * (x + 1) + 1 = x * x := by
          calc (x - 1) * (x + 1) + 1
              = (x - 1) * x + (x - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
            _ = (x - 1) * x + x := by omega
            _ = ((x - 1) + 1) * x := by rw [Nat.add_mul, Nat.one_mul]
            _ = x * x := by
                  have hx1 : (x - 1) + 1 = x := by omega
                  rw [hx1]
        omega
      rw [← hfact_diff] at hdvd
      cases prime_dvd_mul hp hdvd with
      | inl h1 => exact prime_not_dvd_of_pos_lt (by omega) (by omega) h1
      | inr h2' => exact prime_not_dvd_of_pos_lt (by omega) (by omega) h2'
    have ⟨_, hLprod⟩ := involution_pairing_prod L f p 1 hnd hclosed hinv hnofix hprod_one
    rw [Nat.one_pow] at hLprod
    rw [fact_eq_prod_two_to_pred p hp3]
    calc ((p - 1) * prodList L) % p
        = (((p - 1) % p) * (prodList L % p)) % p := Nat.mul_mod _ _ _
      _ = (((p - 1) % p) * (1 % p)) % p := by rw [hLprod]
      _ = ((p - 1) * 1) % p := (Nat.mul_mod _ _ _).symm
      _ = p - 1 := by rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

/-- **THEOREM 2B — Converse of Wilson's Theorem**:
    If `n ≥ 2` and `(n - 1)! ≡ n - 1 (mod n)`, then `n` is prime. -/
theorem wilson_converse (n : Nat) (hn : 2 ≤ n) (hw : fact (n - 1) % n = n - 1) :
    IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    have := Nat.eq_zero_of_zero_dvd hd
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
        have hd_le_pred : d ≤ n - 1 := by omega
        have hd_fact : d ∣ fact (n - 1) := dvd_fact_of_pos_le (by omega) hd_le_pred
        have hmod_d : fact (n - 1) % d = 0 := Nat.mod_eq_zero_of_dvd hd_fact
        have hred : fact (n - 1) % d = (n - 1) % d := by
          rcases hd with ⟨k, rfl⟩
          have h1 := Nat.mod_mul_right_mod (fact (d * k - 1)) d k
          rw [hw] at h1
          exact h1.symm
        have hd_pred : d ∣ n - 1 := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hd with ⟨k1, hk1⟩
        rcases hd_pred with ⟨k2, hk2⟩
        have hsub : d * (k1 - k2) = 1 := by
          rw [Nat.mul_sub_left_distrib]
          omega
        have hd_one : d ∣ 1 := ⟨k1 - k2, hsub.symm⟩
        exact hd1 (Nat.eq_one_of_dvd_one hd_one)

/-! ### Pillar 2C: Fermat's Two-Square Lemma (p ≡ 1 mod 4) -/

/-- Partial descending factorial product `∏_{i=0}^{t-1} (n - i)`. -/
theorem prodRange_desc_mul_fact (n t : Nat) (ht : t ≤ n) :
    prodRange t (fun i => n - i) * fact (n - t) = fact n := by
  induction t with
  | zero =>
    simp [prodRange]
  | succ k ih =>
    unfold prodRange
    have hk : k ≤ n := by omega
    have hstep : (n - k) * fact (n - (k + 1)) = fact (n - k) := by
      have hpos : 0 < n - k := by omega
      have := fact_eq_mul_pred (n - k) hpos
      have hsub : n - k - 1 = n - (k + 1) := by omega
      rw [hsub] at this
      exact this.symm
    dsimp only
    rw [Nat.mul_assoc, hstep]
    exact ih hk

/-- Integer product over `0 .. n-1` congruence helper. -/
theorem prodRange_int_emod_sign (p t : Nat) (ht : t < p) :
    ((prodRange t (fun i => p - (i + 1)) : Nat) : Int) % (p : Int) =
    ((-1 : Int) ^ t * ((fact t : Nat) : Int)) % (p : Int) := by
  induction t with
  | zero =>
    simp [prodRange, fact]
  | succ k ih =>
    unfold prodRange fact
    have hk : k < p := by omega
    have ihk := ih hk
    have hterm : ((p - (k + 1) : Nat) : Int) % (p : Int) = (-((k + 1 : Nat) : Int)) % (p : Int) := by
      have heq : ((p - (k + 1) : Nat) : Int) = -((k + 1 : Nat) : Int) + (p : Int) * 1 := by omega
      rw [heq, Int.add_mul_emod_self_left]
    calc (((prodRange k (fun i => p - (i + 1)) * (p - (k + 1)) : Nat)) : Int) % (p : Int)
        = ((((prodRange k (fun i => p - (i + 1)) : Nat) : Int) % (p : Int)) *
           (((p - (k + 1) : Nat) : Int) % (p : Int))) % (p : Int) := by
             simp only [Int.natCast_mul]; exact Int.mul_emod _ _ _
      _ = ((((-1 : Int) ^ k * ((fact k : Nat) : Int)) % (p : Int)) *
           ((-((k + 1 : Nat) : Int)) % (p : Int))) % (p : Int) := by
             rw [ihk, hterm]
      _ = (((-1 : Int) ^ k * ((fact k : Nat) : Int)) * (-((k + 1 : Nat) : Int))) % (p : Int) :=
             (Int.mul_emod _ _ _).symm
      _ = ((-1 : Int) ^ (k + 1) * (((k + 1) * fact k : Nat) : Int)) % (p : Int) := by
             congr 1
             rw [Int.pow_succ, Int.natCast_mul]
             have hneg : -((k + 1 : Nat) : Int) = (-1 : Int) * ((k + 1 : Nat) : Int) := by omega
             rw [hneg]
             -- pure commutative ring rearrangement
             rw [Int.mul_assoc, Int.mul_left_comm ((fact k : Nat) : Int) (-1 : Int) ((k + 1 : Nat) : Int),
                 ← Int.mul_assoc ((-1 : Int) ^ k) (-1 : Int),
                 Int.mul_comm ((fact k : Nat) : Int) ((k + 1 : Nat) : Int),
                 Int.mul_assoc]

/-- **THEOREM 2C — Fermat's Two-Square Lemma**:
    For every prime `p ≡ 1 (mod 4)`, `x = ((p - 1)/2)!` satisfies `x^2 + 1 ≡ 0 (mod p)`. -/
theorem fermat_two_square_lemma (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) :
    (fact ((p - 1) / 2) * fact ((p - 1) / 2) + 1) % p = 0 := by
  let k := (p - 1) / 2
  have hp5 : 5 ≤ p := by have := hp.1; omega
  have h2k : 2 * k = p - 1 := by omega
  have hkeven : k % 2 = 0 := by omega
  have hfact_split : prodRange k (fun i => p - (i + 1)) * fact k = fact (p - 1) := by
    have h1 := prodRange_desc_mul_fact (p - 1) k (by omega)
    have hsub : p - 1 - k = k := by omega
    rw [hsub] at h1
    have hcongr : prodRange k (fun i => p - (i + 1)) = prodRange k (fun i => (p - 1) - i) :=
      prodRange_congr (fun i _ => by omega)
    rw [hcongr]
    exact h1
  have hsign : (-1 : Int) ^ k = 1 := by
    have hk2 : k = 2 * (k / 2) := by omega
    rw [hk2, Int.pow_mul]
    have hsq : (-1 : Int) ^ 2 = 1 := by decide
    rw [hsq, Int.one_pow]
  have hmod_int := prodRange_int_emod_sign p k (by omega)
  rw [hsign, Int.one_mul] at hmod_int
  have hmod_nat : prodRange k (fun i => p - (i + 1)) % p = fact k % p := by
    have h1 : (((prodRange k (fun i => p - (i + 1)) % p : Nat)) : Int) =
        ((prodRange k (fun i => p - (i + 1)) : Nat) : Int) % (p : Int) := by
      simp [Int.natCast_emod]
    have h2 : (((fact k % p : Nat)) : Int) = ((fact k : Nat) : Int) % (p : Int) := by
      simp [Int.natCast_emod]
    omega
  have hwilson : fact (p - 1) % p = p - 1 := wilson_theorem_all_primes p hp
  have hsq_mod : (fact k * fact k) % p = p - 1 := by
    calc (fact k * fact k) % p
        = ((fact k % p) * (fact k % p)) % p := Nat.mul_mod _ _ _
      _ = ((prodRange k (fun i => p - (i + 1)) % p) * (fact k % p)) % p := by rw [← hmod_nat]
      _ = (prodRange k (fun i => p - (i + 1)) * fact k) % p := (Nat.mul_mod _ _ _).symm
      _ = fact (p - 1) % p := by rw [hfact_split]
      _ = p - 1 := hwilson
  calc (fact k * fact k + 1) % p
      = ((fact k * fact k) % p + 1 % p) % p := Nat.add_mod _ _ _
    _ = ((p - 1) + 1 % p) % p := by rw [hsq_mod]
    _ = ((p - 1) + 1) % p := by rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
    _ = p % p := by
          have hp1 : p - 1 + 1 = p := by omega
          rw [hp1]
    _ = 0 := Nat.mod_self p

theorem fermat_two_square_exists (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) :
    ∃ x : Nat, x < p ∧ (x * x + 1) % p = 0 := by
  let x := fact ((p - 1) / 2) % p
  refine ⟨x, Nat.mod_lt _ (prime_pos hp), ?_⟩
  have h := fermat_two_square_lemma p hp hp4
  have heq : (x * x + 1) % p = (fact ((p - 1) / 2) * fact ((p - 1) / 2) + 1) % p := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp only [x, Nat.mod_mod]
    rw [← Nat.mul_mod, ← Nat.add_mod]
  rw [heq, h]

/-! ### Fermat's Little Theorem (via Constructive Permutation Bijection) -/

/-- **Fermat's Little Theorem**: for every prime `p` and `a` not divisible by `p`,
    `a ^ (p - 1) % p = 1`. -/
theorem fermat_little_theorem (p a : Nat) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp_pos : 0 < p := prime_pos hp
  have hp2 : 2 ≤ p := hp.1
  have hcop_a : Nat.gcd a p = 1 := prime_coprime_of_not_dvd hp hnd
  let L := listRangeFrom 1 (p - 1)
  let M := L.map (fun j => (a * j) % p)
  have hndL : Nodup L := nodup_listRangeFrom 1 (p - 1)
  have hndM : Nodup M := by
    apply nodup_map_inj hndL
    intro x y hx hy heq
    have hx' := mem_listRangeFrom.mp hx
    have hy' := mem_listRangeFrom.mp hy
    have hcancel := mod_mul_cancel_left hp_pos hcop_a heq
    rw [Nat.mod_eq_of_lt (by omega : x < p), Nat.mod_eq_of_lt (by omega : y < p)] at hcancel
    exact hcancel
  have hsub : ∀ z, z ∈ M → z ∈ L := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    have hj' := mem_listRangeFrom.mp hj
    have hlt : (a * j) % p < p := Nat.mod_lt _ hp_pos
    have hpos : 0 < (a * j) % p := by
      by_cases h0 : (a * j) % p = 0
      · exfalso
        have hdvd : p ∣ a * j := Nat.dvd_of_mod_eq_zero h0
        cases prime_dvd_mul hp hdvd with
        | inl ha => exact hnd ha
        | inr hjd => exact prime_not_dvd_of_pos_lt (by omega) (by omega) hjd
      · omega
    exact mem_listRangeFrom.mpr ⟨by omega, by omega⟩
  have hlen : M.length = L.length := by simp [M]
  have hprod_eq : prodList M = prodList L := nodup_same_length_prod hndM hndL hsub hlen
  have hprodL : prodList L = fact (p - 1) := prodList_listRangeFrom_one (p - 1)
  have hprodM_mod : prodList M % p = (a ^ (p - 1) * fact (p - 1)) % p := by
    have hM_range : prodList M = prodRange (p - 1) (fun i => (a * (1 + i)) % p) := by
      simp only [M, L, listRangeFrom, List.map_map]
      rw [prodList_map_range]
      rfl
    rw [hM_range]
    calc prodRange (p - 1) (fun i => (a * (1 + i)) % p) % p
        = prodRange (p - 1) (fun i => a * (1 + i)) % p :=
            prodRange_mod (p - 1) p _ _ (fun i _ => Nat.mod_mod _ _)
      _ = (prodRange (p - 1) (fun _ => a) * prodRange (p - 1) (fun i => 1 + i)) % p := by
            rw [prodRange_mul]
      _ = (a ^ (p - 1) * fact (p - 1)) % p := by
            rw [prodRange_const, ← prodList_map_range,
                show (List.range (p - 1)).map (fun i => 1 + i) = listRangeFrom 1 (p - 1) from rfl,
                prodList_listRangeFrom_one]
  have hcong : (fact (p - 1) * a ^ (p - 1)) % p = (fact (p - 1) * 1) % p := by
    rw [Nat.mul_comm (fact (p - 1)), ← hprodM_mod, hprod_eq, hprodL, Nat.mul_one]
  have hcop_fact : Nat.gcd (fact (p - 1)) p = 1 :=
    prime_coprime_of_not_dvd hp (prime_not_dvd_fact hp (by omega))
  have hcancel := mod_mul_cancel_left hp_pos hcop_fact hcong
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hcancel
  exact hcancel

/-! ### Constructive Quadratic Residue Predicate & Euler's Criterion -/

/-- Decidable quadratic residue predicate modulo `p`. -/
def IsQuadRes (p a : Nat) : Prop :=
  ∃ x : Nat, x < p ∧ (x * x) % p = a % p

/-- Constructive search for a square root of `a` modulo `p` below `k`. -/
def hasQuadResAux (p a : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => if (k * k) % p = a % p then true else hasQuadResAux p a k

theorem hasQuadResAux_true_iff (p a k : Nat) :
    hasQuadResAux p a k = true ↔ ∃ x : Nat, x < k ∧ (x * x) % p = a % p := by
  induction k with
  | zero =>
    simp [hasQuadResAux]
  | succ m ih =>
    unfold hasQuadResAux
    by_cases h : (m * m) % p = a % p
    · simp only [h, ↓reduceIte, true_iff]
      exact ⟨m, Nat.lt_succ_self m, h⟩
    · simp only [h, ↓reduceIte, ih]
      constructor
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, Nat.lt_succ_of_lt hx, heq⟩
      · rintro ⟨x, hx, heq⟩
        have hxm : x ≠ m := fun hEq => h (hEq ▸ heq)
        exact ⟨x, by omega, heq⟩

instance instDecidableIsQuadRes (p a : Nat) : Decidable (IsQuadRes p a) :=
  if h : hasQuadResAux p a p = true then
    isTrue ((hasQuadResAux_true_iff p a p).mp h)
  else
    isFalse (fun hqr => h ((hasQuadResAux_true_iff p a p).mpr hqr))

/-- **Euler's Criterion (Residue Case)**:
    If `p` is an odd prime, `¬(p ∣ a)`, and `a` is a quadratic residue mod `p`,
    then `a ^ ((p - 1) / 2) % p = 1`. -/
theorem euler_criterion_res (p a : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ (p ∣ a)) (hqr : IsQuadRes p a) :
    a ^ ((p - 1) / 2) % p = 1 := by
  rcases hqr with ⟨x, _, hx⟩
  have hndx : ¬ (p ∣ x) := by
    intro hdx
    apply hnd
    have hx2 : p ∣ x * x := Nat.dvd_trans hdx (Nat.dvd_mul_right x x)
    have hmod0 : (x * x) % p = 0 := Nat.mod_eq_zero_of_dvd hx2
    rw [hmod0] at hx
    exact Nat.dvd_of_mod_eq_zero hx.symm
  have hpow_mod : ∀ n u v : Nat, u % p = v % p → u ^ n % p = v ^ n % p := by
    intro n u v huv
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, huv, ← Nat.mul_mod]
  have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
  calc a ^ ((p - 1) / 2) % p
      = (x * x) ^ ((p - 1) / 2) % p := hpow_mod _ a (x * x) hx.symm
    _ = (x ^ 2) ^ ((p - 1) / 2) % p := by rw [Nat.pow_two]
    _ = x ^ (2 * ((p - 1) / 2)) % p := by rw [Nat.pow_mul]
    _ = x ^ (p - 1) % p := by rw [h2k]
    _ = 1 := fermat_little_theorem p x hp hndx

/-- **Euler's Criterion (Non-Residue Case)**:
    If `p` is an odd prime, `¬(p ∣ a)`, and `a` is NOT a quadratic residue mod `p`,
    then `a ^ ((p - 1) / 2) % p = p - 1`.
    Proved directly by pairing `{1, ..., p - 1}` via `x ↦ (a * x⁻¹) mod p` and
    invoking Wilson's Theorem. -/
theorem euler_criterion_nonres (p a : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ (p ∣ a)) (hnqr : ¬ IsQuadRes p a) :
    a ^ ((p - 1) / 2) % p = p - 1 := by
  have hp_pos : 0 < p := prime_pos hp
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hcop_a : Nat.gcd a p = 1 := prime_coprime_of_not_dvd hp hnd
  let L := listRangeFrom 1 (p - 1)
  let f : Nat → Nat := fun x => (a * modInv x p) % p
  have hndL : Nodup L := nodup_listRangeFrom 1 (p - 1)
  have hmem_iff : ∀ x, x ∈ L ↔ 1 ≤ x ∧ x ≤ p - 1 := by
    intro x
    rw [mem_listRangeFrom]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
  have hprod_a : ∀ x, x ∈ L → (x * f x) % p = a % p := by
    intro x hx
    have ⟨h1, hle⟩ := (hmem_iff x).mp hx
    have hcop_x : Nat.gcd x p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
    calc (x * ((a * modInv x p) % p)) % p
        = (x * (a * modInv x p)) % p := Nat.mul_mod_mod _ _ _
      _ = (a * (x * modInv x p)) % p := by rw [Nat.mul_left_comm]
      _ = (a * ((x * modInv x p) % p)) % p := (Nat.mul_mod_mod _ _ _).symm
      _ = (a * (1 % p)) % p := by rw [modInv_mul_mod hp_pos hcop_x]
      _ = (a * 1) % p := Nat.mul_mod_mod _ _ _
      _ = a % p := by rw [Nat.mul_one]
  have hclosed : ∀ x, x ∈ L → f x ∈ L := by
    intro x hx
    have hlt : f x < p := Nat.mod_lt _ hp_pos
    have hpos : 0 < f x := by
      by_cases h0 : f x = 0
      · exfalso
        have hpa := hprod_a x hx
        rw [h0, Nat.mul_zero, Nat.zero_mod] at hpa
        exact hnd (Nat.dvd_of_mod_eq_zero hpa.symm)
      · omega
    exact (hmem_iff (f x)).mpr ⟨by omega, by omega⟩
  have hinv : ∀ x, x ∈ L → f (f x) = x := by
    intro x hx
    have ⟨h1, hle⟩ := (hmem_iff x).mp hx
    have ⟨h1', hle'⟩ := (hmem_iff (f x)).mp (hclosed x hx)
    have hcop_fx : Nat.gcd (f x) p = 1 := prime_coprime_of_lt hp (by omega) (by omega)
    have h1eq : (f x * f (f x)) % p = a % p := hprod_a (f x) (hclosed x hx)
    have h2eq : (f x * x) % p = a % p := by rw [Nat.mul_comm]; exact hprod_a x hx
    have hcancel := mod_mul_cancel_left (a := f x) (x := f (f x)) (y := x) hp_pos hcop_fx
      (h1eq.trans h2eq.symm)
    have hffx_lt : f (f x) < p := Nat.mod_lt _ hp_pos
    rw [Nat.mod_eq_of_lt hffx_lt, Nat.mod_eq_of_lt (by omega : x < p)] at hcancel
    exact hcancel
  have hnofix : ∀ x, x ∈ L → f x ≠ x := by
    intro x hx hfix
    have ⟨_, hle⟩ := (hmem_iff x).mp hx
    have hsq := hprod_a x hx
    rw [hfix] at hsq
    exact hnqr ⟨x, by omega, hsq⟩
  have ⟨_, hLprod⟩ := involution_pairing_prod L f p a hndL hclosed hinv hnofix hprod_a
  rw [length_listRangeFrom, prodList_listRangeFrom_one] at hLprod
  rw [← hLprod]
  exact wilson_theorem_all_primes p hp

/-- **Euler's Criterion (Equivalence)**:
    For every odd prime `p` and `¬(p ∣ a)`, `a` is a quadratic residue mod `p`
    if and only if `a ^ ((p - 1) / 2) % p = 1`. -/
theorem euler_criterion_iff (p a : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ (p ∣ a)) :
    IsQuadRes p a ↔ a ^ ((p - 1) / 2) % p = 1 := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  constructor
  · exact euler_criterion_res p a hp hodd hnd
  · intro h1
    by_cases hqr : IsQuadRes p a
    · exact hqr
    · have hpm1 := euler_criterion_nonres p a hp hodd hnd hqr
      omega

end ArithmeticCombinatorics
