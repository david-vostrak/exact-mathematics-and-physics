/-
  SPDX-License-Identifier: Apache-2.0
  Copyright (c) 2026 David Vostřák

  ArithmeticCombinatorics/QuadraticReciprocity.lean
  Pillar 4: Universal Law of Quadratic Reciprocity (plus First and Second Supplements)
  for ALL distinct odd primes `p, q`, proved constructively via Gauss's Lemma and
  Eisenstein's Lattice-Point Rectangle Bijection — zero Mathlib, zero Classical.choice.
-/
import ArithmeticCombinatorics.Core
import ArithmeticCombinatorics.Wilson

namespace ArithmeticCombinatorics

/-! ### Computable Legendre Symbol & Power-Parity Helpers -/

/-- Computable Legendre symbol `(a / p) ∈ {-1, 0, 1}`. -/
def legendre (a p : Nat) : Int :=
  if a % p = 0 then 0
  else if IsQuadRes p a then 1
  else -1

theorem neg_one_pow_eq_of_mod_two {m n : Nat} (h : m % 2 = n % 2) :
    (-1 : Int) ^ m = (-1 : Int) ^ n := by
  have helper : ∀ k : Nat, (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
    intro k
    induction k with
    | zero => decide
    | succ t ih =>
      rw [Int.pow_succ, ih]
      by_cases ht : t % 2 = 0
      · have h1 : (t + 1) % 2 ≠ 0 := by omega
        simp [ht, h1]
      · have h0 : (t + 1) % 2 = 0 := by omega
        simp [ht, h0]
  rw [helper m, helper n, h]

theorem neg_one_pow_cases (k : Nat) : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Int.pow_succ]
    cases ih with
    | inl h1 => rw [h1]; exact Or.inr rfl
    | inr hm1 => rw [hm1]; exact Or.inl rfl

/-- If `x, y ∈ {1, -1}` and `x % p = y % p` for `p ≥ 3`, then `x = y`. -/
theorem eq_of_pm_one_emod_eq {x y : Int} {p : Nat} (hp : 3 ≤ p)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hmod : x % (p : Int) = y % (p : Int)) : x = y := by
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hm1mod : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
    have heq : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  cases hx with
  | inl hx1 =>
    cases hy with
    | inl hy1 => rw [hx1, hy1]
    | inr hym1 =>
      rw [hx1, hym1, h1mod, hm1mod] at hmod
      omega
  | inr hxm1 =>
    cases hy with
    | inl hy1 =>
      rw [hxm1, hy1, h1mod, hm1mod] at hmod
      omega
    | inr hym1 => rw [hxm1, hym1]

theorem legendre_cases {a p : Nat} (hnd : ¬ (p ∣ a)) :
    legendre a p = 1 ∨ legendre a p = -1 := by
  unfold legendre
  have hne0 : a % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  simp only [hne0, ↓reduceIte]
  by_cases hqr : IsQuadRes p a
  · simp [hqr]
  · simp [hqr]

theorem legendre_euler_emod {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    ((a ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) = legendre a p % (p : Int) := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  unfold legendre
  have hne0 : a % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  simp only [hne0, ↓reduceIte]
  have hcast : ((a ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) =
      (((a ^ ((p - 1) / 2) % p : Nat)) : Int) := by
    simp [Int.natCast_emod]
  rw [hcast]
  by_cases hqr : IsQuadRes p a
  · simp only [hqr, ↓reduceIte]
    rw [euler_criterion_res p a hp hodd hnd hqr]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · simp only [hqr, ↓reduceIte]
    rw [euler_criterion_nonres p a hp hodd hnd hqr]
    have hm1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
      have heq : (-1 : Int) = ((p : Int) - 1) + (p : Int) * (-1) := by omega
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm1]
    omega

/-! ### Constructive Gauss's Lemma -/

/-- Folded least-absolute residue of `a * j (mod p)` in `{1, ..., (p - 1)/2}`. -/
def gaussFold (a p j : Nat) : Nat :=
  let r := (a * j) % p
  if r > (p - 1) / 2 then p - r else r

/-- Gauss negative-residue counter: number of `j ∈ {1, ..., (p - 1)/2}` with `(a * j) % p > (p - 1)/2`. -/
def gaussCount (a p : Nat) : Nat :=
  sumRange ((p - 1) / 2) (fun i => if (a * (i + 1)) % p > (p - 1) / 2 then 1 else 0)

theorem gaussFold_bijection_aux {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    let h := (p - 1) / 2
    let L := listRangeFrom 1 h
    let M := L.map (gaussFold a p)
    Nodup M ∧ (∀ x, x ∈ M → x ∈ L) ∧ M.length = L.length := by
  have hp_pos : 0 < p := prime_pos hp
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hcop_a : Nat.gcd a p = 1 := prime_coprime_of_not_dvd hp hnd
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  let L := listRangeFrom 1 h
  let M := L.map (gaussFold a p)
  have hndL : Nodup L := nodup_listRangeFrom 1 h
  have hmemL : ∀ x, x ∈ L ↔ 1 ≤ x ∧ x ≤ h := by
    intro x; rw [mem_listRangeFrom]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
  have hrem_pos : ∀ j, 1 ≤ j → j ≤ h → 0 < (a * j) % p := by
    intro j hj1 hjh
    by_cases h0 : (a * j) % p = 0
    · exfalso
      cases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with
      | inl ha => exact hnd ha
      | inr hj => exact prime_not_dvd_of_pos_lt (by omega) (by omega) hj
    · omega
  refine ⟨?_, ?_, by simp⟩
  · -- Nodup M via injectivity of gaussFold on {1, ..., h}
    apply nodup_map_inj hndL
    intro i j hi hj heq
    have ⟨hi1, hih⟩ := (hmemL i).mp hi
    have ⟨hj1, hjh⟩ := (hmemL j).mp hj
    have hri_pos := hrem_pos i hi1 hih
    have hrj_pos := hrem_pos j hj1 hjh
    have hri_lt : (a * i) % p < p := Nat.mod_lt _ hp_pos
    have hrj_lt : (a * j) % p < p := Nat.mod_lt _ hp_pos
    unfold gaussFold at heq
    dsimp only at heq
    by_cases ci : (a * i) % p > (p - 1) / 2
    · by_cases cj : (a * j) % p > (p - 1) / 2
      · simp only [ci, cj, ↓reduceIte] at heq
        have hrmod : (a * i) % p = (a * j) % p := by omega
        have hcancel := mod_mul_cancel_left hp_pos hcop_a hrmod
        rw [Nat.mod_eq_of_lt (by omega : i < p), Nat.mod_eq_of_lt (by omega : j < p)] at hcancel
        exact hcancel
      · simp only [ci, cj, ↓reduceIte] at heq
        exfalso
        have hsum_mod : (a * (i + j)) % p = 0 := by
          rw [Nat.mul_add, Nat.add_mod]
          have hsum_p : (a * i) % p + (a * j) % p = p := by omega
          rw [hsum_p, Nat.mod_self]
        cases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hsum_mod) with
        | inl ha => exact hnd ha
        | inr hij => exact prime_not_dvd_of_pos_lt (by omega) (by omega) hij
    · by_cases cj : (a * j) % p > (p - 1) / 2
      · simp only [ci, cj, ↓reduceIte] at heq
        exfalso
        have hsum_mod : (a * (i + j)) % p = 0 := by
          rw [Nat.mul_add, Nat.add_mod]
          have hsum_p : (a * i) % p + (a * j) % p = p := by omega
          rw [hsum_p, Nat.mod_self]
        cases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hsum_mod) with
        | inl ha => exact hnd ha
        | inr hij => exact prime_not_dvd_of_pos_lt (by omega) (by omega) hij
      · simp only [ci, cj, ↓reduceIte] at heq
        have hcancel := mod_mul_cancel_left hp_pos hcop_a heq
        rw [Nat.mod_eq_of_lt (by omega : i < p), Nat.mod_eq_of_lt (by omega : j < p)] at hcancel
        exact hcancel
  · -- ∀ x ∈ M, x ∈ L
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have ⟨hj1, hjh⟩ := (hmemL j).mp hj
    have hr_pos := hrem_pos j hj1 hjh
    have hr_lt : (a * j) % p < p := Nat.mod_lt _ hp_pos
    unfold gaussFold
    dsimp only
    by_cases cj : (a * j) % p > (p - 1) / 2
    · simp only [cj, ↓reduceIte]
      exact (hmemL _).mpr ⟨by omega, by omega⟩
    · simp only [cj, ↓reduceIte]
      exact (hmemL _).mpr ⟨by omega, by omega⟩

theorem gaussFold_prod_eq_fact {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    prodRange ((p - 1) / 2) (fun i => gaussFold a p (i + 1)) = fact ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have ⟨hndM, hsub, hlen⟩ := gaussFold_bijection_aux hp hodd hnd
  have hprod := nodup_same_length_prod hndM (nodup_listRangeFrom 1 h) hsub hlen
  rw [prodList_listRangeFrom_one] at hprod
  have hM : prodList ((listRangeFrom 1 h).map (gaussFold a p)) =
      prodRange h (fun i => gaussFold a p (i + 1)) := by
    simp only [listRangeFrom, List.map_map]
    rw [prodList_map_range]
    exact prodRange_congr (fun i _ => by
      show gaussFold a p (1 + i) = gaussFold a p (i + 1)
      rw [Nat.add_comm])
  rw [← hM, hprod]

theorem gaussFold_sum_eq_sum {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    sumRange ((p - 1) / 2) (fun i => gaussFold a p (i + 1)) =
    sumRange ((p - 1) / 2) (fun i => i + 1) := by
  let h := (p - 1) / 2
  have ⟨hndM, hsub, hlen⟩ := gaussFold_bijection_aux hp hodd hnd
  have hsum := nodup_same_length_sum hndM (nodup_listRangeFrom 1 h) hsub hlen
  have hM : sumList ((listRangeFrom 1 h).map (gaussFold a p)) =
      sumRange h (fun i => gaussFold a p (i + 1)) := by
    simp only [listRangeFrom, List.map_map]
    rw [sumList_map_range]
    exact sumRange_congr (fun i _ => by
      show gaussFold a p (1 + i) = gaussFold a p (i + 1)
      rw [Nat.add_comm])
  have hL : sumList (listRangeFrom 1 h) = sumRange h (fun i => i + 1) := by
    simp only [listRangeFrom]
    rw [sumList_map_range]
    exact sumRange_congr (fun i _ => Nat.add_comm 1 i)
  rw [← hM, ← hL, hsum]

/-- Partial product congruence for Gauss's Lemma. -/
theorem gauss_prod_partial_emod (p a t : Nat) (hp_pos : 0 < p) :
    ((prodRange t (fun i => (a * (i + 1)) % p) : Nat) : Int) % (p : Int) =
    ((-1 : Int) ^ (sumRange t (fun i => if (a * (i + 1)) % p > (p - 1) / 2 then 1 else 0)) *
     ((prodRange t (fun i => gaussFold a p (i + 1)) : Nat) : Int)) % (p : Int) := by
  induction t with
  | zero =>
    simp [prodRange, sumRange]
  | succ k ih =>
    unfold prodRange sumRange
    dsimp only
    have hstep : (((a * (k + 1)) % p : Nat) : Int) % (p : Int) =
        ((-1 : Int) ^ (if (a * (k + 1)) % p > (p - 1) / 2 then 1 else 0) *
         ((gaussFold a p (k + 1) : Nat) : Int)) % (p : Int) := by
      unfold gaussFold
      dsimp only
      have hr_lt : (a * (k + 1)) % p < p := Nat.mod_lt _ hp_pos
      by_cases c : (a * (k + 1)) % p > (p - 1) / 2
      · simp only [c, ↓reduceIte]
        have heq : (((a * (k + 1)) % p : Nat) : Int) =
            (-1 : Int) ^ 1 * ((p - (a * (k + 1)) % p : Nat) : Int) + (p : Int) * 1 := by
          have hp1 : (-1 : Int) ^ 1 = -1 := rfl
          rw [hp1]; omega
        rw [heq, Int.add_mul_emod_self_left]
      · simp only [c, ↓reduceIte]
        have hp0 : (-1 : Int) ^ 0 = 1 := rfl
        rw [hp0, Int.one_mul]
    calc (((prodRange k (fun i => (a * (i + 1)) % p) * ((a * (k + 1)) % p) : Nat)) : Int) % (p : Int)
        = ((((prodRange k (fun i => (a * (i + 1)) % p) : Nat) : Int) % (p : Int)) *
           ((((a * (k + 1)) % p : Nat) : Int) % (p : Int))) % (p : Int) := by
             simp only [Int.natCast_mul]; exact Int.mul_emod _ _ _
      _ = ((((-1 : Int) ^ (sumRange k (fun i => if (a * (i + 1)) % p > (p - 1) / 2 then 1 else 0)) *
            ((prodRange k (fun i => gaussFold a p (i + 1)) : Nat) : Int)) % (p : Int)) *
           (((-1 : Int) ^ (if (a * (k + 1)) % p > (p - 1) / 2 then 1 else 0) *
            ((gaussFold a p (k + 1) : Nat) : Int)) % (p : Int))) % (p : Int) := by
             rw [ih, hstep]
      _ = (((-1 : Int) ^ (sumRange k (fun i => if (a * (i + 1)) % p > (p - 1) / 2 then 1 else 0)) *
            ((prodRange k (fun i => gaussFold a p (i + 1)) : Nat) : Int)) *
           ((-1 : Int) ^ (if (a * (k + 1)) % p > (p - 1) / 2 then 1 else 0) *
            ((gaussFold a p (k + 1) : Nat) : Int))) % (p : Int) :=
             (Int.mul_emod _ _ _).symm
      _ = ((-1 : Int) ^ (sumRange k (fun i => if (a * (i + 1)) % p > (p - 1) / 2 then 1 else 0) +
            (if (a * (k + 1)) % p > (p - 1) / 2 then 1 else 0)) *
           (((prodRange k (fun i => gaussFold a p (i + 1)) * gaussFold a p (k + 1) : Nat)) : Int)) % (p : Int) := by
             congr 1
             rw [Int.pow_add, Int.natCast_mul]
             rw [Int.mul_assoc,
                 Int.mul_left_comm ((prodRange k (fun i => gaussFold a p (i + 1)) : Nat) : Int)
                   ((-1 : Int) ^ (if (a * (k + 1)) % p > (p - 1) / 2 then 1 else 0)),
                 ← Int.mul_assoc]

/-- **THEOREM 4A — Constructive Gauss's Lemma**:
    For every odd prime `p` and `¬(p ∣ a)`,
    `legendre a p = (-1) ^ (gaussCount a p)`. -/
theorem gauss_lemma (p a : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    legendre a p = (-1 : Int) ^ (gaussCount a p) := by
  have hp_pos : 0 < p := prime_pos hp
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  let h := (p - 1) / 2
  have hpart := gauss_prod_partial_emod p a h hp_pos
  rw [gaussFold_prod_eq_fact hp hodd hnd] at hpart
  have hlhs_nat : prodRange h (fun i => (a * (i + 1)) % p) % p = (a ^ h * fact h) % p := by
    calc prodRange h (fun i => (a * (i + 1)) % p) % p
        = prodRange h (fun i => a * (i + 1)) % p :=
            prodRange_mod h p _ _ (fun i _ => Nat.mod_mod _ _)
      _ = (prodRange h (fun _ => a) * prodRange h (fun i => i + 1)) % p := by
            rw [prodRange_mul]
      _ = (a ^ h * fact h) % p := by
            rw [prodRange_const, prodRange_succ_eq_fact]
  have hlhs_int : ((prodRange h (fun i => (a * (i + 1)) % p) : Nat) : Int) % (p : Int) =
      (((a ^ h : Nat) : Int) * ((fact h : Nat) : Int)) % (p : Int) := by
    have h1 : ((prodRange h (fun i => (a * (i + 1)) % p) : Nat) : Int) % (p : Int) =
        (((prodRange h (fun i => (a * (i + 1)) % p) % p : Nat)) : Int) := by
      simp [Int.natCast_emod]
    have h2 : (((a ^ h : Nat) : Int) * ((fact h : Nat) : Int)) % (p : Int) =
        ((((a ^ h * fact h) % p : Nat)) : Int) := by
      simp [Int.natCast_emod, Int.natCast_mul]
    rw [h1, h2, hlhs_nat]
  rw [hlhs_int] at hpart
  -- Cancel fact h modulo p using modInv (fact h) p
  have hcop_fact : Nat.gcd (fact h) p = 1 :=
    prime_coprime_of_not_dvd hp (prime_not_dvd_fact hp (by omega))
  have hinv_nat : (fact h * modInv (fact h) p) % p = 1 := by
    rw [modInv_mul_mod hp_pos hcop_fact, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hinv_int : (((fact h : Nat) : Int) * ((modInv (fact h) p : Nat) : Int)) % (p : Int) = 1 := by
    have : (((fact h : Nat) : Int) * ((modInv (fact h) p : Nat) : Int)) % (p : Int) =
        ((((fact h * modInv (fact h) p) % p : Nat)) : Int) := by
      simp [Int.natCast_emod, Int.natCast_mul]
    rw [this, hinv_nat]; rfl
  let invF : Int := (modInv (fact h) p : Nat)
  have hcancel_int : ((a ^ h : Nat) : Int) % (p : Int) = ((-1 : Int) ^ (gaussCount a p)) % (p : Int) := by
    calc ((a ^ h : Nat) : Int) % (p : Int)
        = (((a ^ h : Nat) : Int) * 1) % (p : Int) := by rw [Int.mul_one]
      _ = ((((a ^ h : Nat) : Int) % (p : Int)) *
           ((((fact h : Nat) : Int) * invF) % (p : Int))) % (p : Int) := by
             rw [hinv_int, Int.mul_one, Int.mul_one, Int.emod_emod]
      _ = (((a ^ h : Nat) : Int) * (((fact h : Nat) : Int) * invF)) % (p : Int) :=
             (Int.mul_emod _ _ _).symm
      _ = ((((a ^ h : Nat) : Int) * ((fact h : Nat) : Int)) * invF) % (p : Int) := by
             rw [Int.mul_assoc]
      _ = (((((a ^ h : Nat) : Int) * ((fact h : Nat) : Int)) % (p : Int)) * (invF % (p : Int))) % (p : Int) :=
             Int.mul_emod _ _ _
      _ = ((((-1 : Int) ^ (gaussCount a p) * ((fact h : Nat) : Int)) % (p : Int)) * (invF % (p : Int))) % (p : Int) := by
             rw [hpart]; rfl
      _ = (((-1 : Int) ^ (gaussCount a p) * ((fact h : Nat) : Int)) * invF) % (p : Int) :=
             (Int.mul_emod _ _ _).symm
      _ = ((-1 : Int) ^ (gaussCount a p) * (((fact h : Nat) : Int) * invF)) % (p : Int) := by
             rw [Int.mul_assoc]
      _ = ((((-1 : Int) ^ (gaussCount a p)) % (p : Int)) *
           ((((fact h : Nat) : Int) * invF) % (p : Int))) % (p : Int) :=
             Int.mul_emod _ _ _
      _ = ((-1 : Int) ^ (gaussCount a p)) % (p : Int) := by
             rw [hinv_int, Int.mul_one, Int.emod_emod]
  have heuler := legendre_euler_emod hp hodd hnd
  have hmod_eq : legendre a p % (p : Int) = ((-1 : Int) ^ (gaussCount a p)) % (p : Int) :=
    heuler.symm.trans hcancel_int
  exact eq_of_pm_one_emod_eq hp3 (legendre_cases hnd) (neg_one_pow_cases _) hmod_eq

/-! ### Eisenstein's Parity Lemma & Lattice-Point Rectangle Bijection -/

/-- Eisenstein lattice-point sum `∑_{j=1}^{(p-1)/2} ⌊j * q / p⌋`. -/
def eisensteinSum (q p : Nat) : Nat :=
  sumRange ((p - 1) / 2) (fun i => ((i + 1) * q) / p)

/-- **THEOREM 4B — Eisenstein's Parity Lemma**:
    For odd prime `p` and odd `q` with `¬(p ∣ q)`,
    `gaussCount q p % 2 = eisensteinSum q p % 2`. -/
theorem eisenstein_parity_lemma (p q : Nat) (hp : IsPrime p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1) (hnd : ¬ (p ∣ q)) :
    gaussCount q p % 2 = eisensteinSum q p % 2 := by
  have hp_pos : 0 < p := prime_pos hp
  let h := (p - 1) / 2
  let S := sumRange h (fun i => i + 1)
  let R := sumRange h (fun i => (q * (i + 1)) % p)
  let C := sumRange h (fun i => if (q * (i + 1)) % p > h then p - (q * (i + 1)) % p else 0)
  -- Equation 1: q * S = p * eisensteinSum q p + R
  have heq1 : q * S = p * eisensteinSum q p + R := by
    dsimp only [S, R, eisensteinSum]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro i _
    have hdiv := Nat.div_add_mod (q * (i + 1)) p
    rw [Nat.mul_comm (i + 1) q]
    exact hdiv.symm
  -- Equation 2: R + 2 * C = sumRange h (gaussFold q p (i + 1)) + gaussCount q p * p
  have heq2 : R + 2 * C = S + gaussCount q p * p := by
    dsimp only [S]
    rw [← gaussFold_sum_eq_sum hp hodd_p hnd]
    dsimp only [R, C, gaussCount]
    rw [← sumRange_mul_left, ← sumRange_mul_right, ← sumRange_add, ← sumRange_add]
    apply sumRange_congr
    intro i _
    unfold gaussFold
    dsimp only [h]
    have hr_lt : (q * (i + 1)) % p < p := Nat.mod_lt _ hp_pos
    by_cases c : (q * (i + 1)) % p > (p - 1) / 2
    · simp only [c, ↓reduceIte]
      omega
    · simp only [c, ↓reduceIte]
      omega
  -- Combine Equations 1 & 2 in pure Nat:
  -- q * S + 2 * C = p * eisensteinSum q p + S + gaussCount q p * p
  have hcomb : q * S + 2 * C = p * eisensteinSum q p + S + gaussCount q p * p := by
    omega
  -- Reduce both sides modulo 2 using p % 2 = 1 and q % 2 = 1
  have hmod2 : (q * S + 2 * C) % 2 = (p * eisensteinSum q p + S + gaussCount q p * p) % 2 :=
    congrArg (· % 2) hcomb
  have hlhs2 : (q * S + 2 * C) % 2 = S % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hodd_q, Nat.one_mul, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  have hrhs2 : (p * eisensteinSum q p + S + gaussCount q p * p) % 2 =
      (eisensteinSum q p + S + gaussCount q p) % 2 := by
    have hpE : (p * eisensteinSum q p) % 2 = eisensteinSum q p % 2 := by
      rw [Nat.mul_mod, hodd_p, Nat.one_mul, Nat.mod_mod]
    have hμp : (gaussCount q p * p) % 2 = gaussCount q p % 2 := by
      rw [Nat.mul_mod, hodd_p, Nat.mul_one, Nat.mod_mod]
    have h1 : (p * eisensteinSum q p + S) % 2 = (eisensteinSum q p + S) % 2 := by
      rw [Nat.add_mod, hpE, ← Nat.add_mod]
    rw [Nat.add_mod, h1, hμp, ← Nat.add_mod]
  rw [hlhs2, hrhs2] at hmod2
  omega

/-- Swap order of finite double summation `∑_{i<m} ∑_{j<n} F i j`. -/
theorem sumRange_swap (m n : Nat) (F : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => F i j)) =
    sumRange n (fun j => sumRange m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    have h0 := sumRange_const n 0
    rw [Nat.mul_zero] at h0
    exact h0.symm
  | succ k ih =>
    show sumRange k (fun i => sumRange n (fun j => F i j)) + sumRange n (fun j => F k j) =
      sumRange n (fun j => sumRange k (fun i => F i j) + F k j)
    rw [ih, ← sumRange_add]

/-- Count of `t < N` such that `t + 1 ≤ K` (when `K ≤ N`) equals `K`. -/
theorem sumRange_indicator_le (N K : Nat) (hKN : K ≤ N) :
    sumRange N (fun t => if t + 1 ≤ K then 1 else 0) = K := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst this; rfl
  | succ m ih =>
    unfold sumRange
    dsimp only
    by_cases hKm : K ≤ m
    · have hnot : ¬ (m + 1 ≤ K) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih hKm
    · have hKeq : K = m + 1 := by omega
      subst hKeq
      have hle : m + 1 ≤ m + 1 := Nat.le_refl _
      simp only [hle, ↓reduceIte]
      have hprev : sumRange m (fun t => if t + 1 ≤ m + 1 then 1 else 0) = m := by
        have hc := sumRange_congr (n := m)
          (f := fun t => if t + 1 ≤ m + 1 then 1 else 0)
          (g := fun _ => 1)
          (fun t ht => by
            have : t + 1 ≤ m + 1 := by omega
            simp [this])
        rw [hc, sumRange_const, Nat.mul_one]
      rw [hprev]

/-- Helper: row-wise lattice point count below the diagonal `k * p < j * q`. -/
theorem eisenstein_row_count (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hne : p ≠ q) :
    sumRange ((p - 1) / 2) (fun i => sumRange ((q - 1) / 2) (fun t =>
      if (t + 1) * p < (i + 1) * q then 1 else 0)) = eisensteinSum q p := by
  have hp_pos : 0 < p := prime_pos hp
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  have hq3 : 3 ≤ q := prime_ge_three_of_odd hq hodd_q
  let hp2 := (p - 1) / 2
  let hq2 := (q - 1) / 2
  have hp_nd_q : ¬ (p ∣ q) := by
    intro hd
    cases hq.2 p hd with
    | inl h1 => exact prime_ne_one hp h1
    | inr hpeq => exact hne hpeq
  unfold eisensteinSum
  apply sumRange_congr
  intro i hi
  have hdiv_le : ((i + 1) * q) / p ≤ hq2 := by
    have h1 : 2 * (i + 1) ≤ p - 1 := by omega
    have h2 : 2 * ((i + 1) * q) ≤ (p - 1) * q := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right q h1
    have h3 : (p - 1) * q + q = p * q := by
      calc (p - 1) * q + q
          = (p - 1) * q + 1 * q := by rw [Nat.one_mul]
        _ = ((p - 1) + 1) * q := (Nat.add_mul _ _ _).symm
        _ = p * q := by
              have hp1 : p - 1 + 1 = p := by omega
              rw [hp1]
    have h4 : 2 * (((i + 1) * q) / p) * p ≤ 2 * ((i + 1) * q) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self ((i + 1) * q) p)
    have h5 : 2 * (((i + 1) * q) / p) * p < p * q := by omega
    rw [Nat.mul_comm p q] at h5
    have h6 : 2 * (((i + 1) * q) / p) < q := by
      cases Nat.lt_or_ge (2 * (((i + 1) * q) / p)) q with
      | inl hlt => exact hlt
      | inr hge =>
        have hmul : q * p ≤ 2 * (((i + 1) * q) / p) * p := Nat.mul_le_mul_right p hge
        omega
    omega
  have hnd_iq : ¬ (p ∣ (i + 1) * q) := by
    intro hd
    cases prime_dvd_mul hp hd with
    | inl h1 => exact prime_not_dvd_of_pos_lt (by omega) (by omega) h1
    | inr h2 => exact hp_nd_q h2
  have hmod_pos : 0 < ((i + 1) * q) % p := by
    by_cases h0 : ((i + 1) * q) % p = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnd_iq
    · omega
  have hiff : ∀ t, t < hq2 → ((t + 1) * p < (i + 1) * q ↔ t + 1 ≤ ((i + 1) * q) / p) := by
    intro t _
    have hdm := Nat.div_add_mod ((i + 1) * q) p
    rw [Nat.mul_comm p] at hdm
    constructor
    · intro hlt
      apply Nat.le_of_not_lt
      intro hgt
      have hge : (((i + 1) * q) / p + 1) * p ≤ (t + 1) * p :=
        Nat.mul_le_mul_right p (Nat.succ_le_of_lt hgt)
      rw [Nat.add_mul, Nat.one_mul] at hge
      have hmlt : ((i + 1) * q) % p < p := Nat.mod_lt _ hp_pos
      omega
    · intro hle
      have hmul : (t + 1) * p ≤ (((i + 1) * q) / p) * p := Nat.mul_le_mul_right p hle
      omega
  have hcongr : sumRange hq2 (fun t => if (t + 1) * p < (i + 1) * q then 1 else 0) =
      sumRange hq2 (fun t => if t + 1 ≤ ((i + 1) * q) / p then 1 else 0) := by
    apply sumRange_congr
    intro t ht
    have heqv := hiff t ht
    by_cases c : t + 1 ≤ ((i + 1) * q) / p
    · have c' : (t + 1) * p < (i + 1) * q := heqv.mpr c
      simp [c, c']
    · have c' : ¬ ((t + 1) * p < (i + 1) * q) := fun h => c (heqv.mp h)
      simp [c, c']
  rw [hcongr, sumRange_indicator_le hq2 _ hdiv_le]

/-- **THEOREM 4C — Eisenstein's Lattice-Point Rectangle Identity**:
    For all distinct odd primes `p, q`,
    `eisensteinSum q p + eisensteinSum p q = ((p - 1) / 2) * ((q - 1) / 2)`. -/
theorem eisenstein_lattice_sum (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hne : p ≠ q) :
    eisensteinSum q p + eisensteinSum p q = ((p - 1) / 2) * ((q - 1) / 2) := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  have hq3 : 3 ≤ q := prime_ge_three_of_odd hq hodd_q
  let hp2 := (p - 1) / 2
  let hq2 := (q - 1) / 2
  have hp_nd_q : ¬ (p ∣ q) := by
    intro hd
    cases hq.2 p hd with
    | inl h1 => exact prime_ne_one hp h1
    | inr hpeq => exact hne hpeq
  have hno_diag : ∀ j k, 1 ≤ j → j ≤ hp2 → 1 ≤ k → k ≤ hq2 → j * q ≠ k * p := by
    intro j k hj1 hjh hk1 hkh heq
    have hdvd : p ∣ j * q := ⟨k, by rw [heq, Nat.mul_comm]⟩
    cases prime_dvd_mul hp hdvd with
    | inl hpj => exact prime_not_dvd_of_pos_lt (by omega) (by omega) hpj
    | inr hpq => exact hp_nd_q hpq
  have hrow := eisenstein_row_count p q hp hq hodd_p hodd_q hne
  have hcol := eisenstein_row_count q p hq hp hodd_q hodd_p hne.symm
  rw [← hrow, ← hcol]
  rw [sumRange_swap hq2 hp2 (fun t i => if (i + 1) * q < (t + 1) * p then 1 else 0)]
  rw [← sumRange_add]
  have hinner : sumRange hp2 (fun i =>
      sumRange hq2 (fun t => if (t + 1) * p < (i + 1) * q then 1 else 0) +
      sumRange hq2 (fun t => if (i + 1) * q < (t + 1) * p then 1 else 0)) =
      sumRange hp2 (fun _ => hq2) := by
    apply sumRange_congr
    intro i hi
    rw [← sumRange_add]
    have hones : sumRange hq2 (fun t =>
        (if (t + 1) * p < (i + 1) * q then 1 else 0) +
        (if (i + 1) * q < (t + 1) * p then 1 else 0)) = sumRange hq2 (fun _ => 1) := by
      apply sumRange_congr
      intro t ht
      have hne_pt := hno_diag (i + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
      cases Nat.lt_or_gt_of_ne hne_pt with
      | inl hgt =>
        have hnot : ¬ ((t + 1) * p < (i + 1) * q) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        simp [hgt, hnot]
      | inr hlt =>
        have hnot : ¬ ((i + 1) * q < (t + 1) * p) := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        simp [hlt, hnot]
    rw [hones, sumRange_const, Nat.mul_one]
  rw [hinner, sumRange_const]

/-! ### Pillar 4: Universal Law of Quadratic Reciprocity & Supplements -/

/-- **THEOREM 4D — Universal Law of Quadratic Reciprocity (Gauss-Eisenstein)**:
    For ALL distinct odd primes `p, q`,
    `legendre p q * legendre q p = (-1) ^ (((p - 1) / 2) * ((q - 1) / 2))`. -/
theorem quadratic_reciprocity_eisenstein (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hne : p ≠ q) :
    legendre p q * legendre q p = (-1 : Int) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  have hp_nd_q : ¬ (p ∣ q) := by
    intro hd
    cases hq.2 p hd with
    | inl h1 => exact prime_ne_one hp h1
    | inr hpeq => exact hne hpeq
  have hq_nd_p : ¬ (q ∣ p) := by
    intro hd
    cases hp.2 q hd with
    | inl h1 => exact prime_ne_one hq h1
    | inr hqeq => exact hne hqeq.symm
  rw [gauss_lemma q p hq hodd_q hq_nd_p, gauss_lemma p q hp hodd_p hp_nd_q]
  rw [← Int.pow_add]
  have hpar1 : gaussCount p q % 2 = eisensteinSum p q % 2 :=
    eisenstein_parity_lemma q p hq hodd_q hodd_p hq_nd_p
  have hpar2 : gaussCount q p % 2 = eisensteinSum q p % 2 :=
    eisenstein_parity_lemma p q hp hodd_p hodd_q hp_nd_q
  have hsum_par : (gaussCount p q + gaussCount q p) % 2 =
      (((p - 1) / 2) * ((q - 1) / 2)) % 2 := by
    rw [← eisenstein_lattice_sum p q hp hq hodd_p hodd_q hne]
    rw [Nat.add_mod, hpar1, hpar2, Nat.add_comm (eisensteinSum p q % 2), ← Nat.add_mod]
  exact neg_one_pow_eq_of_mod_two hsum_par

/-- **First Supplement to Quadratic Reciprocity**:
    For every odd prime `p`, `(-1 / p) = (-1) ^ ((p - 1) / 2)`. -/
theorem first_supplement_qr (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    legendre (p - 1) p = (-1 : Int) ^ ((p - 1) / 2) := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hnd : ¬ (p ∣ p - 1) := prime_not_dvd_of_pos_lt (by omega) (by omega)
  have heuler := legendre_euler_emod hp hodd hnd
  have hpow_int : (((p - 1) ^ ((p - 1) / 2) : Nat) : Int) % (p : Int) =
      ((-1 : Int) ^ ((p - 1) / 2)) % (p : Int) := by
    have hstep : ∀ k : Nat, (((p - 1) ^ k : Nat) : Int) % (p : Int) = ((-1 : Int) ^ k) % (p : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        have hpm1 : ((p - 1 : Nat) : Int) % (p : Int) = (-1 : Int) % (p : Int) := by
          have heq : ((p - 1 : Nat) : Int) = (-1 : Int) + (p : Int) * 1 := by omega
          rw [heq, Int.add_mul_emod_self_left]
        rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, Int.mul_emod, ih, hpm1, ← Int.mul_emod]
    exact hstep ((p - 1) / 2)
  exact eq_of_pm_one_emod_eq hp3 (legendre_cases hnd) (neg_one_pow_cases _)
    (heuler.symm.trans hpow_int)

/-- **Second Supplement to Quadratic Reciprocity**:
    For every odd prime `p`, `(2 / p) = (-1) ^ ((p^2 - 1) / 8)`. -/
theorem second_supplement_qr (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    legendre 2 p = (-1 : Int) ^ ((p * p - 1) / 8) := by
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hnd : ¬ (p ∣ 2) := prime_not_dvd_of_pos_lt (by omega) (by omega)
  rw [gauss_lemma p 2 hp hodd hnd]
  let h := (p - 1) / 2
  let k := (p - 1) / 4
  -- For 1 ≤ j ≤ h, 2*j < p so (2*j) % p = 2*j; thus (2*j) % p > h ↔ j > k
  have hgc : gaussCount 2 p = h - k := by
    unfold gaussCount
    have hsplit : sumRange h (fun i => if (2 * (i + 1)) % p > h then 1 else 0) +
        sumRange h (fun i => if i + 1 ≤ k then 1 else 0) = h := by
      rw [← sumRange_add]
      have hones : sumRange h (fun i =>
          (if (2 * (i + 1)) % p > h then 1 else 0) + (if i + 1 ≤ k then 1 else 0)) =
          sumRange h (fun _ => 1) := by
        apply sumRange_congr
        intro i hi
        have hmod : (2 * (i + 1)) % p = 2 * (i + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        by_cases c : i + 1 ≤ k
        · have c' : ¬ (2 * (i + 1) > h) := by omega
          simp [c, c']
        · have c' : 2 * (i + 1) > h := by omega
          simp [c, c']
      rw [hones, sumRange_const, Nat.mul_one]
    have hle_cnt : sumRange h (fun i => if i + 1 ≤ k then 1 else 0) = k :=
      sumRange_indicator_le h k (by omega)
    rw [hle_cnt] at hsplit
    change sumRange h (fun i => if (2 * (i + 1)) % p > h then 1 else 0) = h - k
    omega
  rw [hgc]
  -- Compare parity of (h - k) and (p * p - 1) / 8 via p = 8 * q + r, r ∈ {1, 3, 5, 7}
  have hpar : (h - k) % 2 = ((p * p - 1) / 8) % 2 := by
    let q := p / 8
    let r := p % 8
    have hp_eq : p = 8 * q + r := by
      have := Nat.div_add_mod p 8
      omega
    have hp2_eq : p * p = 8 * (8 * q * q + 2 * q * r) + r * r := by
      rw [hp_eq, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have e1 : 8 * q * (8 * q) = 8 * (8 * q * q) := by
        rw [Nat.mul_assoc 8 q, Nat.mul_left_comm q 8 q, ← Nat.mul_assoc 8 q q]
      have e2 : r * (8 * q) + 8 * q * r = 8 * (2 * q * r) := by
        rw [Nat.mul_comm r (8 * q), ← Nat.two_mul]
        calc 2 * (8 * q * r)
            = 2 * (8 * (q * r)) := by rw [Nat.mul_assoc]
          _ = 8 * (2 * (q * r)) := Nat.mul_left_comm 2 8 (q * r)
          _ = 8 * (2 * q * r) := by rw [← Nat.mul_assoc 2 q r]
      rw [e1, ← Nat.add_assoc (8 * (8 * q * q) + r * (8 * q)),
          Nat.add_assoc (8 * (8 * q * q)) (r * (8 * q)) (8 * q * r),
          e2, ← Nat.mul_add]
    have hr1 : 1 ≤ r * r := by
      have hrpos : 1 ≤ r := by omega
      exact Nat.mul_pos hrpos hrpos
    have hdiv8 : (p * p - 1) / 8 = 2 * (4 * q * q + q * r) + (r * r - 1) / 8 := by
      have h1 : p * p - 1 = 8 * (8 * q * q + 2 * q * r) + (r * r - 1) := by omega
      rw [h1, Nat.mul_add_div (by decide : 0 < 8)]
      have h2 : 8 * q * q + 2 * q * r = 2 * (4 * q * q + q * r) := by
        rw [Nat.mul_add]
        have ha : 8 * q * q = 2 * (4 * q * q) := by
          calc 8 * q * q = (2 * 4) * q * q := rfl
            _ = 2 * (4 * q) * q := by rw [Nat.mul_assoc 2 4 q]
            _ = 2 * (4 * q * q) := Nat.mul_assoc 2 (4 * q) q
        have hb : 2 * q * r = 2 * (q * r) := Nat.mul_assoc 2 q r
        rw [ha, hb]
      rw [h2]
    rw [hdiv8, Nat.mul_add_mod]
    by_cases hr1eq : r = 1
    · have : h - k = 2 * q := by omega
      rw [this, hr1eq]; omega
    · by_cases hr3eq : r = 3
      · have : h - k = 2 * q + 1 := by omega
        rw [this, hr3eq]; omega
      · by_cases hr5eq : r = 5
        · have : h - k = 2 * q + 1 := by omega
          rw [this, hr5eq]; omega
        · have hr7eq : r = 7 := by omega
          have : h - k = 2 * q + 2 := by omega
          rw [this, hr7eq]; omega
  exact neg_one_pow_eq_of_mod_two hpar

end ArithmeticCombinatorics
