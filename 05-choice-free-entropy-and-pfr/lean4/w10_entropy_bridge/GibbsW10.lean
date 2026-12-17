-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import AmGmW10

/-!
# Module 5 (`GibbsW10.lean`):
# Exact Finite Gibbs Inequality for `flog M` (Lemma `L8`)

Proves the **ZERO-DEFECT** finite Gibbs inequality for `flog M` at EVERY resolution `M ≥ 1`:
If positive rational terms `(n_i / d_i)` with nonnegative integer weights `a_i` satisfy
`(∑ a_i · (n_i / d_i)) ≤ ∑ a_i` (exact cleared-denominator mean `≤ 1`), then
`∑ a_i · flog M n_i d_i ≤ 0` with **EXACT ZERO DEFECT**!

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO external dependencies
- ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `sorry`, ZERO `native_decide`
-/

namespace GibbsW10

open FlogW10
open AmGmW10

/-! ## 1. Pure `Int` and `Nat` List Summation Helpers -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumInt_nil : sumInt [] = 0 := rfl
theorem sumInt_cons (x : Int) (xs : List Int) : sumInt (x :: xs) = x + sumInt xs := rfl

theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons x rest ih => simp [sumInt, ih, Int.add_assoc]

theorem sumInt_map_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun a => f a + g a)) = sumInt (xs.map f) + sumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    calc (f a + g a) + (sumInt (rest.map f) + sumInt (rest.map g))
        = f a + (g a + (sumInt (rest.map f) + sumInt (rest.map g))) := Int.add_assoc _ _ _
      _ = f a + ((g a + sumInt (rest.map f)) + sumInt (rest.map g)) := by rw [Int.add_assoc (g a)]
      _ = f a + ((sumInt (rest.map f) + g a) + sumInt (rest.map g)) := by rw [Int.add_comm (g a)]
      _ = f a + (sumInt (rest.map f) + (g a + sumInt (rest.map g))) := by rw [Int.add_assoc (sumInt (rest.map f))]
      _ = (f a + sumInt (rest.map f)) + (g a + sumInt (rest.map g)) := (Int.add_assoc _ _ _).symm

theorem sumInt_map_neg {α : Type} (xs : List α) (f : α → Int) :
    sumInt (xs.map (fun a => -(f a))) = -(sumInt (xs.map f)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    rw [Int.neg_add]

theorem sumInt_map_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun a => f a - g a)) = sumInt (xs.map f) - sumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    calc (f a + -g a) + (sumInt (rest.map f) + -sumInt (rest.map g))
        = f a + (-g a + (sumInt (rest.map f) + -sumInt (rest.map g))) := Int.add_assoc _ _ _
      _ = f a + ((-g a + sumInt (rest.map f)) + -sumInt (rest.map g)) := by rw [Int.add_assoc (-g a)]
      _ = f a + ((sumInt (rest.map f) + -g a) + -sumInt (rest.map g)) := by rw [Int.add_comm (-g a)]
      _ = f a + (sumInt (rest.map f) + (-g a + -sumInt (rest.map g))) := by rw [Int.add_assoc (sumInt (rest.map f))]
      _ = (f a + sumInt (rest.map f)) + (-g a + -sumInt (rest.map g)) := (Int.add_assoc _ _ _).symm

theorem sumInt_map_const {α : Type} (xs : List α) (c : Int) :
    sumInt (xs.map (fun _ => c)) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, ih, List.length_cons]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumInt_map_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt (xs.map (fun a => c * f a)) = c * sumInt (xs.map f) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_map_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ a, a ∈ xs → f a = g a) :
    sumInt (xs.map f) = sumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons]
    rw [h a (List.mem_cons_self ..)]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sumInt_map_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ a, a ∈ xs → f a ≤ g a) :
    sumInt (xs.map f) ≤ sumInt (xs.map g) := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem sumInt_map_nonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ a, a ∈ xs → 0 ≤ f a) :
    0 ≤ sumInt (xs.map f) := by
  have h1 := sumInt_map_le xs (fun _ => 0) f h
  rw [sumInt_map_const, Int.mul_zero] at h1
  exact h1

theorem sumNat_nil : sumNat [] = 0 := rfl
theorem sumNat_cons (x : Nat) (xs : List Nat) : sumNat (x :: xs) = x + sumNat xs := rfl

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumNat (xs.map (fun a => f a + g a)) = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons, ih]
    simp only [Nat.add_assoc, Nat.add_left_comm]

theorem sumNat_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a, a ∈ xs → f a = g a) :
    sumNat (xs.map f) = sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sumNat_map_const {α : Type} (xs : List α) (c : Nat) :
    sumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumNat_map_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    sumNat (xs.map (fun a => c * f a)) = c * sumNat (xs.map f) := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a, a ∈ xs → f a ≤ g a) :
    sumNat (xs.map f) ≤ sumNat (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-! ## 2. Weighted Rational Terms & Exact Zero-Defect Gibbs Inequality (`L8`) -/

/-- A weighted positive rational term `a · (n / d)` with `n > 0, d > 0`. -/
structure WTerm where
  a : Nat
  n : Nat
  d : Nat
  hn : 0 < n
  hd : 0 < d

def totalWeight : List WTerm → Nat
  | [] => 0
  | t :: ts => t.a + totalWeight ts

def commonDen : List WTerm → Nat
  | [] => 1
  | t :: ts => t.d * commonDen ts

theorem commonDen_pos (ts : List WTerm) : 0 < commonDen ts := by
  induction ts with
  | nil => exact Nat.succ_pos 0
  | cons t rest ih => exact Nat.mul_pos t.hd ih

theorem dvd_commonDen_of_mem {t : WTerm} {ts : List WTerm} (h : t ∈ ts) :
    t.d ∣ commonDen ts := by
  induction ts with
  | nil => cases h
  | cons s rest ih =>
    cases h with
    | head => exact Nat.dvd_mul_right t.d (commonDen rest)
    | tail _ hmem => exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left (commonDen rest) s.d)

def weightedNumSum (D : Nat) : List WTerm → Nat
  | [] => 0
  | t :: ts => t.a * (t.n * (D / t.d)) + weightedNumSum D ts

def numPowProd : List WTerm → Nat
  | [] => 1
  | t :: ts => t.n ^ t.a * numPowProd ts

def denPowProd : List WTerm → Nat
  | [] => 1
  | t :: ts => t.d ^ t.a * denPowProd ts

theorem numPowProd_pos (ts : List WTerm) : 0 < numPowProd ts := by
  induction ts with
  | nil => exact Nat.succ_pos 0
  | cons t rest ih => exact Nat.mul_pos (Nat.pow_pos t.hn) ih

theorem denPowProd_pos (ts : List WTerm) : 0 < denPowProd ts := by
  induction ts with
  | nil => exact Nat.succ_pos 0
  | cons t rest ih => exact Nat.mul_pos (Nat.pow_pos t.hd) ih

def sumFlog (M : Nat) : List WTerm → Int
  | [] => 0
  | t :: ts => (t.a : Int) * flog M t.n t.d + sumFlog M ts

/-- Expand each weighted term `(a, n, d)` into `a` copies of `n * (D / d)`. -/
def expandedList (D : Nat) : List WTerm → List Nat
  | [] => []
  | t :: ts => List.replicate t.a (t.n * (D / t.d)) ++ expandedList D ts

private theorem replicate_sum (k x : Nat) : (List.replicate k x).sum = k * x := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.sum_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem replicate_prod (k x : Nat) : (List.replicate k x).prod = x ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem expandedList_length (D : Nat) (ts : List WTerm) :
    (expandedList D ts).length = totalWeight ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [expandedList, totalWeight, List.length_append, List.length_replicate, ih]

theorem expandedList_sum (D : Nat) (ts : List WTerm) :
    (expandedList D ts).sum = weightedNumSum D ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [expandedList, weightedNumSum, List.sum_append, replicate_sum, ih]

theorem expandedList_prod_mul_den (D : Nat) (ts : List WTerm)
    (hdvd : ∀ t, t ∈ ts → t.d ∣ D) :
    (expandedList D ts).prod * denPowProd ts = numPowProd ts * D ^ totalWeight ts := by
  induction ts with
  | nil => simp [expandedList, denPowProd, numPowProd, totalWeight]
  | cons t rest ih =>
    have ht_dvd : t.d ∣ D := hdvd t (List.mem_cons_self ..)
    have hrest := ih (fun s hs => hdvd s (List.mem_cons_of_mem t hs))
    have htd : D / t.d * t.d = D := Nat.div_mul_cancel ht_dvd
    have hterm : (t.n * (D / t.d)) ^ t.a * t.d ^ t.a = t.n ^ t.a * D ^ t.a := by
      rw [← Nat.mul_pow, Nat.mul_assoc, htd, Nat.mul_pow]
    simp only [expandedList, denPowProd, numPowProd, totalWeight, List.prod_append, replicate_prod]
    rw [Nat.pow_add]
    calc ((t.n * (D / t.d)) ^ t.a * (expandedList D rest).prod) * (t.d ^ t.a * denPowProd rest)
        = ((t.n * (D / t.d)) ^ t.a * t.d ^ t.a) * ((expandedList D rest).prod * denPowProd rest) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (t.n ^ t.a * D ^ t.a) * (numPowProd rest * D ^ totalWeight rest) := by
            rw [hterm, hrest]
      _ = (t.n ^ t.a * numPowProd rest) * (D ^ t.a * D ^ totalWeight rest) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem sumFlog_le_flog_prod (M : Nat) (hM : 0 < M) (ts : List WTerm) :
    sumFlog M ts ≤ flog M (numPowProd ts) (denPowProd ts) := by
  induction ts with
  | nil =>
    simp only [sumFlog, numPowProd, denPowProd]
    rw [flog_self M 1 hM (Nat.succ_pos 0)]
    exact Int.le_refl 0
  | cons t rest ih =>
    simp only [sumFlog, numPowProd, denPowProd]
    have hpow := flog_pow_ge M t.n t.d t.a hM t.hn t.hd
    have hsum := Int.add_le_add hpow ih
    have hmul := flog_mul_ge M (t.n ^ t.a) (t.d ^ t.a) (numPowProd rest) (denPowProd rest)
      hM (Nat.pow_pos t.hn) (Nat.pow_pos t.hd) (numPowProd_pos rest) (denPowProd_pos rest)
    exact Int.le_trans hsum hmul

private theorem sumFlog_zero_of_totalWeight_zero (M : Nat) (ts : List WTerm)
    (hw : totalWeight ts = 0) : sumFlog M ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [totalWeight] at hw
    have ha0 : t.a = 0 := Nat.eq_zero_of_add_eq_zero_right hw
    have hrest0 : totalWeight rest = 0 := Nat.eq_zero_of_add_eq_zero_left hw
    simp only [sumFlog, ha0, Int.natCast_zero, Int.zero_mul, Int.zero_add]
    exact ih hrest0

/-- **`L8` (`gibbs_flog_div` — EXACT ZERO-DEFECT GIBBS INEQUALITY FOR ANY COMMON DENOMINATOR `D`):**
    For ALL `M ≥ 1`, any common denominator `D > 0` divisible by every `t.d`,
    if `∑ a_i · (n_i · (D / d_i)) ≤ (∑ a_i) · D`, then `∑ a_i · flog M n_i d_i ≤ 0`! -/
theorem gibbs_flog_div (M D : Nat) (ts : List WTerm)
    (hM : 0 < M) (hD : 0 < D) (hdvd : ∀ t, t ∈ ts → t.d ∣ D)
    (hmean : weightedNumSum D ts ≤ totalWeight ts * D) :
    sumFlog M ts ≤ 0 := by
  cases hw : totalWeight ts with
  | zero =>
    rw [sumFlog_zero_of_totalWeight_zero M ts hw]
    exact Int.le_refl 0
  | succ w' =>
    have hW_pos : 0 < totalWeight ts := by rw [hw]; exact Nat.succ_pos w'
    have hamgm := amgm_list (expandedList D ts)
    rw [expandedList_length D ts, expandedList_sum D ts] at hamgm
    have hpow_le : (weightedNumSum D ts) ^ totalWeight ts ≤ (totalWeight ts * D) ^ totalWeight ts :=
      Nat.pow_le_pow_left hmean (totalWeight ts)
    rw [Nat.mul_pow] at hpow_le
    have hcomb := Nat.le_trans hamgm hpow_le
    have hP_le : (expandedList D ts).prod ≤ D ^ totalWeight ts :=
      Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hW_pos)
    have hmul_den := Nat.mul_le_mul_right (denPowProd ts) hP_le
    rw [expandedList_prod_mul_den D ts hdvd] at hmul_den
    rw [Nat.mul_comm (D ^ totalWeight ts) (denPowProd ts)] at hmul_den
    have hnum_le_den : numPowProd ts ≤ denPowProd ts :=
      Nat.le_of_mul_le_mul_right hmul_den (Nat.pow_pos hD)
    have hflog_le := flog_le_zero M (numPowProd ts) (denPowProd ts) hM (numPowProd_pos ts) hnum_le_den
    exact Int.le_trans (sumFlog_le_flog_prod M hM ts) hflog_le

/-- **`L8a` (`gibbs_flog_commonDen`):** Automatic `D = commonDen ts` version of exact Gibbs. -/
theorem gibbs_flog_commonDen (M : Nat) (ts : List WTerm) (hM : 0 < M)
    (hmean : weightedNumSum (commonDen ts) ts ≤ totalWeight ts * commonDen ts) :
    sumFlog M ts ≤ 0 :=
  gibbs_flog_div M (commonDen ts) ts hM (commonDen_pos ts)
    (fun _ hmem => dvd_commonDen_of_mem hmem) hmean

/-- Exact rational sum `(num, den)` in exact cleared-denominator form. -/
def sumRatW : List WTerm → Nat × Nat
  | [] => (0, 1)
  | t :: ts =>
    let (p, q) := sumRatW ts
    (t.a * t.n * q + p * t.d, t.d * q)

theorem sumRatW_snd_eq_commonDen (ts : List WTerm) : (sumRatW ts).2 = commonDen ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [sumRatW, commonDen]
    rw [← ih]

private theorem weightedNumSum_mul_k (k D : Nat) (ts : List WTerm)
    (hdvd : ∀ t, t ∈ ts → t.d ∣ D) :
    weightedNumSum (k * D) ts = k * weightedNumSum D ts := by
  induction ts with
  | nil => simp [weightedNumSum]
  | cons t rest ih =>
    have ht_dvd := hdvd t (List.mem_cons_self ..)
    have hrest := ih (fun s hs => hdvd s (List.mem_cons_of_mem t hs))
    simp only [weightedNumSum, hrest]
    have hdiv : k * D / t.d = k * (D / t.d) := by
      rcases ht_dvd with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm k t.d, Nat.mul_assoc t.d k q,
          Nat.mul_div_cancel_left (k * q) t.hd, Nat.mul_div_cancel_left q t.hd]
    rw [hdiv, Nat.mul_add]
    have hterm : t.a * (t.n * (k * (D / t.d))) = k * (t.a * (t.n * (D / t.d))) := by
      simp only [Nat.mul_left_comm]
    rw [hterm]

theorem sumRatW_fst_eq_weightedNumSum (ts : List WTerm) :
    (sumRatW ts).1 = weightedNumSum (commonDen ts) ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [sumRatW, commonDen, weightedNumSum]
    rw [sumRatW_snd_eq_commonDen rest, ih]
    rw [Nat.mul_div_cancel_left (commonDen rest) t.hd]
    rw [weightedNumSum_mul_k t.d (commonDen rest) rest (fun _ hmem => dvd_commonDen_of_mem hmem)]
    have h1 : t.a * t.n * commonDen rest = t.a * (t.n * commonDen rest) := Nat.mul_assoc _ _ _
    have h2 : weightedNumSum (commonDen rest) rest * t.d = t.d * weightedNumSum (commonDen rest) rest :=
      Nat.mul_comm _ _
    rw [h1, h2]

def MeanLeOne (ts : List WTerm) : Prop :=
  (sumRatW ts).1 ≤ totalWeight ts * (sumRatW ts).2

/-- **`L8b` (`gibbs_flog` — Exact Rational Gibbs Statement):**
    `MeanLeOne ts → sumFlog M ts ≤ 0` for ALL `M ≥ 1` (ZERO defect!). -/
theorem gibbs_flog (M : Nat) (ts : List WTerm) (hM : 0 < M) (h : MeanLeOne ts) :
    sumFlog M ts ≤ 0 := by
  unfold MeanLeOne at h
  rw [sumRatW_fst_eq_weightedNumSum ts, sumRatW_snd_eq_commonDen ts] at h
  exact gibbs_flog_commonDen M ts hM h

/-! ## 3. Unit-Weight Outcome-List Specialization for `EntropyW10` -/

/-- Direct unit-weight Gibbs inequality over an arbitrary outcome list `xs : List α`:
    If for every `a ∈ xs`, `0 < num a`, `0 < den a`, `den a ∣ D`, and
    `∑_{a ∈ xs} num a * (D / den a) ≤ xs.length * D`,
    then `∑_{a ∈ xs} flog M (num a) (den a) ≤ 0`! -/
theorem gibbs_flog_unit {α : Type} (M D : Nat) (xs : List α)
    (num den : α → Nat)
    (hM : 0 < M) (hD : 0 < D)
    (hnum : ∀ a, a ∈ xs → 0 < num a)
    (hden : ∀ a, a ∈ xs → 0 < den a)
    (hdvd : ∀ a, a ∈ xs → den a ∣ D)
    (hmean : sumNat (xs.map (fun a => num a * (D / den a))) ≤ xs.length * D) :
    sumInt (xs.map (fun a => flog M (num a) (den a))) ≤ 0 := by
  -- Build the exact `List WTerm` with `a = 1` for each element of `xs`:
  have hbuild : ∀ (ys : List α)
      (hn : ∀ a, a ∈ ys → 0 < num a)
      (hd : ∀ a, a ∈ ys → 0 < den a)
      (hv : ∀ a, a ∈ ys → den a ∣ D),
      ∃ ts : List WTerm,
        totalWeight ts = ys.length ∧
        weightedNumSum D ts = sumNat (ys.map (fun a => num a * (D / den a))) ∧
        sumFlog M ts = sumInt (ys.map (fun a => flog M (num a) (den a))) ∧
        (∀ t, t ∈ ts → t.d ∣ D) := by
    intro ys
    induction ys with
    | nil =>
      intro _ _ _
      exact ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro hn hd hv
      rcases ih
        (fun b hb => hn b (List.mem_cons_of_mem a hb))
        (fun b hb => hd b (List.mem_cons_of_mem a hb))
        (fun b hb => hv b (List.mem_cons_of_mem a hb))
        with ⟨ts, hW, hS, hF, hdv⟩
      let t0 : WTerm := ⟨1, num a, den a, hn a (List.mem_cons_self ..), hd a (List.mem_cons_self ..)⟩
      refine ⟨t0 :: ts, ?_, ?_, ?_, ?_⟩
      · simp only [totalWeight, t0, hW, List.length_cons, Nat.add_comm]
      · simp only [weightedNumSum, t0, hS, List.map_cons, sumNat_cons, Nat.one_mul]
      · simp only [sumFlog, t0, hF, List.map_cons, sumInt_cons, Int.natCast_one, Int.one_mul]
      · intro t ht
        cases ht with
        | head => exact hv a (List.mem_cons_self ..)
        | tail _ hmem => exact hdv t hmem
  rcases hbuild xs hnum hden hdvd with ⟨ts, hW, hS, hF, hdv⟩
  rw [← hF]
  apply gibbs_flog_div M D ts hM hD hdv
  rw [hS, hW]
  exact hmean

end GibbsW10
