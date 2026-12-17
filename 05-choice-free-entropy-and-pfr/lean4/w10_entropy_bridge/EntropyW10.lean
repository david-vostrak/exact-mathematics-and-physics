-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10

/-!
# Module 6 (`EntropyW10.lean`):
# General `Init`-Only Finite Shannon Entropy `S M L f` (Theorems `T1`–`T5` and `T7`)

Represents any finite rational discrete probability law on an arbitrary type `α` as a nonempty
outcome list `L : Law α` (expanded by integer multiplicities, total weight `W = L.pts.length > 0`).
For any observable `f : α → β` with `[DecidableEq β]` and dyadic resolution `M ≥ 1`:

  `S M L f := ∑_{a ∈ L.pts} flog M W (countEq L.pts f (f a))`

so `S M L f / (M · W)` approximates the true Shannon entropy `H(f(X))` in bits to `O(1/M)`.

Proves ALL core Shannon theorems completely choice-free (`axioms ⊆ {propext, Quot.sound}`,
`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`):
- **`T1` (`S_nonneg`):** `0 ≤ S M L f` (**EXACT**)
- **`T2` (`SI_nonpos`):** `SI M L f g h ≤ 0` (**EXACT**, zero defect via `GibbsW10.gibbs_flog_unit`!)
- **`T3` (`chain_band`):** `0 ≤ S(f,g) - S(f) - Scond(f,g) ≤ W`
- **`T4` (`submod_band`):** `S(f,g,h) + S(g) ≤ S(f,g) + S(g,h) + 2 · W`
- **`T5` (`S_mono_pair`, `S_le_log`):** `S(f) ≤ S(f,g)` (**EXACT**) and `S(f) ≤ W · (flog M |range(f)| 1 + 1)`
- **`T7` (`cauchy_band`):** `k · S M L f ≤ S (k · M) L f ≤ k · S M L f + (k - 1) · W`
- Exact invariances: `S_eq_of_count_eq`, `S_eq_of_inj`, `S_pair_comm`, `S_pair_assoc`,
  `S_det_add`, `S_const_eq_zero`, `S_subadd_band`, AND exact independent product `Law.prod`!
-/

namespace EntropyW10

open FlogW10
open GibbsW10

/-! ## 1. Finite Probability Law, Multiplicity Counts, and `dedup` -/

/-- A finite rational probability law represented as a nonempty list of outcomes (unit mass each). -/
structure Law (α : Type) where
  pts : List α
  hpos : 0 < pts.length

/-- Multiplicity of value `b` under observable `f` on outcome list `xs`. -/
def countEq {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (b : β) : Nat :=
  (xs.filter (fun a => decide (f a = b))).length

theorem countEq_nil {α β : Type} [DecidableEq β] (f : α → β) (b : β) :
    countEq ([] : List α) f b = 0 := rfl

theorem countEq_cons {α β : Type} [DecidableEq β] (a : α) (rest : List α) (f : α → β) (b : β) :
    countEq (a :: rest) f b = (if f a = b then 1 else 0) + countEq rest f b := by
  unfold countEq
  simp only [List.filter_cons]
  if h : f a = b then
    simp [h, Nat.add_comm]
  else
    simp [h]

theorem countEq_pos_of_mem {α β : Type} [DecidableEq β] {xs : List α} {f : α → β} {a : α}
    (ha : a ∈ xs) : 0 < countEq xs f (f a) := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [countEq_cons]
    cases ha with
    | head =>
      simp only [ite_true]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)
    | tail _ hmem =>
      exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_add_left _ _)

theorem countEq_le_length {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (b : β) :
    countEq xs f b ≤ xs.length := by
  unfold countEq
  exact List.length_filter_le _ _

theorem countEq_le_of_imp {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (f : α → β) (g : α → γ) (b : β) (c : γ)
    (h : ∀ a, a ∈ xs → f a = b → g a = c) :
    countEq xs f b ≤ countEq xs g c := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    rw [countEq_cons, countEq_cons]
    have hrest := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    have hhead : (if f x = b then 1 else 0) ≤ (if g x = c then 1 else 0) := by
      split
      · rename_i hfx
        have hgx := h x (List.mem_cons_self ..) hfx
        simp [hgx]
      · exact Nat.zero_le _
    exact Nat.add_le_add hhead hrest

theorem countEq_eq_of_iff {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (f : α → β) (g : α → γ) (b : β) (c : γ)
    (h : ∀ a, a ∈ xs → (f a = b ↔ g a = c)) :
    countEq xs f b = countEq xs g c :=
  Nat.le_antisymm
    (countEq_le_of_imp xs f g b c (fun a ha h1 => (h a ha).mp h1))
    (countEq_le_of_imp xs g f c b (fun a ha h2 => (h a ha).mpr h2))

theorem countEq_append {α β : Type} [DecidableEq β] (xs ys : List α) (f : α → β) (b : β) :
    countEq (xs ++ ys) f b = countEq xs f b + countEq ys f b := by
  induction xs with
  | nil => simp [countEq]
  | cons x rest ih =>
    simp only [List.cons_append, countEq_cons, ih, Nat.add_assoc]

/-- Constructive deduplication preserving membership and guaranteeing `List.Nodup`. -/
def dedup {β : Type} [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {β : Type} [DecidableEq β] {ys : List β} {b : β} :
    b ∈ dedup ys ↔ b ∈ ys := by
  induction ys with
  | nil => simp [dedup]
  | cons x rest ih =>
    simp only [dedup]
    split
    · rename_i hx
      constructor
      · intro h; exact List.mem_cons_of_mem x (ih.mp h)
      · intro h
        cases h with
        | head => exact ih.mpr hx
        | tail _ hmem => exact ih.mpr hmem
    · rename_i hnx
      constructor
      · intro h
        cases h with
        | head => exact List.mem_cons_self ..
        | tail _ hmem => exact List.mem_cons_of_mem x (ih.mp hmem)
      · intro h
        cases h with
        | head => exact List.mem_cons_self ..
        | tail _ hmem => exact List.mem_cons_of_mem x (ih.mpr hmem)

/-- Pure `Init` pairwise distinctness predicate (avoids any extra `List.Nodup` API drift). -/
inductive Distinct {β : Type} : List β → Prop
  | nil : Distinct []
  | cons {x : β} {xs : List β} : x ∉ xs → Distinct xs → Distinct (x :: xs)

theorem distinct_dedup {β : Type} [DecidableEq β] (ys : List β) : Distinct (dedup ys) := by
  induction ys with
  | nil => exact Distinct.nil
  | cons x rest ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hnx
      exact Distinct.cons (fun h => hnx (mem_dedup.mp h)) ih

theorem dedup_pos_of_pos {β : Type} [DecidableEq β] {ys : List β} (h : 0 < ys.length) :
    0 < (dedup ys).length := by
  cases ys with
  | nil => cases h
  | cons y rest =>
    have hmem : y ∈ dedup (y :: rest) := mem_dedup.mpr (List.mem_cons_self ..)
    cases hEq : dedup (y :: rest) with
    | nil => rw [hEq] at hmem; cases hmem
    | cons _ _ => exact Nat.succ_pos _

/-! ## 2. Class-Aggregation Lemmas (Single Engine Powering Both `T2` and `T5`) -/

theorem sumNat_indicator_eq {κ : Type} [DecidableEq κ] (ks : List κ) (k0 : κ) (g : κ → Nat)
    (hd : Distinct ks) (hmem : k0 ∈ ks) :
    sumNat (ks.map (fun k => (if k0 = k then 1 else 0) * g k)) = g k0 := by
  induction ks with
  | nil => cases hmem
  | cons k rest ih =>
    cases hd with
    | cons hnot hrest =>
      simp only [List.map_cons, sumNat_cons]
      cases hmem with
      | head =>
        simp only [ite_true, Nat.one_mul]
        have hzero : sumNat (rest.map (fun k' => (if k0 = k' then 1 else 0) * g k')) = 0 := by
          have hcongr := sumNat_map_congr rest
            (fun k' => (if k0 = k' then 1 else 0) * g k') (fun _ => 0)
            (fun k' hk' => by
              have hne : k0 ≠ k' := fun heq => hnot (heq ▸ hk')
              simp [hne])
          rw [hcongr, sumNat_map_const, Nat.mul_zero]
        rw [hzero, Nat.add_zero]
      | tail _ hmem' =>
        have hne : k0 ≠ k := fun heq => hnot (heq ▸ hmem')
        simp only [hne, ite_false, Nat.zero_mul, Nat.zero_add]
        exact ih hrest hmem'

/-- Core class-aggregation identity: summing `g (K a)` over all outcomes `a ∈ xs`
    equals summing `countEq xs K k * g k` over any distinct cover `ks` of `K(xs)`. -/
theorem sumNat_outcomes_eq_sum_classes {α κ : Type} [DecidableEq κ]
    (xs : List α) (ks : List κ) (K : α → κ) (g : κ → Nat)
    (hd : Distinct ks) (hcov : ∀ a, a ∈ xs → K a ∈ ks) :
    sumNat (xs.map (fun a => g (K a))) =
    sumNat (ks.map (fun k => countEq xs K k * g k)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat_nil]
    have hcongr := sumNat_map_congr ks (fun k => countEq ([] : List α) K k * g k) (fun _ => 0)
      (fun _ _ => by simp [countEq])
    rw [hcongr, sumNat_map_const, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.map_cons, sumNat_cons]
    rw [ih (fun b hb => hcov b (List.mem_cons_of_mem a hb))]
    have hsplit : sumNat (ks.map (fun k => countEq (a :: rest) K k * g k)) =
        sumNat (ks.map (fun k => (if K a = k then 1 else 0) * g k)) +
        sumNat (ks.map (fun k => countEq rest K k * g k)) := by
      rw [← sumNat_map_add]
      exact sumNat_map_congr ks _ _ (fun k _ => by rw [countEq_cons, Nat.add_mul])
    rw [hsplit, sumNat_indicator_eq ks (K a) g hd (hcov a (List.mem_cons_self ..))]

/-- Corollary: `∑_{k ∈ ks} countEq xs K k = xs.length` for any distinct cover `ks`. -/
theorem sumNat_countEq_eq_length {α κ : Type} [DecidableEq κ]
    (xs : List α) (ks : List κ) (K : α → κ)
    (hd : Distinct ks) (hcov : ∀ a, a ∈ xs → K a ∈ ks) :
    sumNat (ks.map (fun k => countEq xs K k)) = xs.length := by
  have h := sumNat_outcomes_eq_sum_classes xs ks K (fun _ => 1) hd hcov
  rw [sumNat_map_const, Nat.mul_one] at h
  have h1 := sumNat_map_congr ks (fun k => countEq xs K k * 1) (fun k => countEq xs K k)
    (fun _ _ => Nat.mul_one _)
  rw [h1] at h
  exact h.symm

private theorem countEq_pair_eq_filter {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (f : α → β) (g : α → γ) (x : β) (y : γ) :
    countEq xs (fun a => (f a, g a)) (x, y) =
    countEq (xs.filter (fun a => decide (g a = y))) f x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [countEq_cons, List.filter_cons]
    if hgy : g a = y then
      simp only [hgy, decide_true, ite_true]
      rw [countEq_cons]
      if hfx : f a = x then simp [hfx, ih] else simp [hfx, ih]
    else
      simp only [hgy, decide_false]
      have hne : ¬ (f a, g a) = (x, y) := fun heq => hgy (Prod.mk.inj heq).2
      simp [hne, ih]

/-- Marginalization identity: `∑_{x ∈ xs_vals} countEq xs (f, g) (x, y) = countEq xs g y`. -/
theorem sumNat_countEq_pair_fst {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (bs : List β) (f : α → β) (g : α → γ) (y : γ)
    (hd : Distinct bs) (hcov : ∀ a, a ∈ xs → f a ∈ bs) :
    sumNat (bs.map (fun x => countEq xs (fun a => (f a, g a)) (x, y))) =
    countEq xs g y := by
  let ys := xs.filter (fun a => decide (g a = y))
  have hcov_ys : ∀ a, a ∈ ys → f a ∈ bs := fun a ha => hcov a (List.mem_filter.mp ha).1
  have hsum := sumNat_countEq_eq_length ys bs f hd hcov_ys
  have hcongr : sumNat (bs.map (fun x => countEq xs (fun a => (f a, g a)) (x, y))) =
      sumNat (bs.map (fun x => countEq ys f x)) :=
    sumNat_map_congr bs _ _ (fun x _ => countEq_pair_eq_filter xs f g x y)
  rw [hcongr, hsum]
  rfl

/-- Marginalization on the second coordinate: `∑_{z ∈ cs} countEq xs (g, h) (y, z) = countEq xs g y`. -/
theorem sumNat_countEq_pair_snd {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (cs : List γ) (g : α → β) (h : α → γ) (y : β)
    (hd : Distinct cs) (hcov : ∀ a, a ∈ xs → h a ∈ cs) :
    sumNat (cs.map (fun z => countEq xs (fun a => (g a, h a)) (y, z))) =
    countEq xs g y := by
  have hswap : sumNat (cs.map (fun z => countEq xs (fun a => (g a, h a)) (y, z))) =
      sumNat (cs.map (fun z => countEq xs (fun a => (h a, g a)) (z, y))) := by
    apply sumNat_map_congr cs
    intro z _
    apply countEq_eq_of_iff
    intro a _
    constructor
    · intro heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
  rw [hswap]
  exact sumNat_countEq_pair_fst xs cs h g y hd hcov

/-- Pure constructive removal of the first occurrence of `x` (ZERO `List.erase`, ZERO `Classical.choice`!). -/
private def eraseFirst {κ : Type} [DecidableEq κ] (x : κ) : List κ → List κ
  | [] => []
  | y :: rest => if y = x then rest else y :: eraseFirst x rest

private theorem mem_eraseFirst_of_ne {κ : Type} [DecidableEq κ] (M : List κ) {x y : κ}
    (hne : y ≠ x) (hy : y ∈ M) : y ∈ eraseFirst x M := by
  induction M with
  | nil => cases hy
  | cons z rest ih =>
    unfold eraseFirst
    if hzx : z = x then
      simp only [hzx, ite_true]
      cases hy with
      | head => exact False.elim (hne hzx)
      | tail _ hmem => exact hmem
    else
      simp only [hzx, ite_false]
      cases hy with
      | head => exact List.mem_cons_self ..
      | tail _ hmem => exact List.mem_cons_of_mem z (ih hmem)

/-- Helper: removing one element `x` from a list lowers `sumNat (M.map ψ)` by exactly `ψ x`. -/
private theorem sumNat_eraseFirst_add {κ : Type} [DecidableEq κ] (M : List κ) (x : κ) (ψ : κ → Nat)
    (hx : x ∈ M) :
    ψ x + sumNat ((eraseFirst x M).map ψ) = sumNat (M.map ψ) := by
  induction M with
  | nil => cases hx
  | cons y rest ih =>
    unfold eraseFirst
    if hyx : y = x then
      simp only [hyx, ite_true, List.map_cons, sumNat_cons]
    else
      simp only [hyx, ite_false, List.map_cons, sumNat_cons]
      have hx' : x ∈ rest := by
        cases hx with
        | head => exact False.elim (hyx rfl)
        | tail _ hmem => exact hmem
      rw [← ih hx', Nat.add_left_comm]

/-- Subset bound for distinct lists: if `L` is `Distinct` and `L ⊆ M`, then `∑_{x∈L} ψ x ≤ ∑_{x∈M} ψ x`. -/
theorem sumNat_distinct_subset_le {κ : Type} [DecidableEq κ] (L M : List κ) (ψ : κ → Nat)
    (hd : Distinct L) (hsub : ∀ x, x ∈ L → x ∈ M) :
    sumNat (L.map ψ) ≤ sumNat (M.map ψ) := by
  induction L generalizing M with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    cases hd with
    | cons hnot hrest =>
      simp only [List.map_cons, sumNat_cons]
      have hxM : x ∈ M := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ y, y ∈ rest → y ∈ eraseFirst x M := by
        intro y hy
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        exact mem_eraseFirst_of_ne M hne (hsub y (List.mem_cons_of_mem x hy))
      have hrec := ih (eraseFirst x M) hrest hsub'
      rw [← sumNat_eraseFirst_add M x ψ hxM]
      exact Nat.add_le_add_left hrec (ψ x)

/-- Product of positive values of `f` over a list (guaranteed positive and divisible by every member). -/
def prodNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).prod

theorem prodNat_pos {α : Type} (xs : List α) (f : α → Nat) (h : ∀ a, a ∈ xs → 0 < f a) :
    0 < prodNat xs f := by
  induction xs with
  | nil => exact Nat.succ_pos 0
  | cons a rest ih =>
    simp only [prodNat, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem dvd_prodNat_of_mem {α : Type} {xs : List α} {f : α → Nat} {a : α} (ha : a ∈ xs) :
    f a ∣ prodNat xs f := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [prodNat, List.map_cons, List.prod_cons]
    cases ha with
    | head => exact Nat.dvd_mul_right (f a) (prodNat rest f)
    | tail _ hmem => exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left (prodNat rest f) (f x))

private theorem sumNat_flatMap {α β : Type} (xs : List α) (F : α → List β) (ψ : β → Nat) :
    sumNat ((xs.flatMap F).map ψ) = sumNat (xs.map (fun a => sumNat ((F a).map ψ))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons, ih]

/-! ## 3. Core Entropy Definitions (`S`, `Scond`, `SI`, `rangeCard`) -/

/-- Dyadic-resolution scaled entropy: `S M L f ≈ M · W · H(f(X))` (exact `Int`). -/
def S {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (f : α → β) : Int :=
  sumInt (L.pts.map (fun a => flog M L.pts.length (countEq L.pts f (f a))))

/-- Dyadic-resolution scaled conditional entropy: `Scond M L f g ≈ M · W · H(g(X) | f(X))`. -/
def Scond {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) : Int :=
  sumInt (L.pts.map (fun a =>
    flog M (countEq L.pts f (f a)) (countEq L.pts (fun b => (f b, g b)) (f a, g a))))

/-- Dyadic-resolution negative conditional mutual information:
    `SI M L f g h ≈ - M · W · I(f(X) ; h(X) | g(X))`. -/
def SI {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (h : α → δ) : Int :=
  sumInt (L.pts.map (fun a =>
    flog M
      (countEq L.pts (fun b => (f b, g b)) (f a, g a) *
       countEq L.pts (fun b => (g b, h b)) (g a, h a))
      (countEq L.pts g (g a) *
       countEq L.pts (fun b => (f b, g b, h b)) (f a, g a, h a))))

/-- Number of distinct values in the support of `f` under `L`. -/
def rangeCard {α β : Type} [DecidableEq β] (L : Law α) (f : α → β) : Nat :=
  (dedup (L.pts.map f)).length

theorem rangeCard_pos {α β : Type} [DecidableEq β] (L : Law α) (f : α → β) :
    0 < rangeCard L f := by
  unfold rangeCard
  apply dedup_pos_of_pos
  rw [List.length_map]
  exact L.hpos

/-! ## 4. Theorems `T1`–`T5` and `T7` (Finite Shannon Entropy Core) -/

/-- **`T1` (`S_nonneg` — EXACT NON-NEGATIVITY OF ENTROPY):**
    `0 ≤ S M L f` for EVERY finite law `L`, observable `f`, and resolution `M ≥ 1`! -/
theorem S_nonneg {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (f : α → β) (hM : 0 < M) :
    0 ≤ S M L f := by
  unfold S
  apply sumInt_map_nonneg
  intro a ha
  exact flog_nonneg M L.pts.length (countEq L.pts f (f a)) hM
    (countEq_pos_of_mem ha) (countEq_le_length L.pts f (f a))

/-- **`T1b` (`Scond_nonneg` — EXACT NON-NEGATIVITY OF CONDITIONAL ENTROPY):**
    `0 ≤ Scond M L f g` for EVERY finite law `L`, observables `f, g`, and resolution `M ≥ 1`! -/
theorem Scond_nonneg {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (hM : 0 < M) :
    0 ≤ Scond M L f g := by
  unfold Scond
  apply sumInt_map_nonneg
  intro a ha
  have hle : countEq L.pts (fun b => (f b, g b)) (f a, g a) ≤ countEq L.pts f (f a) :=
    countEq_le_of_imp L.pts (fun b => (f b, g b)) f (f a, g a) (f a)
      (fun _ _ heq => (Prod.mk.inj heq).1)
  exact flog_nonneg M (countEq L.pts f (f a))
    (countEq L.pts (fun b => (f b, g b)) (f a, g a)) hM (countEq_pos_of_mem ha) hle

/-- **`T2` (`SI_nonpos` — EXACT NON-NEGATIVITY OF CONDITIONAL MUTUAL INFORMATION, ZERO DEFECT!):**
    `SI M L f g h ≤ 0` for EVERY finite law `L`, observables `f, g, h`, and resolution `M ≥ 1`! -/
theorem SI_nonpos {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (h : α → δ) (hM : 0 < M) :
    SI M L f g h ≤ 0 := by
  let K : α → β × γ × δ := fun a => (f a, g a, h a)
  let cFG : β × γ → Nat := fun p => countEq L.pts (fun b => (f b, g b)) p
  let cGH : γ × δ → Nat := fun p => countEq L.pts (fun b => (g b, h b)) p
  let cG : γ → Nat := fun y => countEq L.pts g y
  let cK : β × γ × δ → Nat := fun t => countEq L.pts K t
  let D := prodNat L.pts (fun a => cG (g a) * cK (K a))
  have hD_pos : 0 < D := prodNat_pos L.pts _ (fun a ha =>
    Nat.mul_pos (countEq_pos_of_mem ha) (countEq_pos_of_mem ha))
  have hdvd_a : ∀ a, a ∈ L.pts → cG (g a) * cK (K a) ∣ D :=
    fun a ha => dvd_prodNat_of_mem ha
  -- Apply exact zero-defect Gibbs inequality `gibbs_flog_unit`:
  unfold SI
  apply gibbs_flog_unit M D L.pts
    (fun a => cFG (f a, g a) * cGH (g a, h a))
    (fun a => cG (g a) * cK (K a))
    hM hD_pos
    (fun a ha => Nat.mul_pos (countEq_pos_of_mem ha) (countEq_pos_of_mem ha))
    (fun a ha => Nat.mul_pos (countEq_pos_of_mem ha) (countEq_pos_of_mem ha))
    hdvd_a
  -- Prove mean ≤ 1 by aggregating outcomes into distinct `(f, g, h)` classes:
  let X := dedup (L.pts.map f)
  let Y := dedup (L.pts.map g)
  let Z := dedup (L.pts.map h)
  let Kvals := dedup (L.pts.map K)
  have hcovK : ∀ a, a ∈ L.pts → K a ∈ Kvals :=
    fun a ha => mem_dedup.mpr (List.mem_map_of_mem ha)
  let ψ : β × γ × δ → Nat := fun t =>
    (cFG (t.1, t.2.1) * cGH (t.2.1, t.2.2)) * (D / cG t.2.1)
  have hstep1 :
      sumNat (L.pts.map (fun a =>
        (cFG (f a, g a) * cGH (g a, h a)) * (D / (cG (g a) * cK (K a))))) =
      sumNat (Kvals.map ψ) := by
    have hagg := sumNat_outcomes_eq_sum_classes L.pts Kvals K
      (fun t => (cFG (t.1, t.2.1) * cGH (t.2.1, t.2.2)) * (D / (cG t.2.1 * cK t)))
      (distinct_dedup _) hcovK
    rw [hagg]
    apply sumNat_map_congr Kvals
    intro t ht
    have hmem_map : t ∈ L.pts.map K := mem_dedup.mp ht
    rcases List.mem_map.mp hmem_map with ⟨a, ha, hat⟩
    have hdvd_t : cG t.2.1 * cK t ∣ D := by
      have hda := hdvd_a a ha
      have hga : g a = t.2.1 := by
        have := congrArg (fun u => u.2.1) hat; exact this
      rw [hga, hat] at hda
      exact hda
    have hcG_pos : 0 < cG t.2.1 := by
      have h1 := countEq_pos_of_mem (f := g) ha
      have hga : g a = t.2.1 := by have := congrArg (fun u => u.2.1) hat; exact this
      rw [hga] at h1; exact h1
    have hcK_pos : 0 < cK t := by
      have h1 := countEq_pos_of_mem (f := K) ha
      rw [hat] at h1; exact h1
    rcases hdvd_t with ⟨q, hq⟩
    have hdiv1 : D / (cG t.2.1 * cK t) = q := by
      rw [hq, Nat.mul_div_cancel_left q (Nat.mul_pos hcG_pos hcK_pos)]
    have hdiv2 : D / cG t.2.1 = cK t * q := by
      rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left (cK t * q) hcG_pos]
    dsimp only [ψ]
    rw [hdiv1, hdiv2]
    dsimp only [cK]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hstep1]
  -- Embed `Kvals` into the Cartesian product `Y × X × Z` and factor!
  let Mprod : List (β × γ × δ) :=
    Y.flatMap (fun y => X.flatMap (fun x => Z.map (fun z => (x, y, z))))
  have hsub : ∀ t, t ∈ Kvals → t ∈ Mprod := by
    intro t ht
    rcases List.mem_map.mp (mem_dedup.mp ht) with ⟨a, ha, hat⟩
    have hx : t.1 ∈ X := by
      have := congrArg (fun u => u.1) hat
      rw [← this]; exact mem_dedup.mpr (List.mem_map_of_mem ha)
    have hy : t.2.1 ∈ Y := by
      have := congrArg (fun u => u.2.1) hat
      rw [← this]; exact mem_dedup.mpr (List.mem_map_of_mem ha)
    have hz : t.2.2 ∈ Z := by
      have := congrArg (fun u => u.2.2) hat
      rw [← this]; exact mem_dedup.mpr (List.mem_map_of_mem ha)
    refine List.mem_flatMap.mpr ⟨t.2.1, hy, List.mem_flatMap.mpr ⟨t.1, hx, ?_⟩⟩
    exact List.mem_map.mpr ⟨t.2.2, hz, rfl⟩
  have hstep2 : sumNat (Kvals.map ψ) ≤ sumNat (Mprod.map ψ) :=
    sumNat_distinct_subset_le Kvals Mprod ψ (distinct_dedup _) hsub
  -- Evaluate `sumNat (Mprod.map ψ) = L.pts.length * D` exactly!
  have hstep3 : sumNat (Mprod.map ψ) = L.pts.length * D := by
    dsimp only [Mprod]
    rw [sumNat_flatMap]
    have houter : sumNat (Y.map (fun y =>
        sumNat ((X.flatMap (fun x => Z.map (fun z => (x, y, z)))).map ψ))) =
        sumNat (Y.map (fun y => cG y * D)) := by
      apply sumNat_map_congr Y
      intro y hy
      rw [sumNat_flatMap]
      -- Inner sum over z ∈ Z gives cG y:
      have hinnerZ : ∀ x,
          sumNat ((Z.map (fun z => (x, y, z))).map ψ) =
          cFG (x, y) * (D / cG y) * cG y := by
        intro x
        rw [List.map_map]
        have hcongrZ : sumNat (Z.map (ψ ∘ fun z => (x, y, z))) =
            sumNat (Z.map (fun z => (cFG (x, y) * (D / cG y)) * cGH (y, z))) := by
          apply sumNat_map_congr Z
          intro z _
          dsimp only [Function.comp, ψ]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [hcongrZ, sumNat_map_mul_left]
        have hsumZ := sumNat_countEq_pair_snd L.pts Z g h y (distinct_dedup _)
          (fun a ha => mem_dedup.mpr (List.mem_map_of_mem ha))
        rw [hsumZ]
      have hcongrX : sumNat (X.map (fun x => sumNat ((Z.map (fun z => (x, y, z))).map ψ))) =
          sumNat (X.map (fun x => (D / cG y * cG y) * cFG (x, y))) := by
        apply sumNat_map_congr X
        intro x _
        rw [hinnerZ x]
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hcongrX, sumNat_map_mul_left]
      have hsumX := sumNat_countEq_pair_fst L.pts X f g y (distinct_dedup _)
        (fun a ha => mem_dedup.mpr (List.mem_map_of_mem ha))
      rw [hsumX]
      -- Cancel `D / cG y * cG y = D` using `cG y ∣ D`!
      rcases List.mem_map.mp (mem_dedup.mp hy) with ⟨a, ha, hay⟩
      have hdvd_y : cG y ∣ D := by
        have hda := hdvd_a a ha
        rw [hay] at hda
        exact Nat.dvd_trans (Nat.dvd_mul_right (cG y) (cK (K a))) hda
      rw [Nat.div_mul_cancel hdvd_y, Nat.mul_comm]
    rw [houter]
    have hpull : sumNat (Y.map (fun y => cG y * D)) = sumNat (Y.map (fun y => D * cG y)) :=
      sumNat_map_congr Y _ _ (fun y _ => Nat.mul_comm _ _)
    rw [hpull, sumNat_map_mul_left]
    have hsumY := sumNat_countEq_eq_length L.pts Y g (distinct_dedup _)
      (fun a ha => mem_dedup.mpr (List.mem_map_of_mem ha))
    rw [hsumY, Nat.mul_comm]
  rw [← hstep3]
  exact hstep2

/-- **`T3` (`chain_band` — CHAIN RULE WITH EXPLICIT `1/M` BAND):**
    `0 ≤ S(f,g) - S(f) - Scond(f,g) ≤ W` for EVERY `L`, `f`, `g`, `M ≥ 1`! -/
theorem chain_band {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (hM : 0 < M) :
    S M L f + Scond M L f g ≤ S M L (fun a => (f a, g a)) ∧
    S M L (fun a => (f a, g a)) ≤ S M L f + Scond M L f g + (L.pts.length : Int) := by
  unfold S Scond
  constructor
  · rw [← sumInt_map_add]
    apply sumInt_map_le
    intro a ha
    have hcf : 0 < countEq L.pts f (f a) := countEq_pos_of_mem ha
    have hcfg : 0 < countEq L.pts (fun b => (f b, g b)) (f a, g a) := countEq_pos_of_mem ha
    have hm := flog_mul_ge M L.pts.length (countEq L.pts f (f a))
      (countEq L.pts f (f a)) (countEq L.pts (fun b => (f b, g b)) (f a, g a))
      hM L.hpos hcf hcf hcfg
    have hsc : flog M (L.pts.length * countEq L.pts f (f a))
        (countEq L.pts f (f a) * countEq L.pts (fun b => (f b, g b)) (f a, g a)) =
        flog M L.pts.length (countEq L.pts (fun b => (f b, g b)) (f a, g a)) := by
      rw [Nat.mul_comm L.pts.length (countEq L.pts f (f a))]
      exact flog_scale_eq M L.pts.length (countEq L.pts (fun b => (f b, g b)) (f a, g a))
        (countEq L.pts f (f a)) hM L.hpos hcfg hcf
    rw [hsc] at hm
    exact hm
  · have hW : (L.pts.length : Int) = sumInt (L.pts.map (fun _ => (1 : Int))) := by
      rw [sumInt_map_const, Int.mul_one]
    rw [hW, ← sumInt_map_add, ← sumInt_map_add]
    apply sumInt_map_le
    intro a ha
    have hcf : 0 < countEq L.pts f (f a) := countEq_pos_of_mem ha
    have hcfg : 0 < countEq L.pts (fun b => (f b, g b)) (f a, g a) := countEq_pos_of_mem ha
    have hm := flog_mul_le M L.pts.length (countEq L.pts f (f a))
      (countEq L.pts f (f a)) (countEq L.pts (fun b => (f b, g b)) (f a, g a))
      hM L.hpos hcf hcf hcfg
    have hsc : flog M (L.pts.length * countEq L.pts f (f a))
        (countEq L.pts f (f a) * countEq L.pts (fun b => (f b, g b)) (f a, g a)) =
        flog M L.pts.length (countEq L.pts (fun b => (f b, g b)) (f a, g a)) := by
      rw [Nat.mul_comm L.pts.length (countEq L.pts f (f a))]
      exact flog_scale_eq M L.pts.length (countEq L.pts (fun b => (f b, g b)) (f a, g a))
        (countEq L.pts f (f a)) hM L.hpos hcfg hcf
    rw [hsc] at hm
    exact hm

/-- **`T4` (`submod_band` — SHANNON SUBMODULARITY WITH EXPLICIT `2/M` BAND):**
    `S(f,g,h) + S(g) ≤ S(f,g) + S(g,h) + 2 · W` for EVERY `L`, `f, g, h`, `M ≥ 1`! -/
theorem submod_band {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (h : α → δ) (hM : 0 < M) :
    S M L (fun a => (f a, g a, h a)) + S M L g ≤
    S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a)) + 2 * (L.pts.length : Int) := by
  have hSI := SI_nonpos M L f g h hM
  have h2W : 2 * (L.pts.length : Int) = sumInt (L.pts.map (fun _ => (2 : Int))) := by
    rw [sumInt_map_const, Int.mul_comm]
  have hpw :
      S M L (fun a => (f a, g a, h a)) + S M L g ≤
      S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a)) + SI M L f g h + 2 * (L.pts.length : Int) := by
    unfold S SI
    rw [h2W, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
    apply sumInt_map_le
    intro a ha
    let W := L.pts.length
    let cFGH := countEq L.pts (fun b => (f b, g b, h b)) (f a, g a, h a)
    let cG := countEq L.pts g (g a)
    let cFG := countEq L.pts (fun b => (f b, g b)) (f a, g a)
    let cGH := countEq L.pts (fun b => (g b, h b)) (g a, h a)
    have hW : 0 < W := L.hpos
    have hcFGH : 0 < cFGH := countEq_pos_of_mem ha
    have hcG : 0 < cG := countEq_pos_of_mem ha
    have hcFG : 0 < cFG := countEq_pos_of_mem ha
    have hcGH : 0 < cGH := countEq_pos_of_mem ha
    -- Step 1: flog W cFGH + flog W cG ≤ flog (W*W) (cFGH*cG)
    have h1 := flog_mul_ge M W cFGH W cG hM hW hcFGH hW hcG
    -- Step 2: flog (W*W) (cG*cFGH) = flog ((W*W)*(cFG*cGH)) ((cFG*cGH)*(cG*cFGH))
    --         ≤ flog (W*W) (cFG*cGH) + flog (cFG*cGH) (cG*cFGH) + 1
    have h2 := flog_mul_le M (W * W) (cFG * cGH) (cFG * cGH) (cG * cFGH) hM
      (Nat.mul_pos hW hW) (Nat.mul_pos hcFG hcGH) (Nat.mul_pos hcFG hcGH) (Nat.mul_pos hcG hcFGH)
    have hsc : flog M (W * W * (cFG * cGH)) (cFG * cGH * (cG * cFGH)) =
        flog M (W * W) (cG * cFGH) := by
      rw [Nat.mul_comm (W * W) (cFG * cGH)]
      exact flog_scale_eq M (W * W) (cG * cFGH) (cFG * cGH) hM
        (Nat.mul_pos hW hW) (Nat.mul_pos hcG hcFGH) (Nat.mul_pos hcFG hcGH)
    rw [hsc] at h2
    rw [Nat.mul_comm cFGH cG] at h1
    -- Step 3: flog (W*W) (cFG*cGH) ≤ flog W cFG + flog W cGH + 1
    have h3 := flog_mul_le M W cFG W cGH hM hW hcFG hW hcGH
    have h23 : flog M (W * W) (cG * cFGH) ≤
        (flog M W cFG + flog M W cGH + 1) + flog M (cFG * cGH) (cG * cFGH) + 1 :=
      Int.le_trans h2 (Int.add_le_add_right (Int.add_le_add_right h3 _) 1)
    have htot := Int.le_trans h1 h23
    have hre : (flog M W cFG + flog M W cGH + 1) + flog M (cFG * cGH) (cG * cFGH) + 1 =
        flog M W cFG + flog M W cGH + flog M (cFG * cGH) (cG * cFGH) + 2 := by
      calc (flog M W cFG + flog M W cGH + 1) + flog M (cFG * cGH) (cG * cFGH) + 1
          = (flog M W cFG + flog M W cGH + (1 + flog M (cFG * cGH) (cG * cFGH))) + 1 := by
              rw [Int.add_assoc (flog M W cFG + flog M W cGH)]
        _ = (flog M W cFG + flog M W cGH + (flog M (cFG * cGH) (cG * cFGH) + 1)) + 1 := by
              rw [Int.add_comm 1 (flog M (cFG * cGH) (cG * cFGH))]
        _ = flog M W cFG + flog M W cGH + flog M (cFG * cGH) (cG * cFGH) + (1 + 1) := by
              rw [← Int.add_assoc (flog M W cFG + flog M W cGH), Int.add_assoc]
        _ = flog M W cFG + flog M W cGH + flog M (cFG * cGH) (cG * cFGH) + 2 := rfl
    rw [hre] at htot
    exact htot
  have hdrop :
      S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a)) + SI M L f g h + 2 * (L.pts.length : Int) ≤
      S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a)) + 2 * (L.pts.length : Int) := by
    have h1 := Int.add_le_add_left hSI (S M L (fun a => (f a, g a)) + S M L (fun a => (g a, h a)))
    rw [Int.add_zero] at h1
    exact Int.add_le_add_right h1 (2 * (L.pts.length : Int))
  exact Int.le_trans hpw hdrop

/-- **`T5a` (`S_mono_pair` — EXACT MONOTONICITY UNDER OBSERVABLE AUGMENTATION):**
    `S M L f ≤ S M L (f, g)` with **EXACT ZERO DEFECT**! -/
theorem S_mono_pair {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (hM : 0 < M) :
    S M L f ≤ S M L (fun a => (f a, g a)) := by
  unfold S
  apply sumInt_map_le
  intro a ha
  have hle : countEq L.pts (fun b => (f b, g b)) (f a, g a) ≤ countEq L.pts f (f a) :=
    countEq_le_of_imp L.pts (fun b => (f b, g b)) f (f a, g a) (f a)
      (fun _ _ heq => (Prod.mk.inj heq).1)
  exact flog_mono hM L.hpos (countEq_pos_of_mem ha) L.hpos (countEq_pos_of_mem ha)
    (Nat.mul_le_mul_left L.pts.length hle)

/-- **`T5b` (`S_le_log` — CARDINALITY UPPER BOUND `H(f(X)) ≤ log_2 |range(f)| + 1/M`):**
    `S M L f ≤ W · (flog M (rangeCard L f) 1 + 1)`! -/
theorem S_le_log {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (f : α → β) (hM : 0 < M) :
    S M L f ≤ (L.pts.length : Int) * (flog M (rangeCard L f) 1 + 1) := by
  let R := rangeCard L f
  have hR_pos : 0 < R := rangeCard_pos L f
  let Fvals := dedup (L.pts.map f)
  let D := prodNat L.pts (fun a => R * countEq L.pts f (f a))
  have hD_pos : 0 < D := prodNat_pos L.pts _ (fun a ha => Nat.mul_pos hR_pos (countEq_pos_of_mem ha))
  -- Step 1: Exact Gibbs bound `∑_{a ∈ L.pts} flog M W (R * countEq(f a)) ≤ 0`!
  have hgibbs : sumInt (L.pts.map (fun a => flog M L.pts.length (R * countEq L.pts f (f a)))) ≤ 0 := by
    apply gibbs_flog_unit M D L.pts
      (fun _ => L.pts.length)
      (fun a => R * countEq L.pts f (f a))
      hM hD_pos
      (fun _ _ => L.hpos)
      (fun a ha => Nat.mul_pos hR_pos (countEq_pos_of_mem ha))
      (fun a ha => dvd_prodNat_of_mem ha)
    have hagg := sumNat_outcomes_eq_sum_classes L.pts Fvals f
      (fun b => L.pts.length * (D / (R * countEq L.pts f b)))
      (distinct_dedup _)
      (fun a ha => mem_dedup.mpr (List.mem_map_of_mem ha))
    rw [hagg]
    -- Show each class contributes `L.pts.length * (D / R)`:
    have hR_dvd_D : R ∣ D := by
      cases hpts : L.pts with
      | nil => have h0 := L.hpos; rw [hpts] at h0; cases h0
      | cons a0 rest =>
        have hmem : a0 ∈ L.pts := by rw [hpts]; exact List.mem_cons_self ..
        exact Nat.dvd_trans (Nat.dvd_mul_right R (countEq L.pts f (f a0))) (dvd_prodNat_of_mem hmem)
    have hcongr : sumNat (Fvals.map (fun b => countEq L.pts f b * (L.pts.length * (D / (R * countEq L.pts f b))))) =
        sumNat (Fvals.map (fun _ => L.pts.length * (D / R))) := by
      apply sumNat_map_congr Fvals
      intro b hb
      rcases List.mem_map.mp (mem_dedup.mp hb) with ⟨a, ha, hab⟩
      have hdvd_b : R * countEq L.pts f b ∣ D := by
        have hda := dvd_prodNat_of_mem (f := fun x => R * countEq L.pts f (f x)) ha
        rw [hab] at hda; exact hda
      have hcb_pos : 0 < countEq L.pts f b := by
        have h1 := countEq_pos_of_mem (f := f) ha; rw [hab] at h1; exact h1
      rcases hdvd_b with ⟨q, hq⟩
      have hdiv1 : D / (R * countEq L.pts f b) = q := by
        rw [hq, Nat.mul_div_cancel_left q (Nat.mul_pos hR_pos hcb_pos)]
      have hdiv2 : D / R = countEq L.pts f b * q := by
        rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left (countEq L.pts f b * q) hR_pos]
      rw [hdiv1, hdiv2]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hcongr, sumNat_map_const]
    have hlen : Fvals.length = R := rfl
    rw [hlen]
    have heq : R * (L.pts.length * (D / R)) = L.pts.length * D := by
      rw [Nat.mul_left_comm, Nat.mul_div_cancel' hR_dvd_D]
    exact Nat.le_of_eq heq
  -- Step 2: Pointwise `L5` (`flog M W c = flog M (W*R) (R*c) ≤ flog M W (R*c) + flog M R 1 + 1`)!
  have hpw : S M L f ≤
      sumInt (L.pts.map (fun a => flog M L.pts.length (R * countEq L.pts f (f a)))) +
      (L.pts.length : Int) * (flog M R 1 + 1) := by
    unfold S
    rw [← sumInt_map_const L.pts (flog M R 1 + 1), ← sumInt_map_add]
    apply sumInt_map_le
    intro a ha
    have hca : 0 < countEq L.pts f (f a) := countEq_pos_of_mem ha
    have hm := flog_mul_le M L.pts.length (R * countEq L.pts f (f a)) R 1
      hM L.hpos (Nat.mul_pos hR_pos hca) hR_pos (Nat.succ_pos 0)
    have hsc : flog M (L.pts.length * R) (R * countEq L.pts f (f a) * 1) =
        flog M L.pts.length (countEq L.pts f (f a)) := by
      rw [Nat.mul_one, Nat.mul_comm L.pts.length R]
      exact flog_scale_eq M L.pts.length (countEq L.pts f (f a)) R hM L.hpos hca hR_pos
    rw [hsc, Int.add_assoc] at hm
    exact hm
  have hdrop := Int.add_le_add_right hgibbs ((L.pts.length : Int) * (flog M R 1 + 1))
  rw [Int.zero_add] at hdrop
  exact Int.le_trans hpw hdrop

/-- **`T7` (`cauchy_band` — RESOLUTION CAUCHY CONVERGENCE OF `H_M`):**
    For ALL `k ≥ 1, M ≥ 1`:
    `k · S M L f ≤ S (k · M) L f ≤ k · S M L f + (k - 1) · W`! -/
theorem cauchy_band {α β : Type} [DecidableEq β] (k M : Nat) (L : Law α) (f : α → β)
    (hk : 1 ≤ k) (hM : 0 < M) :
    (k : Int) * S M L f ≤ S (k * M) L f ∧
    S (k * M) L f ≤ (k : Int) * S M L f + ((k - 1 : Nat) : Int) * (L.pts.length : Int) := by
  unfold S
  constructor
  · rw [← sumInt_map_mul_left]
    apply sumInt_map_le
    intro a ha
    exact (flog_mul_M_band k M L.pts.length (countEq L.pts f (f a)) hk hM L.hpos (countEq_pos_of_mem ha)).1
  · have hC : ((k - 1 : Nat) : Int) * (L.pts.length : Int) =
        sumInt (L.pts.map (fun _ => ((k - 1 : Nat) : Int))) := by
      rw [sumInt_map_const, Int.mul_comm]
    rw [← sumInt_map_mul_left, hC, ← sumInt_map_add]
    apply sumInt_map_le
    intro a ha
    exact (flog_mul_M_band k M L.pts.length (countEq L.pts f (f a)) hk hM L.hpos (countEq_pos_of_mem ha)).2

/-! ## 5. Exact Structural Invariances & Subadditivity (`0` Defect!) -/

theorem S_eq_of_iff {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ)
    (h : ∀ a b, a ∈ L.pts → b ∈ L.pts → (f b = f a ↔ g b = g a)) :
    S M L f = S M L g := by
  unfold S
  apply sumInt_map_congr L.pts
  intro a ha
  have hcnt := countEq_eq_of_iff L.pts f g (f a) (g a) (fun b hb => h a b ha hb)
  rw [hcnt]

theorem S_eq_of_inj {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (φ : β → γ)
    (hinj : ∀ x y, φ x = φ y → x = y) :
    S M L (fun a => φ (f a)) = S M L f :=
  S_eq_of_iff M L (fun a => φ (f a)) f (fun _ _ _ _ => ⟨hinj _ _, fun heq => congrArg φ heq⟩)

theorem S_pair_comm {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) :
    S M L (fun a => (f a, g a)) = S M L (fun a => (g a, f a)) :=
  S_eq_of_iff M L _ _ (fun _ _ _ _ =>
    ⟨fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
     fun h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩)

theorem S_pair_assoc {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : Nat) (L : Law α) (f : α → β) (g : α → γ) (h : α → δ) :
    S M L (fun a => ((f a, g a), h a)) = S M L (fun a => (f a, g a, h a)) :=
  S_eq_of_iff M L _ _ (fun _ _ _ _ =>
    ⟨fun heq => Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).1
                  (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).2 (Prod.mk.inj heq).2),
     fun heq => Prod.ext (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
                  (Prod.mk.inj (Prod.mk.inj heq).2).2⟩)

/-- Deterministic augmentation leaves entropy **EXACTLY** unchanged: `S(f, φ ∘ f) = S(f)`! -/
theorem S_det_add {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law α) (f : α → β) (φ : β → γ) :
    S M L (fun a => (f a, φ (f a))) = S M L f :=
  S_eq_of_iff M L _ _ (fun _ _ _ _ =>
    ⟨fun heq => (Prod.mk.inj heq).1, fun heq => Prod.ext heq (congrArg φ heq)⟩)

/-- Constant observable has **EXACTLY ZERO** entropy! -/
theorem S_const_eq_zero {α β : Type} [DecidableEq β]
    (M : Nat) (L : Law α) (c : β) (hM : 0 < M) :
    S M L (fun _ => c) = 0 := by
  unfold S
  have hcnt : ∀ xs : List α, countEq xs (fun _ => c) c = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ rest ih => rw [countEq_cons]; simp [ih, Nat.add_comm]
  have hcongr := sumInt_map_congr L.pts
    (fun a => flog M L.pts.length (countEq L.pts (fun _ => c) c))
    (fun _ => 0)
    (fun _ _ => by rw [hcnt L.pts, flog_self M L.pts.length hM L.hpos])
  rw [hcongr, sumInt_map_const, Int.mul_zero]

/-- Subadditivity `S(f, h) ≤ S(f) + S(h) + 2 · W` (immediate corollary of `T4` with `g := ()`)! -/
theorem S_subadd_band {α β δ : Type} [DecidableEq β] [DecidableEq δ]
    (M : Nat) (L : Law α) (f : α → β) (h : α → δ) (hM : 0 < M) :
    S M L (fun a => (f a, h a)) ≤ S M L f + S M L h + 2 * (L.pts.length : Int) := by
  have hsub := submod_band M L f (fun _ => ()) h hM
  have h0 : S M L (fun _ => ()) = 0 := S_const_eq_zero M L () hM
  have hf : S M L (fun a => (f a, ())) = S M L f :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ => ⟨fun heq => (Prod.mk.inj heq).1, fun heq => Prod.ext heq rfl⟩)
  have hh : S M L (fun a => ((), h a)) = S M L h :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ => ⟨fun heq => (Prod.mk.inj heq).2, fun heq => Prod.ext rfl heq⟩)
  have hfh : S M L (fun a => (f a, (), h a)) = S M L (fun a => (f a, h a)) :=
    S_eq_of_iff M L _ _ (fun _ _ _ _ =>
      ⟨fun heq => Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2,
       fun heq => Prod.ext (Prod.mk.inj heq).1 (Prod.ext rfl (Prod.mk.inj heq).2)⟩)
  rw [h0, Int.add_zero, hf, hh, hfh] at hsub
  exact hsub

/-! ## 6. Exact Independent Product Law `Law.prod` (Zero Unproved Independence Axioms!) -/

/-- Exact independent product `L1 × L2` on `α × β`. -/
def Law.prod {α β : Type} (L1 : Law α) (L2 : Law β) : Law (α × β) where
  pts := L1.pts.flatMap (fun a => L2.pts.map (fun b => (a, b)))
  hpos := by
    have hlen : ∀ (xs : List α) (ys : List β),
        (xs.flatMap (fun a => ys.map (fun b => (a, b)))).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlen]
    exact Nat.mul_pos L1.hpos L2.hpos

theorem Law.prod_length {α β : Type} (L1 : Law α) (L2 : Law β) :
    (L1.prod L2).pts.length = L1.pts.length * L2.pts.length := by
  dsimp only [Law.prod]
  induction L1.pts with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem countEq_prod_fst {α β γ : Type} [DecidableEq γ]
    (xs : List α) (ys : List β) (f : α → γ) (c : γ) :
    countEq (xs.flatMap (fun a => ys.map (fun b => (a, b)))) (fun p => f p.1) c =
    countEq xs f c * ys.length := by
  induction xs with
  | nil => simp [countEq]
  | cons a rest ih =>
    simp only [List.flatMap_cons, countEq_append, ih, countEq_cons, Nat.add_mul]
    have hhead : countEq (ys.map (fun b => (a, b))) (fun p => f p.1) c =
        (if f a = c then 1 else 0) * ys.length := by
      clear ih
      induction ys with
      | nil => simp [countEq]
      | cons b rest' ihr =>
        simp only [List.map_cons, countEq_cons, ihr, List.length_cons]
        if hfa : f a = c then
          simp [hfa, Nat.add_comm]
        else
          simp [hfa]
    rw [hhead]

theorem countEq_prod_snd {α β γ : Type} [DecidableEq γ]
    (xs : List α) (ys : List β) (g : β → γ) (c : γ) :
    countEq (xs.flatMap (fun a => ys.map (fun b => (a, b)))) (fun p => g p.2) c =
    xs.length * countEq ys g c := by
  induction xs with
  | nil => simp [countEq]
  | cons a rest ih =>
    simp only [List.flatMap_cons, countEq_append, ih, List.length_cons]
    have hhead : countEq (ys.map (fun b => (a, b))) (fun p => g p.2) c = countEq ys g c := by
      clear ih
      induction ys with
      | nil => rfl
      | cons b rest' ihr => simp only [List.map_cons, countEq_cons, ihr]
    rw [hhead, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem countEq_prod_pair {α β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (xs : List α) (ys : List β) (f : α → γ) (g : β → δ) (c : γ) (d : δ) :
    countEq (xs.flatMap (fun a => ys.map (fun b => (a, b)))) (fun p => (f p.1, g p.2)) (c, d) =
    countEq xs f c * countEq ys g d := by
  induction xs with
  | nil => simp [countEq]
  | cons a rest ih =>
    simp only [List.flatMap_cons, countEq_append, ih, countEq_cons, Nat.add_mul]
    have hhead : countEq (ys.map (fun b => (a, b))) (fun p => (f p.1, g p.2)) (c, d) =
        (if f a = c then 1 else 0) * countEq ys g d := by
      clear ih
      induction ys with
      | nil => simp [countEq]
      | cons b rest' ihr =>
        simp only [List.map_cons, countEq_cons, ihr]
        if hfa : f a = c then
          if hgb : g b = d then simp [hfa, hgb] else simp [hfa, hgb]
        else
          have hne : ¬ (f a, g b) = (c, d) := fun heq => hfa (Prod.mk.inj heq).1
          simp [hfa, hne]
    rw [hhead]

private theorem sumInt_flatMap {α β : Type} (xs : List α) (F : α → List β) (ψ : β → Int) :
    sumInt ((xs.flatMap F).map ψ) = sumInt (xs.map (fun a => sumInt ((F a).map ψ))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons, ih]

/-- Exact marginal invariance on `L1 × L2` (first projection):
    `S M (L1.prod L2) (f ∘ Prod.fst) = L2.W · S M L1 f`! -/
theorem S_prod_fst {α β γ : Type} [DecidableEq γ]
    (M : Nat) (L1 : Law α) (L2 : Law β) (f : α → γ) (hM : 0 < M) :
    S M (L1.prod L2) (fun p => f p.1) = (L2.pts.length : Int) * S M L1 f := by
  unfold S
  rw [Law.prod_length]
  dsimp only [Law.prod]
  rw [sumInt_flatMap, ← sumInt_map_mul_left]
  apply sumInt_map_congr L1.pts
  intro a ha
  rw [List.map_map]
  have hcongr : sumInt (L2.pts.map
      ((fun p : α × β => flog M (L1.pts.length * L2.pts.length)
        (countEq (L1.pts.flatMap (fun x => L2.pts.map (fun y => (x, y)))) (fun q => f q.1) (f p.1))) ∘
       fun b => (a, b))) =
      sumInt (L2.pts.map (fun _ => flog M L1.pts.length (countEq L1.pts f (f a)))) := by
    apply sumInt_map_congr L2.pts
    intro _ _
    dsimp only [Function.comp]
    rw [countEq_prod_fst, Nat.mul_comm L1.pts.length L2.pts.length,
        Nat.mul_comm (countEq L1.pts f (f a)) L2.pts.length]
    exact flog_scale_eq M L1.pts.length (countEq L1.pts f (f a)) L2.pts.length
      hM L1.hpos (countEq_pos_of_mem ha) L2.hpos
  rw [hcongr, sumInt_map_const]

/-- Exact marginal invariance on `L1 × L2` (second projection):
    `S M (L1.prod L2) (g ∘ Prod.snd) = L1.W · S M L2 g`! -/
theorem S_prod_snd {α β γ : Type} [DecidableEq γ]
    (M : Nat) (L1 : Law α) (L2 : Law β) (g : β → γ) (hM : 0 < M) :
    S M (L1.prod L2) (fun p => g p.2) = (L1.pts.length : Int) * S M L2 g := by
  unfold S
  rw [Law.prod_length]
  dsimp only [Law.prod]
  rw [sumInt_flatMap]
  have hcongr : sumInt (L1.pts.map (fun a =>
      sumInt ((L2.pts.map (fun b => (a, b))).map (fun p =>
        flog M (L1.pts.length * L2.pts.length)
          (countEq (L1.pts.flatMap (fun x => L2.pts.map (fun y => (x, y)))) (fun q => g q.2) (g p.2)))))) =
      sumInt (L1.pts.map (fun _ =>
        sumInt (L2.pts.map (fun b => flog M L2.pts.length (countEq L2.pts g (g b)))))) := by
    apply sumInt_map_congr L1.pts
    intro _ _
    rw [List.map_map]
    apply sumInt_map_congr L2.pts
    intro b hb
    dsimp only [Function.comp]
    rw [countEq_prod_snd]
    exact flog_scale_eq M L2.pts.length (countEq L2.pts g (g b)) L1.pts.length
      hM L2.hpos (countEq_pos_of_mem hb) L1.hpos
  rw [hcongr, sumInt_map_const]

/-- Exact independence additivity band on `L1 × L2`:
    `S(f ∘ fst) + S(g ∘ snd) ≤ S(f ∘ fst, g ∘ snd) ≤ S(f ∘ fst) + S(g ∘ snd) + W1 · W2`! -/
theorem S_prod_pair_band {α β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (M : Nat) (L1 : Law α) (L2 : Law β) (f : α → γ) (g : β → δ) (hM : 0 < M) :
    S M (L1.prod L2) (fun p => f p.1) + S M (L1.prod L2) (fun p => g p.2) ≤
      S M (L1.prod L2) (fun p => (f p.1, g p.2)) ∧
    S M (L1.prod L2) (fun p => (f p.1, g p.2)) ≤
      S M (L1.prod L2) (fun p => f p.1) + S M (L1.prod L2) (fun p => g p.2) +
        ((L1.prod L2).pts.length : Int) := by
  have h1 := S_prod_fst M L1 L2 f hM
  have h2 := S_prod_snd M L1 L2 g hM
  -- Direct pointwise comparison on `(L1.prod L2).pts` using `countEq_prod_pair` + `L4`/`L5`!
  have hL : (L2.pts.length : Int) * S M L1 f + (L1.pts.length : Int) * S M L2 g =
      sumInt ((L1.prod L2).pts.map (fun p =>
        flog M L1.pts.length (countEq L1.pts f (f p.1)) +
        flog M L2.pts.length (countEq L2.pts g (g p.2)))) := by
    rw [sumInt_map_add]
    dsimp only [Law.prod]
    rw [sumInt_flatMap, sumInt_flatMap]
    have hA : sumInt (L1.pts.map (fun a =>
        sumInt ((L2.pts.map (fun b => (a, b))).map (fun p => flog M L1.pts.length (countEq L1.pts f (f p.1)))))) =
        (L2.pts.length : Int) * S M L1 f := by
      unfold S; rw [← sumInt_map_mul_left]
      apply sumInt_map_congr L1.pts
      intro a _
      rw [List.map_map]
      have hc := sumInt_map_congr L2.pts
        ((fun p : α × β => flog M L1.pts.length (countEq L1.pts f (f p.1))) ∘ fun b => (a, b))
        (fun _ => flog M L1.pts.length (countEq L1.pts f (f a))) (fun _ _ => rfl)
      rw [hc, sumInt_map_const]
    have hB : sumInt (L1.pts.map (fun a =>
        sumInt ((L2.pts.map (fun b => (a, b))).map (fun p => flog M L2.pts.length (countEq L2.pts g (g p.2)))))) =
        (L1.pts.length : Int) * S M L2 g := by
      unfold S
      have hc := sumInt_map_congr L1.pts
        (fun a => sumInt ((L2.pts.map (fun b => (a, b))).map (fun p => flog M L2.pts.length (countEq L2.pts g (g p.2)))))
        (fun _ => sumInt (L2.pts.map (fun b => flog M L2.pts.length (countEq L2.pts g (g b)))))
        (fun _ _ => by rw [List.map_map]; rfl)
      rw [hc, sumInt_map_const]
    rw [hA, hB]
  rw [h1, h2, hL]
  have hmem : ∀ p, p ∈ (L1.prod L2).pts → p.1 ∈ L1.pts ∧ p.2 ∈ L2.pts := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨a, ha, hb⟩
    rcases List.mem_map.mp hb with ⟨b, hb', hEq⟩
    rw [← hEq]
    exact ⟨ha, hb'⟩
  constructor
  · unfold S
    apply sumInt_map_le
    intro p hp
    rcases hmem p hp with ⟨hp1, hp2⟩
    rw [Law.prod_length]
    dsimp only [Law.prod]
    rw [countEq_prod_pair]
    exact flog_mul_ge M L1.pts.length (countEq L1.pts f (f p.1))
      L2.pts.length (countEq L2.pts g (g p.2))
      hM L1.hpos (countEq_pos_of_mem hp1) L2.hpos (countEq_pos_of_mem hp2)
  · have hW : ((L1.prod L2).pts.length : Int) = sumInt ((L1.prod L2).pts.map (fun _ => (1 : Int))) := by
      rw [sumInt_map_const, Int.mul_one]
    rw [hW, ← sumInt_map_add]
    unfold S
    apply sumInt_map_le
    intro p hp
    rcases hmem p hp with ⟨hp1, hp2⟩
    rw [Law.prod_length]
    dsimp only [Law.prod]
    rw [countEq_prod_pair]
    exact flog_mul_le M L1.pts.length (countEq L1.pts f (f p.1))
      L2.pts.length (countEq L2.pts g (g p.2))
      hM L1.hpos (countEq_pos_of_mem hp1) L2.hpos (countEq_pos_of_mem hp2)

end EntropyW10
