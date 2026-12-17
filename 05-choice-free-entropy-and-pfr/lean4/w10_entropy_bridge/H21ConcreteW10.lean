-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import GibbsW10
import EntropyW10
import FarkasTransferW10

/-!
# Module 8 (`H21ConcreteW10.lean`):
# End-to-End Concrete Proof of `Theorem H2-1` (`c = 1/2` in Sum-Version `O1-14`)
# Directly on `EntropyW10.S` Over the Explicit Joint Law `h21Join L π` (Concrete Finite-Law Instantiation)

Upgrades the free-variable LP template `FarkasTransferW10.concrete_theorem_H2_1_on_Law` to a
**fully instantiated theorem directly about `EntropyW10.S`** (with no free entropy variables and no
unverified Shannon row assumptions — taking only the explicit structural inputs below):
- abelian groups `G, H` (`[DecidableEq G] [DecidableEq H] [gG : AbelianGroup G] [gH : AbelianGroup H]`,
  using `ab_add_neg_cancel_left` and `ab_add_neg_cancel_right`),
- a group homomorphism `π : G → H` with explicit proof `hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b)`,
- a nonempty finite rational probability law `L : Law G` (`0 < L.pts.length`),
- a positive dyadic resolution `M : Nat` with `hM : 0 < M`.

On the explicit joint law `J := h21Join L π := (condJoin L π).prod L` carrying `((X1, Y1), X2)`
(where `X1, Y1` are conditionally independent copies of `L` given `π X1 = π Y1`, and `X2` is
an independent copy of `L`), proves via `FarkasTransferW10.farkas_transfer_concrete_entropy`
with Farkas weights `[2, 1, 1]` and concrete proven row slacks `[3, 5, 3]` (`totalWeightedSlack = 14`,
with `17 * W_J` also exported as a 1-line corollary):

  `(S M J (R1, Q1) - S M J X1) ≤ 2 * ((S M J S12 - S M J X1) - (S M J (π ∘ S12) - S M J Q1)) + 14 * W_J`

Dividing by `M * W_J > 0` yields the explicit dyadic rational bound:
  `𝔼[σ_M^+[X | π X]] ≤ 2 * (σ_M^+[X] - σ_M^+[π X]) + 14 / M` bits (for every `M ≥ 1`),
and sending `M → ∞` via `EntropyW10.cauchy_band` (`T7`) yields the exact Shannon `Theorem H2-1`!

100% pure `Init`-only Lean 4.34.1:
- ZERO Mathlib, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `native_decide`
  (`axioms ⊆ {propext, Quot.sound}`)
-/

namespace H21ConcreteW10

open FlogW10
open GibbsW10
open EntropyW10
open FarkasTransferW10

/-! ## 1. Pure List Summation Swap Helpers -/

private theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (fun y => f x y)))) =
    sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat_nil]
    rw [sumNat_map_congr ys _ (fun _ => 0) (fun _ _ => rfl), sumNat_map_const, Nat.mul_zero]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat_cons, ih, ← sumNat_map_add]

private theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt (xs.map (fun x => sumInt (ys.map (fun y => f x y)))) =
    sumInt (ys.map (fun y => sumInt (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumInt_nil]
    rw [sumInt_map_congr ys _ (fun _ => 0) (fun _ _ => rfl), sumInt_map_const, Int.mul_zero]
  | cons x rest ih =>
    simp only [List.map_cons, sumInt_cons, ih, ← sumInt_map_add]

private theorem sumNat_flatMap' {α β : Type} (xs : List α) (F : α → List β) (ψ : β → Nat) :
    sumNat ((xs.flatMap F).map ψ) = sumNat (xs.map (fun a => sumNat ((F a).map ψ))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons, ih]

private theorem sumInt_flatMap_h21 {α β : Type} (xs : List α) (F : α → List β) (ψ : β → Int) :
    sumInt ((xs.flatMap F).map ψ) = sumInt (xs.map (fun a => sumInt ((F a).map ψ))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumInt_append, List.map_cons, sumInt_cons, ih]

private theorem countEq_eq_sumNat {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (b : β) :
    countEq xs f b = sumNat (xs.map (fun a => if f a = b then 1 else 0)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [countEq_cons, List.map_cons, sumNat_cons, ih]

private theorem sumNat_filter_eq {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumNat ((xs.filter p).map f) = sumNat (xs.map (fun a => if p a = true then f a else 0)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons, List.map_cons, sumNat_cons]
    cases hp : p a with
    | true => simp [List.map_cons, sumNat_cons, ih]
    | false => simp [ih]

private theorem sumInt_filter_eq {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    sumInt ((xs.filter p).map f) = sumInt (xs.map (fun a => if p a = true then f a else 0)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons, List.map_cons, sumInt_cons]
    cases hp : p a with
    | true => simp [List.map_cons, sumInt_cons, ih]
    | false => simp [ih]

private theorem replicate_unit_flatMap_length' {α : Type} (k : Nat) (ys : List α) :
    ((List.replicate k ()).flatMap (fun _ => ys)).length = k * ys.length := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.length_append, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem replicate_unit_flatMap_sumNat {α : Type} (k : Nat) (ys : List α) (f : α → Nat) :
    sumNat (((List.replicate k ()).flatMap (fun _ => ys)).map f) = k * sumNat (ys.map f) := by
  induction k with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.map_append, sumNat_append, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem replicate_unit_flatMap_sumInt {α : Type} (k : Nat) (ys : List α) (f : α → Int) :
    sumInt (((List.replicate k ()).flatMap (fun _ => ys)).map f) = (k : Int) * sumInt (ys.map f) := by
  induction k with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.map_append, sumInt_append, ih]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem replicate_unit_flatMap_countEq' {α β : Type} [DecidableEq β]
    (k : Nat) (ys : List α) (f : α → β) (b : β) :
    countEq ((List.replicate k ()).flatMap (fun _ => ys)) f b = k * countEq ys f b := by
  induction k with
  | zero => simp [countEq]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatMap_cons, countEq_append, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-! ## 2. General Key-Conditioned Self-Join `condJoin` and `h21Join` -/

/-- One fiber block for `condJoin`: pairs `x` with every `y ∈ Lpts` sharing `k y = k x`,
    replicated `D_key / countEq Lpts k (k x)` times so every `x ∈ Lpts` has exact total mass `D_key`. -/
def keyFiberBlock {α κ : Type} [DecidableEq κ] (Lpts : List α) (k : α → κ) (D_key : Nat) (x : α) :
    List (α × α) :=
  let s := k x
  let fib := Lpts.filter (fun y => decide (k y = s))
  let mult := D_key / countEq Lpts k s
  (List.replicate mult ()).flatMap (fun _ => fib.map (fun y => (x, y)))

private theorem keyFiberBlock_length {α κ : Type} [DecidableEq κ]
    (Lpts : List α) (k : α → κ) (D_key : Nat) (x : α)
    (hdvd : countEq Lpts k (k x) ∣ D_key) :
    (keyFiberBlock Lpts k D_key x).length = D_key := by
  unfold keyFiberBlock
  rw [replicate_unit_flatMap_length', List.length_map]
  exact Nat.div_mul_cancel hdvd

/-- Exact conditional self-join `condJoin L k : Law (α × α)`:
    two copies `(X1, Y1)` of `L` conditionally independent given `k X1 = k Y1`. -/
def condJoin {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ) : Law (α × α) where
  pts :=
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    L.pts.flatMap (keyFiberBlock L.pts k D_key)
  hpos := by
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    have hD_pos : 0 < D_key := prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
    have hlen : ∀ (xs : List α),
        (∀ x, x ∈ xs → countEq L.pts k (k x) ∣ D_key) →
        (xs.flatMap (keyFiberBlock L.pts k D_key)).length = xs.length * D_key := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [keyFiberBlock_length L.pts k D_key x (hxs x (List.mem_cons_self ..)),
            ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    change 0 < (L.pts.flatMap (keyFiberBlock L.pts k D_key)).length
    rw [hlen L.pts (fun x hx => dvd_prodNat_of_mem hx)]
    exact Nat.mul_pos L.hpos hD_pos

/-- The explicit joint law `h21Join L π := (condJoin L π).prod L` on `((X1, Y1), X2)`. -/
def h21Join {G H : Type} [DecidableEq H] (L : Law G) (π : G → H) : Law ((G × G) × G) :=
  (condJoin L π).prod L

theorem condJoin_length {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    (condJoin L k).pts.length = L.pts.length * D_key := by
  intro D_key
  have hlen : ∀ (xs : List α),
      (∀ x, x ∈ xs → countEq L.pts k (k x) ∣ D_key) →
      (xs.flatMap (keyFiberBlock L.pts k D_key)).length = xs.length * D_key := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [keyFiberBlock_length L.pts k D_key x (hxs x (List.mem_cons_self ..)),
          ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact hlen L.pts (fun x hx => dvd_prodNat_of_mem hx)

theorem h21Join_length {G H : Type} [DecidableEq H] (L : Law G) (π : G → H) :
    let D_key := prodNat L.pts (fun x => countEq L.pts π (π x))
    (h21Join L π).pts.length = L.pts.length * D_key * L.pts.length := by
  intro D_key
  unfold h21Join
  rw [Law.prod_length, condJoin_length L π]

theorem condJoin_mem_props {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ)
    {p : α × α} (hp : p ∈ (condJoin L k).pts) :
    p.1 ∈ L.pts ∧ p.2 ∈ L.pts ∧ k p.1 = k p.2 := by
  dsimp only [condJoin] at hp
  rcases List.mem_flatMap.mp hp with ⟨x, hx, hp1⟩
  unfold keyFiberBlock at hp1
  rcases List.mem_flatMap.mp hp1 with ⟨_, _, hp2⟩
  rcases List.mem_map.mp hp2 with ⟨y, hy, hEq⟩
  rcases List.mem_filter.mp hy with ⟨hy_mem, hy_k⟩
  have hk : k y = k x := of_decide_eq_true hy_k
  rw [← hEq]
  exact ⟨hx, hy_mem, hk.symm⟩

theorem h21Join_mem_props {G H : Type} [DecidableEq H] (L : Law G) (π : G → H)
    {t : (G × G) × G} (ht : t ∈ (h21Join L π).pts) :
    t.1.1 ∈ L.pts ∧ t.1.2 ∈ L.pts ∧ t.2 ∈ L.pts ∧ π t.1.1 = π t.1.2 := by
  dsimp only [h21Join, Law.prod] at ht
  rcases List.mem_flatMap.mp ht with ⟨p, hp, ht1⟩
  rcases List.mem_map.mp ht1 with ⟨x2, hx2, hEq⟩
  rcases condJoin_mem_props L π hp with ⟨hx1, hy1, hpi⟩
  rw [← hEq]
  exact ⟨hx1, hy1, hx2, hpi⟩

/-! ## 3. Exact Count & Exchange Lemmas `J0`, `J1`, `J2`, `J3` (ZERO Slack!) -/

/-- Exact `sumNat` representation on `condJoin` as a symmetric double sum over `L.pts × L.pts`. -/
private theorem sumNat_condJoin_double {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ)
    (g : α × α → Nat) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    sumNat ((condJoin L k).pts.map g) =
    sumNat (L.pts.map (fun x =>
      sumNat (L.pts.map (fun y =>
        if k y = k x then (D_key / countEq L.pts k (k x)) * g (x, y) else 0)))) := by
  intro D_key
  dsimp only [condJoin]
  rw [sumNat_flatMap']
  apply sumNat_map_congr L.pts
  intro x _
  unfold keyFiberBlock
  rw [replicate_unit_flatMap_sumNat, List.map_map, sumNat_filter_eq, ← sumNat_map_mul_left]
  apply sumNat_map_congr L.pts
  intro y _
  if hky : k y = k x then
    simp [hky]; rfl
  else
    simp [hky]

private theorem sumInt_condJoin_double {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ)
    (g : α × α → Int) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    sumInt ((condJoin L k).pts.map g) =
    sumInt (L.pts.map (fun x =>
      sumInt (L.pts.map (fun y =>
        if k y = k x then ((D_key / countEq L.pts k (k x) : Nat) : Int) * g (x, y) else 0)))) := by
  intro D_key
  dsimp only [condJoin]
  rw [sumInt_flatMap_h21]
  apply sumInt_map_congr L.pts
  intro x _
  unfold keyFiberBlock
  rw [replicate_unit_flatMap_sumInt, List.map_map, sumInt_filter_eq, ← sumInt_map_mul_left]
  apply sumInt_map_congr L.pts
  intro y _
  if hky : k y = k x then
    simp [hky]; rfl
  else
    simp [hky]

/-- **`J3a` (Exact `sumNat` Exchange Symmetry on `condJoin`):**
    Swapping `(x, y) ↦ (y, x)` leaves every `sumNat` over `condJoin L k` identically unchanged! -/
theorem sumNat_condJoin_swap {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ)
    (g : α × α → Nat) :
    sumNat ((condJoin L k).pts.map (fun p => g (p.2, p.1))) = sumNat ((condJoin L k).pts.map g) := by
  rw [sumNat_condJoin_double, sumNat_condJoin_double, sumNat_swap]
  apply sumNat_map_congr L.pts
  intro y _
  apply sumNat_map_congr L.pts
  intro x _
  if hxy : k x = k y then
    have hL : (if k x = k y then (prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k y)) * g (y, x) else 0) =
        (prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k y)) * g (y, x) := by
      simp only [hxy, ite_true]
    have hR : (if k y = k x then (prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k x)) * g (y, x) else 0) =
        (prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k x)) * g (y, x) := by
      simp only [hxy.symm, ite_true]
    rw [hL, hR, hxy]
  else
    have hyx : k y ≠ k x := fun h => hxy h.symm
    simp only [hxy, hyx, ite_false]

/-- **`J3b` (Exact `sumInt` Exchange Symmetry on `condJoin`):** -/
theorem sumInt_condJoin_swap {α κ : Type} [DecidableEq κ] (L : Law α) (k : α → κ)
    (g : α × α → Int) :
    sumInt ((condJoin L k).pts.map (fun p => g (p.2, p.1))) = sumInt ((condJoin L k).pts.map g) := by
  rw [sumInt_condJoin_double, sumInt_condJoin_double, sumInt_swap]
  apply sumInt_map_congr L.pts
  intro y _
  apply sumInt_map_congr L.pts
  intro x _
  if hxy : k x = k y then
    have hL : (if k x = k y then ((prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k y) : Nat) : Int) * g (y, x) else 0) =
        ((prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k y) : Nat) : Int) * g (y, x) := by
      simp only [hxy, ite_true]
    have hR : (if k y = k x then ((prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k x) : Nat) : Int) * g (y, x) else 0) =
        ((prodNat L.pts (fun z => countEq L.pts k (k z)) / countEq L.pts k (k x) : Nat) : Int) * g (y, x) := by
      simp only [hxy.symm, ite_true]
    rw [hL, hR, hxy]
  else
    have hyx : k y ≠ k x := fun h => hxy h.symm
    simp only [hxy, hyx, ite_false]

/-- **`J3c` (Exact Count Exchange Symmetry on `h21Join`):**
    Swapping `X1 ↔ Y1` leaves `countEq` of EVERY observable `F` on `h21Join L π` identical! -/
theorem countEq_h21Join_swap {G H β : Type} [DecidableEq H] [DecidableEq β]
    (L : Law G) (π : G → H) (F : (G × G) × G → β) (b : β) :
    countEq (h21Join L π).pts (fun t => F ((t.1.2, t.1.1), t.2)) b =
    countEq (h21Join L π).pts F b := by
  rw [countEq_eq_sumNat, countEq_eq_sumNat]
  dsimp only [h21Join, Law.prod]
  rw [sumNat_flatMap', sumNat_flatMap']
  have hL : sumNat ((condJoin L π).pts.map (fun p =>
      sumNat ((L.pts.map (fun x2 => (p, x2))).map (fun t => if F ((t.1.2, t.1.1), t.2) = b then 1 else 0)))) =
      sumNat ((condJoin L π).pts.map (fun p =>
        sumNat (L.pts.map (fun x2 => if F ((p.2, p.1), x2) = b then 1 else 0)))) := by
    apply sumNat_map_congr (condJoin L π).pts
    intro p _; rw [List.map_map]; rfl
  have hR : sumNat ((condJoin L π).pts.map (fun p =>
      sumNat ((L.pts.map (fun x2 => (p, x2))).map (fun t => if F t = b then 1 else 0)))) =
      sumNat ((condJoin L π).pts.map (fun p =>
        sumNat (L.pts.map (fun x2 => if F (p, x2) = b then 1 else 0)))) := by
    apply sumNat_map_congr (condJoin L π).pts
    intro p _; rw [List.map_map]; rfl
  rw [hL, hR]
  exact sumNat_condJoin_swap L π (fun p => sumNat (L.pts.map (fun x2 => if F (p, x2) = b then 1 else 0)))

/-- **`J3` (`S_h21Join_swap_X1_Y1` — EXACT ENTROPY EXCHANGE SYMMETRY, ZERO SLACK!):**
    For EVERY observable `F : (G × G) × G → β`, swapping `X1 ↔ Y1` leaves `S M (h21Join L π) F`
    **IDENTICALLY UNCHANGED**! -/
theorem S_h21Join_swap_X1_Y1 {G H β : Type} [DecidableEq H] [DecidableEq β]
    (M : Nat) (L : Law G) (π : G → H) (F : (G × G) × G → β) :
    S M (h21Join L π) (fun t => F ((t.1.2, t.1.1), t.2)) = S M (h21Join L π) F := by
  let J := h21Join L π
  unfold S
  let φ : (G × G) × G → Int := fun t => flog M J.pts.length (countEq J.pts F (F t))
  have hstep1 : sumInt (J.pts.map (fun t =>
      flog M J.pts.length (countEq J.pts (fun r => F ((r.1.2, r.1.1), r.2)) (F ((t.1.2, t.1.1), t.2))))) =
      sumInt (J.pts.map (fun t => φ ((t.1.2, t.1.1), t.2))) := by
    apply sumInt_map_congr J.pts
    intro t _
    dsimp only [φ]
    rw [countEq_h21Join_swap L π F (F ((t.1.2, t.1.1), t.2))]
  rw [hstep1]
  change sumInt (((condJoin L π).pts.flatMap (fun p => L.pts.map (fun x2 => (p, x2)))).map
      (fun t => φ ((t.1.2, t.1.1), t.2))) =
    sumInt (((condJoin L π).pts.flatMap (fun p => L.pts.map (fun x2 => (p, x2)))).map φ)
  rw [sumInt_flatMap_h21, sumInt_flatMap_h21]
  have hL : sumInt ((condJoin L π).pts.map (fun p =>
      sumInt ((L.pts.map (fun x2 => (p, x2))).map (fun t => φ ((t.1.2, t.1.1), t.2))))) =
      sumInt ((condJoin L π).pts.map (fun p =>
        sumInt (L.pts.map (fun x2 => φ ((p.2, p.1), x2))))) := by
    apply sumInt_map_congr (condJoin L π).pts
    intro p _; rw [List.map_map]; rfl
  have hR : sumInt ((condJoin L π).pts.map (fun p =>
      sumInt ((L.pts.map (fun x2 => (p, x2))).map φ))) =
      sumInt ((condJoin L π).pts.map (fun p =>
        sumInt (L.pts.map (fun x2 => φ (p, x2))))) := by
    apply sumInt_map_congr (condJoin L π).pts
    intro p _; rw [List.map_map]; rfl
  rw [hL, hR]
  exact sumInt_condJoin_swap L π (fun p => sumInt (L.pts.map (fun x2 => φ (p, x2))))

/-- **`J0a` (Exact First-Coordinate Marginal Count on `condJoin`):** -/
theorem countEq_condJoin_fst {α κ β : Type} [DecidableEq κ] [DecidableEq β]
    (L : Law α) (k : α → κ) (f : α → β) (b : β) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    countEq (condJoin L k).pts (fun p => f p.1) b = countEq L.pts f b * D_key := by
  intro D_key
  have hblk : ∀ (x : α), countEq L.pts k (k x) ∣ D_key →
      countEq (keyFiberBlock L.pts k D_key x) (fun p => f p.1) b = (if f x = b then 1 else 0) * D_key := by
    intro x hdvd
    unfold keyFiberBlock
    rw [replicate_unit_flatMap_countEq']
    have hmap : ∀ (ys : List α),
        countEq (ys.map (fun y => (x, y))) (fun p => f p.1) b = (if f x = b then 1 else 0) * ys.length := by
      intro ys
      induction ys with
      | nil => simp [countEq]
      | cons y rest ih =>
        simp only [List.map_cons, countEq_cons, ih, List.length_cons]
        if hfx : f x = b then simp [hfx, Nat.add_comm] else simp [hfx]
    rw [hmap, ← Nat.mul_left_comm]
    have hlen : (L.pts.filter (fun y => decide (k y = k x))).length = countEq L.pts k (k x) := rfl
    rw [hlen, Nat.div_mul_cancel hdvd]
  have hgen : ∀ (xs : List α),
      (∀ x, x ∈ xs → countEq L.pts k (k x) ∣ D_key) →
      countEq (xs.flatMap (keyFiberBlock L.pts k D_key)) (fun p => f p.1) b = countEq xs f b * D_key := by
    intro xs hxs
    induction xs with
    | nil => simp [countEq]
    | cons x rest ih =>
      simp only [List.flatMap_cons, countEq_append, countEq_cons, Nat.add_mul]
      rw [hblk x (hxs x (List.mem_cons_self ..)), ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
  exact hgen L.pts (fun x hx => dvd_prodNat_of_mem hx)

/-- **`J0b` (Exact Second-Coordinate Marginal Count on `condJoin` — 1-line via `J3a`!):** -/
theorem countEq_condJoin_snd {α κ β : Type} [DecidableEq κ] [DecidableEq β]
    (L : Law α) (k : α → κ) (f : α → β) (b : β) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    countEq (condJoin L k).pts (fun p => f p.2) b = countEq L.pts f b * D_key := by
  intro D_key
  have hswap : countEq (condJoin L k).pts (fun p => f p.2) b =
      countEq (condJoin L k).pts (fun p => f p.1) b := by
    rw [countEq_eq_sumNat, countEq_eq_sumNat]
    exact sumNat_condJoin_swap L k (fun p => if f p.1 = b then 1 else 0)
  rw [hswap]
  exact countEq_condJoin_fst L k f b

/-- **`J0` (Exact Marginal Entropy Rescaling on `condJoin` and `h21Join`):** -/
theorem S_condJoin_fst {α κ β : Type} [DecidableEq κ] [DecidableEq β]
    (M : Nat) (L : Law α) (k : α → κ) (f : α → β) (hM : 0 < M) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    S M (condJoin L k) (fun p => f p.1) = (D_key : Int) * S M L f := by
  intro D_key
  have hD_pos : 0 < D_key := prodNat_pos L.pts _ (fun x hx => countEq_pos_of_mem hx)
  unfold S
  rw [condJoin_length L k]
  dsimp only [condJoin]
  rw [sumInt_flatMap_h21, ← sumInt_map_mul_left]
  apply sumInt_map_congr L.pts
  intro x hx
  have hdvd : countEq L.pts k (k x) ∣ D_key := dvd_prodNat_of_mem hx
  have hcongr : sumInt ((keyFiberBlock L.pts k D_key x).map (fun p =>
      flog M (L.pts.length * D_key)
        (countEq (L.pts.flatMap (keyFiberBlock L.pts k D_key)) (fun q => f q.1) (f p.1)))) =
      sumInt ((keyFiberBlock L.pts k D_key x).map (fun _ =>
        flog M L.pts.length (countEq L.pts f (f x)))) := by
    apply sumInt_map_congr (keyFiberBlock L.pts k D_key x)
    intro p hp
    have hp1 : p.1 = x := by
      unfold keyFiberBlock at hp
      rcases List.mem_flatMap.mp hp with ⟨_, _, hm⟩
      rcases List.mem_map.mp hm with ⟨_, _, hEq⟩
      rw [← hEq]
    rw [hp1]
    have hcnt : countEq (L.pts.flatMap (keyFiberBlock L.pts k D_key)) (fun q => f q.1) (f x) =
        countEq L.pts f (f x) * D_key := countEq_condJoin_fst L k f (f x)
    rw [hcnt, Nat.mul_comm L.pts.length D_key, Nat.mul_comm (countEq L.pts f (f x)) D_key]
    exact flog_scale_eq M L.pts.length (countEq L.pts f (f x)) D_key hM L.hpos (countEq_pos_of_mem hx) hD_pos
  rw [hcongr, sumInt_map_const, keyFiberBlock_length L.pts k D_key x hdvd]

theorem S_h21Join_eq_X1_X2 {G H β : Type} [DecidableEq H] [DecidableEq β]
    (M : Nat) (L : Law G) (π : G → H) (f : G → β) (hM : 0 < M) :
    S M (h21Join L π) (fun t => f t.1.1) = S M (h21Join L π) (fun t => f t.2) := by
  let D_key := prodNat L.pts (fun x => countEq L.pts π (π x))
  have h1 : S M (h21Join L π) (fun t => f t.1.1) = (L.pts.length : Int) * ((D_key : Int) * S M L f) := by
    unfold h21Join
    rw [S_prod_fst M (condJoin L π) L (fun p => f p.1) hM, S_condJoin_fst M L π f hM]
  have h2 : S M (h21Join L π) (fun t => f t.2) = ((L.pts.length * D_key : Nat) : Int) * S M L f := by
    unfold h21Join
    rw [S_prod_snd M (condJoin L π) L f hM, condJoin_length L π]
  rw [h1, h2, Int.natCast_mul, Int.mul_assoc]

theorem S_h21Join_eq_X1_Y1 {G H β : Type} [DecidableEq H] [DecidableEq β]
    (M : Nat) (L : Law G) (π : G → H) (f : G → β) :
    S M (h21Join L π) (fun t => f t.1.1) = S M (h21Join L π) (fun t => f t.1.2) :=
  (S_h21Join_swap_X1_Y1 M L π (fun t => f t.1.1)).symm

/-- **`J2a` (Exact Factoring of `(A(X1), Q1, g(Y1))` Counts on `condJoin`):** -/
theorem countEq_condJoin_pair_key {α κ β γ : Type} [DecidableEq κ] [DecidableEq β] [DecidableEq γ]
    (L : Law α) (k : α → κ) (f : α → β) (g : α → γ) (a : β) (q : κ) (b : γ) :
    let D_key := prodNat L.pts (fun x => countEq L.pts k (k x))
    countEq (condJoin L k).pts (fun p => ((f p.1, k p.1), g p.2)) ((a, q), b) =
    countEq L.pts (fun x => (f x, k x)) (a, q) *
      ((D_key / countEq L.pts k q) * countEq L.pts (fun y => (g y, k y)) (b, q)) := by
  intro D_key
  rw [countEq_eq_sumNat, sumNat_condJoin_double]
  have hfilt : ∀ (x : α),
      sumNat (L.pts.map (fun y =>
        if k y = k x then (D_key / countEq L.pts k (k x)) * (if ((f x, k x), g y) = ((a, q), b) then 1 else 0)
        else 0)) =
      (if (f x, k x) = (a, q) then 1 else 0) *
        ((D_key / countEq L.pts k q) * countEq L.pts (fun y => (g y, k y)) (b, q)) := by
    intro x
    if hfx : (f x, k x) = (a, q) then
      have hkx : k x = q := (Prod.mk.inj hfx).2
      simp only [hfx, ite_true, Nat.one_mul]
      rw [hkx, countEq_eq_sumNat L.pts (fun y => (g y, k y)) (b, q), ← sumNat_map_mul_left]
      apply sumNat_map_congr L.pts
      intro y _
      if hky : k y = q then
        if hgy : g y = b then
          simp [hky, hgy]
        else
          simp [hky, hgy]
      else
        have hne2 : (g y, k y) ≠ (b, q) := fun h => hky (Prod.mk.inj h).2
        simp [hky, hne2]
    else
      simp only [hfx, ite_false, Nat.zero_mul]
      have h0 : sumNat (L.pts.map (fun y =>
          if k y = k x then (D_key / countEq L.pts k (k x)) * (if ((f x, k x), g y) = ((a, q), b) then 1 else 0)
          else 0)) = sumNat (L.pts.map (fun _ => 0)) := by
        apply sumNat_map_congr L.pts
        intro y _
        have hne : ((f x, k x), g y) ≠ ((a, q), b) := fun h => hfx (Prod.mk.inj h).1
        simp [hne]
      rw [h0, sumNat_map_const, Nat.mul_zero]
  rw [sumNat_map_congr L.pts _ _ (fun x _ => hfilt x)]
  -- Pull out constant right factor:
  have hpull : ∀ (xs : List α) (c : Nat),
      sumNat (xs.map (fun x => (if (f x, k x) = (a, q) then 1 else 0) * c)) =
      sumNat (xs.map (fun x => if (f x, k x) = (a, q) then 1 else 0)) * c := by
    intro xs c
    induction xs with
    | nil => simp [sumNat]
    | cons x rest ih =>
      simp only [List.map_cons, sumNat_cons, ih, Nat.add_mul]
  rw [hpull, ← countEq_eq_sumNat]

/-- **`J2` (`countEq_h21Join_cond_indep` — EXACT CONDITIONAL INDEPENDENCE `Y1 ⊥ (X1, X2) | Q1`):**
    For EVERY observable `A : G × G → β` of `(X1, X2)`, EVERY observable `g : G → γ` of `Y1`,
    and EVERY `t ∈ (h21Join L π).pts` (where `a = A(t.1.1, t.2)`, `q = π t.1.1`, `b = g t.1.2`):
      `c((A, Q1), g ∘ Y1) * c(Q1) = c(A, Q1) * c(Q1, g ∘ Y1)`! -/
theorem countEq_h21Join_cond_indep {G H β γ : Type} [DecidableEq H] [DecidableEq β] [DecidableEq γ]
    (L : Law G) (π : G → H) (A : G × G → β) (g : G → γ)
    (a : β) (q : H) (b : γ)
    (hdvd : countEq L.pts π q ∣ prodNat L.pts (fun x => countEq L.pts π (π x))) :
    let J := h21Join L π
    countEq J.pts (fun t => ((A (t.1.1, t.2), π t.1.1), g t.1.2)) ((a, q), b) *
      countEq J.pts (fun t => π t.1.1) q =
    countEq J.pts (fun t => (A (t.1.1, t.2), π t.1.1)) (a, q) *
      countEq J.pts (fun t => (π t.1.1, g t.1.2)) (q, b) := by
  intro J
  let D_key := prodNat L.pts (fun x => countEq L.pts π (π x))
  let W_L := L.pts.length
  let S_A := sumNat (L.pts.map (fun x2 => countEq L.pts (fun x1 => (A (x1, x2), π x1)) (a, q)))
  let c_g := countEq L.pts (fun y => (g y, π y)) (b, q)
  -- Helper: slice `countEq (C.prod L) F v` by `x2 ∈ L.pts` via `sumNat_swap`:
  have hslice : ∀ {δ : Type} [DecidableEq δ] (F : (G × G) × G → δ) (v : δ),
      countEq J.pts F v = sumNat (L.pts.map (fun x2 => countEq (condJoin L π).pts (fun p => F (p, x2)) v)) := by
    intro δ _ F v
    rw [countEq_eq_sumNat]
    dsimp only [J, h21Join, Law.prod]
    rw [sumNat_flatMap']
    have h1 : sumNat ((condJoin L π).pts.map (fun p =>
        sumNat ((L.pts.map (fun x2 => (p, x2))).map (fun t => if F t = v then 1 else 0)))) =
        sumNat ((condJoin L π).pts.map (fun p => sumNat (L.pts.map (fun x2 => if F (p, x2) = v then 1 else 0)))) := by
      apply sumNat_map_congr (condJoin L π).pts
      intro p _; rw [List.map_map]; rfl
    rw [h1, sumNat_swap]
    apply sumNat_map_congr L.pts
    intro x2 _
    rw [countEq_eq_sumNat]
  -- 1. Evaluate `c((A, Q1), g ∘ Y1)`:
  have hc1 : countEq J.pts (fun t => ((A (t.1.1, t.2), π t.1.1), g t.1.2)) ((a, q), b) =
      S_A * ((D_key / countEq L.pts π q) * c_g) := by
    rw [hslice]
    have hcongr : sumNat (L.pts.map (fun x2 =>
        countEq (condJoin L π).pts (fun p => ((A (p.1, x2), π p.1), g p.2)) ((a, q), b))) =
        sumNat (L.pts.map (fun x2 =>
          countEq L.pts (fun x1 => (A (x1, x2), π x1)) (a, q) * ((D_key / countEq L.pts π q) * c_g))) := by
      apply sumNat_map_congr L.pts
      intro x2 _
      exact countEq_condJoin_pair_key L π (fun x1 => A (x1, x2)) g a q b
    rw [hcongr]
    have hpull : ∀ (xs : List G) (f' : G → Nat) (c : Nat),
        sumNat (xs.map (fun x => f' x * c)) = sumNat (xs.map f') * c := by
      intro xs f' c
      induction xs with
      | nil => simp [sumNat]
      | cons x rest ih => simp only [List.map_cons, sumNat_cons, ih, Nat.add_mul]
    exact hpull L.pts _ _
  -- 2. Evaluate `c(Q1)`:
  have hc2 : countEq J.pts (fun t => π t.1.1) q = countEq L.pts π q * D_key * W_L := by
    dsimp only [J, h21Join, Law.prod]
    rw [countEq_prod_fst (condJoin L π).pts L.pts (fun p => π p.1) q, countEq_condJoin_fst L π π q]
  -- 3. Evaluate `c(A, Q1)`:
  have hc3 : countEq J.pts (fun t => (A (t.1.1, t.2), π t.1.1)) (a, q) = S_A * D_key := by
    rw [hslice]
    have hcongr : sumNat (L.pts.map (fun x2 =>
        countEq (condJoin L π).pts (fun p => (A (p.1, x2), π p.1)) (a, q))) =
        sumNat (L.pts.map (fun x2 => countEq L.pts (fun x1 => (A (x1, x2), π x1)) (a, q) * D_key)) := by
      apply sumNat_map_congr L.pts
      intro x2 _
      exact countEq_condJoin_fst L π (fun x1 => (A (x1, x2), π x1)) (a, q)
    rw [hcongr]
    have hpull : ∀ (xs : List G) (f' : G → Nat) (c : Nat),
        sumNat (xs.map (fun x => f' x * c)) = sumNat (xs.map f') * c := by
      intro xs f' c
      induction xs with
      | nil => simp [sumNat]
      | cons x rest ih => simp only [List.map_cons, sumNat_cons, ih, Nat.add_mul]
    exact hpull L.pts _ _
  -- 4. Evaluate `c(Q1, g ∘ Y1)` (using `π p.1 = π p.2` on `condJoin` -> same as `(g p.2, π p.2)`!):
  have hc4 : countEq J.pts (fun t => (π t.1.1, g t.1.2)) (q, b) = c_g * D_key * W_L := by
    dsimp only [J, h21Join, Law.prod]
    rw [countEq_prod_fst (condJoin L π).pts L.pts (fun p => (π p.1, g p.2)) (q, b)]
    have heq_cnt : countEq (condJoin L π).pts (fun p => (π p.1, g p.2)) (q, b) =
        countEq (condJoin L π).pts (fun p => (g p.2, π p.2)) (b, q) := by
      apply countEq_eq_of_iff
      intro p hp
      have hpi := (condJoin_mem_props L π hp).2.2
      constructor
      · intro h; exact Prod.ext (Prod.mk.inj h).2 (hpi.symm.trans (Prod.mk.inj h).1)
      · intro h; exact Prod.ext (hpi.trans (Prod.mk.inj h).2) (Prod.mk.inj h).1
    rw [heq_cnt, countEq_condJoin_snd L π (fun y => (g y, π y)) (b, q)]
  -- Combine all 4 identities and cancel `(D_key / c_π(q)) * c_π(q) = D_key`!
  rw [hc1, hc2, hc3, hc4]
  have hcan : D_key / countEq L.pts π q * countEq L.pts π q = D_key := Nat.div_mul_cancel hdvd
  calc S_A * (D_key / countEq L.pts π q * c_g) * (countEq L.pts π q * D_key * W_L)
      = S_A * c_g * ((D_key / countEq L.pts π q * countEq L.pts π q) * D_key * W_L) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = S_A * c_g * (D_key * D_key * W_L) := by rw [hcan]
    _ = S_A * D_key * (c_g * D_key * W_L) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- **`J2b` (EXACT ZERO-SLACK CONDITIONAL ENTROPY DROP FROM `J2`):**
    `Scond M J (A(X1, X2), Q1) (g ∘ Y1) = Scond M J Q1 (g ∘ Y1)` identically! -/
theorem Scond_h21Join_cond_indep {G H β γ : Type} [DecidableEq H] [DecidableEq β] [DecidableEq γ]
    (M : Nat) (L : Law G) (π : G → H) (A : G × G → β) (g : G → γ) (hM : 0 < M) :
    let J := h21Join L π
    Scond M J (fun t => (A (t.1.1, t.2), π t.1.1)) (fun t => g t.1.2) =
    Scond M J (fun t => π t.1.1) (fun t => g t.1.2) := by
  intro J
  unfold Scond
  apply sumInt_map_congr J.pts
  intro t ht
  have ht1 : t.1.1 ∈ L.pts := (h21Join_mem_props L π ht).1
  have hdvd : countEq L.pts π (π t.1.1) ∣ prodNat L.pts (fun x => countEq L.pts π (π x)) :=
    dvd_prodNat_of_mem ht1
  have hind := countEq_h21Join_cond_indep L π A g (A (t.1.1, t.2)) (π t.1.1) (g t.1.2) hdvd
  let cAQ := countEq J.pts (fun r => (A (r.1.1, r.2), π r.1.1)) (A (t.1.1, t.2), π t.1.1)
  let cAQg := countEq J.pts (fun r => ((A (r.1.1, r.2), π r.1.1), g r.1.2)) ((A (t.1.1, t.2), π t.1.1), g t.1.2)
  let cQ := countEq J.pts (fun r => π r.1.1) (π t.1.1)
  let cQg := countEq J.pts (fun r => (π r.1.1, g r.1.2)) (π t.1.1, g t.1.2)
  have hcAQ : 0 < cAQ := countEq_pos_of_mem ht
  have hcAQg : 0 < cAQg := countEq_pos_of_mem ht
  have hcQ : 0 < cQ := countEq_pos_of_mem ht
  have hcQg : 0 < cQg := countEq_pos_of_mem ht
  have hL : flog M cAQ cAQg = flog M (cQ * cAQ) (cQ * cAQg) :=
    (flog_scale_eq M cAQ cAQg cQ hM hcAQ hcAQg hcQ).symm
  have hR : flog M cQ cQg = flog M (cAQ * cQ) (cAQ * cQg) :=
    (flog_scale_eq M cQ cQg cAQ hM hcQ hcQg hcAQ).symm
  change flog M cAQ cAQg = flog M cQ cQg
  rw [hL, hR, Nat.mul_comm cQ cAQ, Nat.mul_comm cQ cAQg]
  have hind' : cAQg * cQ = cAQ * cQg := hind
  rw [hind']

/-! ## 4. Concrete Instantiated `Theorem H2-1` on `h21Join L π` via `T6` (`14 * W_J` Sharp Slack!) -/

-- Same 7 variables & `[2, 1, 1]` weights as `FarkasTransferW10.h2ThmTarget`, now with concrete
-- proven slacks `[3, 5, 3]` -> `totalWeightedSlack = 2*3 + 5 + 3 = 14` (strictly better than 17)!

def h2GenuineTarget : LinRow := [⟨5, 1⟩, ⟨0, 1⟩, ⟨2, -2⟩, ⟨3, 2⟩, ⟨1, -2⟩]

def h2GenuineUbRows : List SlackedUbRow := [
  -- Row 1 (wt 2, concrete slack 3): S(S12, Q1, Q2) + S(QS) - S(S12) - 2*S(Q1) ≤ 3 * W_J
  ⟨2, 3, [⟨4, 1⟩, ⟨3, 1⟩, ⟨2, -1⟩, ⟨1, -2⟩]⟩,
  -- Row 2 (wt 1, concrete slack 5): S(T, Q1, Q2) + S(X1) + S(Q1) - 2*S(S12, Q1, Q2) ≤ 5 * W_J
  ⟨1, 5, [⟨6, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨4, -2⟩]⟩,
  -- Row 3 (wt 1, concrete slack 3): S(R1, Q1) + S(Q1) - S(T, Q1, Q2) ≤ 3 * W_J
  ⟨1, 3, [⟨5, 1⟩, ⟨1, 1⟩, ⟨6, -1⟩]⟩
]

/-- Pure `[]` kernel certification of the genuine concrete 3-row `Theorem H2-1` Farkas dual
    (`weights = [2, 1, 1]`, `gcd = 1`, `totalWeightedSlack = 14`)! -/
theorem h2Genuine_farkas_cert :
    verifySlackedFarkas h2GenuineTarget h2GenuineUbRows [] = true ∧
    totalWeightedSlack h2GenuineUbRows = 14 :=
  ⟨rfl, rfl⟩

/-- **CONCRETE END-TO-END `Theorem H2-1` DIRECTLY ON `EntropyW10.S` (EXPLICIT `14 / M` DYADIC BOUND):**
    Given abelian groups `G, H` (`[DecidableEq G] [DecidableEq H] [gG : AbelianGroup G] [gH : AbelianGroup H]`,
    using `ab_add_neg_cancel_left` / `ab_add_neg_cancel_right`), a group homomorphism `π : G → H` with
    `hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b)`, a nonempty finite law `L : Law G`, and a
    dyadic resolution `M : Nat` with `hM : 0 < M`, on the explicit joint law `J := h21Join L π` (`((X1, Y1), X2)`),
    with no assumed entropy inequalities or free entropy variables:
      `(S M J (R1, Q1) - S M J X1) ≤ 2 * ((S M J S12 - S M J X1) - (S M J (π ∘ S12) - S M J Q1)) + 14 * W_J`
    (equivalently `𝔼[σ_M^+[X | π X]] ≤ 2 * (σ_M^+[X] - σ_M^+[π X]) + 14 / M` bits). -/
theorem concrete_theorem_H2_1_genuine_on_Law {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : AbelianGroup G] [gH : AbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b))
    (M : Nat) (L : Law G) (hM : 0 < M) :
    let J := h21Join L π
    let X1 : (G × G) × G → G := fun t => t.1.1
    let Y1 : (G × G) × G → G := fun t => t.1.2
    let X2 : (G × G) × G → G := fun t => t.2
    let Q1 : (G × G) × G → H := fun t => π (X1 t)
    let S12 : (G × G) × G → G := fun t => gG.add (X1 t) (X2 t)
    let R1 : (G × G) × G → G := fun t => gG.add (X1 t) (Y1 t)
    (S M J (fun t => (R1 t, Q1 t)) - S M J X1) ≤
      2 * ((S M J S12 - S M J X1) - (S M J (fun t => π (S12 t)) - S M J Q1)) +
      14 * (J.pts.length : Int) := by
  intro J X1 Y1 X2 Q1 S12 R1
  let Q2  : (G × G) × G → H := fun t => π (X2 t)
  let QS  : (G × G) × G → H := fun t => π (S12 t)
  let Sy2 : (G × G) × G → G := fun t => gG.add (Y1 t) (X2 t)
  let T   : (G × G) × G → G := fun t => gG.add (R1 t) (X2 t)
  have hQ_eq : S M J Q2 = S M J Q1 := (S_h21Join_eq_X1_X2 M L π π hM).symm
  have hX_eq12 : S M J X2 = S M J X1 := (S_h21Join_eq_X1_X2 M L π id hM).symm
  have hX_eq1Y : S M J Y1 = S M J X1 := (S_h21Join_eq_X1_Y1 M L π id).symm
  -- Wire the 7 concrete `S M J` values directly into `T6`:
  let v : Nat → Int := fun i =>
    match i with
    | 0 => S M J X1
    | 1 => S M J Q1
    | 2 => S M J S12
    | 3 => S M J QS
    | 4 => S M J (fun t => (S12 t, Q1 t, Q2 t))
    | 5 => S M J (fun t => (R1 t, Q1 t))
    | 6 => S M J (fun t => (T t, Q1 t, Q2 t))
    | _ => 0
  have hT6 := farkas_transfer_concrete_entropy M J h2GenuineTarget h2GenuineUbRows [] v
    h2Genuine_farkas_cert.1 ?_ (fun _ h => by cases h)
  · rw [h2Genuine_farkas_cert.2] at hT6
    change 1 * S M J (fun t => (R1 t, Q1 t)) +
      (1 * S M J X1 + (-2 * S M J S12 + (2 * S M J (fun t => π (S12 t)) + (-2 * S M J Q1 + 0)))) ≤
      14 * (J.pts.length : Int) at hT6
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- ================= ROW 1 (slack 3 * W_J) =================
      -- `submod_band` on `f = S12`, `g = QS`, `h = (Q1, Q2)`:
      have hsub := submod_band M J S12 QS (fun t => (Q1 t, Q2 t)) hM
      have h1 : S M J (fun t => (S12 t, QS t)) = S M J S12 :=
        S_det_add M J S12 π
      have h2 : S M J (fun t => (QS t, (Q1 t, Q2 t))) = S M J (fun t => (Q1 t, Q2 t)) :=
        S_eq_of_iff M J _ _ (fun a b _ _ => by
          constructor
          · intro h; exact (Prod.mk.inj h).2
          · intro h
            have hq1 := (Prod.mk.inj h).1; have hq2 := (Prod.mk.inj h).2
            refine Prod.ext ?_ h
            dsimp only [QS, S12, Q1, Q2] at *
            rw [hπ, hπ, hq1, hq2])
      have h3 : S M J (fun t => (S12 t, QS t, (Q1 t, Q2 t))) = S M J (fun t => (S12 t, Q1 t, Q2 t)) :=
        S_eq_of_iff M J _ _ (fun a b _ _ => by
          constructor
          · intro h
            exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
          · intro h
            have hs := (Prod.mk.inj h).1; have hq := (Prod.mk.inj h).2
            exact Prod.ext hs (Prod.ext (by dsimp only [QS]; rw [hs]) hq))
      rw [h1, h2, h3] at hsub
      -- `S(Q1, Q2) ≤ S(Q1) + S(Q2) + W_J = 2 * S(Q1) + W_J` via `S_prod_pair_band.2`!
      have hQ12 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) π hM).2
      change S M J (fun t => (Q1 t, Q2 t)) ≤ S M J Q1 + S M J Q2 + (J.pts.length : Int) at hQ12
      rw [hQ_eq] at hQ12
      change 1 * S M J (fun t => (S12 t, Q1 t, Q2 t)) +
        (1 * S M J QS + (-1 * S M J S12 + (-2 * S M J Q1 + 0))) ≤ 3 * (J.pts.length : Int)
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · -- ================= ROW 2 (slack 5 * W_J) =================
        -- Step 2a: `submod_band` on `f = (S12, Y1)`, `g = (T, Q1, Q2)`, `h = (Sy2, X1)`!
        have hsub := submod_band M J (fun t => (S12 t, Y1 t)) (fun t => (T t, Q1 t, Q2 t))
          (fun t => (Sy2 t, X1 t)) hM
        have hfg : S M J (fun t => ((S12 t, Y1 t), (T t, Q1 t, Q2 t))) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hY := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hQ := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact Prod.ext (Prod.ext hS hQ) hY
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hQ := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hY := (Prod.mk.inj h).2
              refine Prod.ext (Prod.ext hS hY) (Prod.ext ?_ hQ)
              dsimp only [T, R1, S12] at *
              calc gG.add (gG.add (X1 b) (Y1 b)) (X2 b)
                  = gG.add (gG.add (X1 b) (X2 b)) (Y1 b) := by
                      rw [gG.add_assoc, gG.add_comm (Y1 b) (X2 b), ← gG.add_assoc]
                _ = gG.add (gG.add (X1 a) (X2 a)) (Y1 a) := by rw [hS, hY]
                _ = gG.add (gG.add (X1 a) (Y1 a)) (X2 a) := by
                      rw [gG.add_assoc, gG.add_comm (X2 a) (Y1 a), ← gG.add_assoc])
        have hgh : S M J (fun t => ((T t, Q1 t, Q2 t), (Sy2 t, X1 t))) =
            S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hQ := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hSy := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hX := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact Prod.ext (Prod.ext hSy hQ) hX
            · intro h
              have hSy := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hQ  := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hX  := (Prod.mk.inj h).2
              refine Prod.ext (Prod.ext ?_ hQ) (Prod.ext hSy hX)
              dsimp only [T, R1, Sy2] at *
              calc gG.add (gG.add (X1 b) (Y1 b)) (X2 b)
                  = gG.add (X1 b) (gG.add (Y1 b) (X2 b)) := gG.add_assoc _ _ _
                _ = gG.add (X1 a) (gG.add (Y1 a) (X2 a)) := by rw [hX, hSy]
                _ = gG.add (gG.add (X1 a) (Y1 a)) (X2 a) := (gG.add_assoc _ _ _).symm)
        have hfgh : S M J (fun t => ((S12 t, Y1 t), (T t, Q1 t, Q2 t), (Sy2 t, X1 t))) = S M J id :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have hS := (Prod.mk.inj (Prod.mk.inj h).1).1
              have hY := (Prod.mk.inj (Prod.mk.inj h).1).2
              have hX := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
              have hX2 : X2 b = X2 a := by
                have hc := congrArg (fun z => gG.add z (gG.neg (X1 b))) hS
                dsimp only [S12] at hc
                rw [ab_add_neg_cancel_left, hX, ab_add_neg_cancel_left] at hc
                exact hc
              exact Prod.ext (Prod.ext hX hY) hX2
            · intro h
              have hba : b = a := h
              rw [hba])
        rw [hfg, hgh, hfgh] at hsub
        -- Step 2b: Exact exchange symmetry `J3` gives `S((Sy2, Q1, Q2), X1) = S((S12, Q1, Q2), Y1)`!
        have hsym : S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) := by
          have hpi_eq : S M J (fun t => ((Sy2 t, Q1 t, Q2 t), X1 t)) =
              S M J (fun t => ((gG.add t.1.2 t.2, π t.1.2, π t.2), t.1.1)) :=
            S_eq_of_iff M J _ _ (fun a b ha hb => by
              have hpa := (h21Join_mem_props L π ha).2.2.2
              have hpb := (h21Join_mem_props L π hb).2.2.2
              dsimp only [Sy2, Q1, Q2, X1, Y1, X2]
              rw [hpa, hpb])
          rw [hpi_eq]
          exact S_h21Join_swap_X1_Y1 M L π (fun t => ((S12 t, Q1 t, Q2 t), Y1 t))
        rw [hsym] at hsub
        -- Step 2c: Bound `S((S12, Q1, Q2), Y1) ≤ S(S12, Q1, Q2) + S(X1) - S(Q1) + 1 * W_J` via `chain_band` + `J2`!
        have hchA := (chain_band M J (fun t => ((S12 t, Q2 t), Q1 t)) Y1 hM).2
        have hperm1 : S M J (fun t => (((S12 t, Q2 t), Q1 t), Y1 t)) =
            S M J (fun t => ((S12 t, Q1 t, Q2 t), Y1 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              have h1 := (Prod.mk.inj h).1; have hY := (Prod.mk.inj h).2
              have hS := (Prod.mk.inj (Prod.mk.inj h1).1).1
              have hQ2 := (Prod.mk.inj (Prod.mk.inj h1).1).2
              have hQ1 := (Prod.mk.inj h1).2
              exact Prod.ext (Prod.ext hS (Prod.ext hQ1 hQ2)) hY
            · intro h
              have h1 := (Prod.mk.inj h).1; have hY := (Prod.mk.inj h).2
              have hS := (Prod.mk.inj h1).1
              have hQ1 := (Prod.mk.inj (Prod.mk.inj h1).2).1
              have hQ2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
              exact Prod.ext (Prod.ext (Prod.ext hS hQ2) hQ1) hY)
        have hperm2 : S M J (fun t => ((S12 t, Q2 t), Q1 t)) = S M J (fun t => (S12 t, Q1 t, Q2 t)) :=
          S_eq_of_iff M J _ _ (fun a b _ _ => by
            constructor
            · intro h
              exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
                (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj h).1).2)
            · intro h
              exact Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
                (Prod.mk.inj (Prod.mk.inj h).2).1)
        have hJ2 := Scond_h21Join_cond_indep M L π (fun p => (gG.add p.1 p.2, π p.2)) id hM
        have hchQ := (chain_band M J Q1 Y1 hM).1
        have hQY : S M J (fun t => (Q1 t, Y1 t)) = S M J Y1 :=
          S_eq_of_iff M J _ _ (fun a b ha hb => by
            have hpa := (h21Join_mem_props L π ha).2.2.2
            have hpb := (h21Join_mem_props L π hb).2.2.2
            constructor
            · intro h; exact (Prod.mk.inj h).2
            · intro h
              refine Prod.ext ?_ h
              dsimp only [Q1, X1, Y1] at *
              rw [hpa, hpb, h])
        rw [hQY, hX_eq1Y] at hchQ
        rw [hperm1, hperm2] at hchA
        change Scond M J (fun t => ((S12 t, Q2 t), Q1 t)) Y1 = Scond M J Q1 Y1 at hJ2
        rw [hJ2] at hchA
        -- Step 2d: Lower bound `3 * S(X1) - S(Q1) ≤ S(id) + 1 * W_J` via `J1` + `J2`!
        have hJ1_id := (S_prod_pair_band M (condJoin L π) L id id hM).1
        change S M J Prod.fst + S M J X2 ≤ S M J id at hJ1_id
        have hXY_lb : S M J X1 + S M J Y1 ≤ S M J Prod.fst + S M J Q1 + (J.pts.length : Int) := by
          have h1W : (J.pts.length : Int) = sumInt (J.pts.map (fun _ => (1 : Int))) := by
            rw [sumInt_map_const, Int.mul_one]
          unfold S
          rw [h1W, ← sumInt_map_add, ← sumInt_map_add, ← sumInt_map_add]
          apply sumInt_map_le
          intro t ht
          have ht1 : t.1.1 ∈ L.pts := (h21Join_mem_props L π ht).1
          have hdvd : countEq L.pts π (π t.1.1) ∣ prodNat L.pts (fun x => countEq L.pts π (π x)) :=
            dvd_prodNat_of_mem ht1
          have hind := countEq_h21Join_cond_indep L π (fun p => p.1) id t.1.1 (π t.1.1) t.1.2 hdvd
          change countEq J.pts (fun r => ((r.1.1, π r.1.1), r.1.2)) ((t.1.1, π t.1.1), t.1.2) *
              countEq J.pts Q1 (Q1 t) =
            countEq J.pts (fun r => (r.1.1, π r.1.1)) (t.1.1, π t.1.1) *
              countEq J.pts (fun r => (π r.1.1, r.1.2)) (π t.1.1, t.1.2) at hind
          have hc_eq1 : countEq J.pts (fun r => ((r.1.1, π r.1.1), r.1.2)) ((t.1.1, π t.1.1), t.1.2) =
              countEq J.pts Prod.fst t.1 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r _ => by
              constructor
              · intro h; exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2
              · intro h
                have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                exact Prod.ext (Prod.ext h1 (congrArg π h1)) h2)
          have hc_eq2 : countEq J.pts (fun r => (r.1.1, π r.1.1)) (t.1.1, π t.1.1) =
              countEq J.pts X1 t.1.1 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r _ =>
              ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (congrArg π h)⟩)
          have hc_eq3 : countEq J.pts (fun r => (π r.1.1, r.1.2)) (π t.1.1, t.1.2) =
              countEq J.pts Y1 t.1.2 :=
            countEq_eq_of_iff J.pts _ _ _ _ (fun r hr => by
              have hpt := (h21Join_mem_props L π ht).2.2.2
              have hpr := (h21Join_mem_props L π hr).2.2.2
              constructor
              · intro h; exact (Prod.mk.inj h).2
              · intro h; dsimp only [Y1] at h; exact Prod.ext (by rw [hpr, hpt, h]) h)
          rw [hc_eq1, hc_eq2, hc_eq3] at hind
          have hL4 := flog_mul_ge M J.pts.length (countEq J.pts X1 t.1.1)
            J.pts.length (countEq J.pts Y1 t.1.2)
            hM J.hpos (countEq_pos_of_mem ht) J.hpos (countEq_pos_of_mem ht)
          have hL5 := flog_mul_le M J.pts.length (countEq J.pts Prod.fst t.1)
            J.pts.length (countEq J.pts Q1 (Q1 t))
            hM J.hpos (countEq_pos_of_mem ht) J.hpos (countEq_pos_of_mem ht)
          change countEq J.pts Prod.fst t.1 * countEq J.pts Q1 (Q1 t) =
            countEq J.pts X1 t.1.1 * countEq J.pts Y1 t.1.2 at hind
          rw [← hind] at hL4
          exact Int.le_trans hL4 hL5
        change 1 * S M J (fun t => (T t, Q1 t, Q2 t)) +
          (1 * S M J X1 + (1 * S M J Q1 + (-2 * S M J (fun t => (S12 t, Q1 t, Q2 t)) + 0))) ≤
          5 * (J.pts.length : Int)
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · -- ================= ROW 3 (slack 3 * W_J) =================
          -- Clean `submod_band` (`T4`, 2W) + `S_prod_pair_band` (`J1`, 1W) — ZERO extra `Scond`!
          have hsub := submod_band M J T (fun t => (Q1 t, Q2 t)) X2 hM
          have hfg : S M J (fun t => (T t, (Q1 t, Q2 t))) = S M J (fun t => (T t, Q1 t, Q2 t)) := rfl
          have hgh : S M J (fun t => ((Q1 t, Q2 t), X2 t)) = S M J (fun t => (Q1 t, X2 t)) :=
            S_eq_of_iff M J _ _ (fun a b _ _ => by
              constructor
              · intro h; exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2
              · intro h
                have hq1 := (Prod.mk.inj h).1; have hx2 := (Prod.mk.inj h).2
                exact Prod.ext (Prod.ext hq1 (by dsimp only [Q2]; rw [hx2])) hx2)
          have hfgh : S M J (fun t => (T t, (Q1 t, Q2 t), X2 t)) = S M J (fun t => ((R1 t, Q1 t), X2 t)) :=
            S_eq_of_iff M J _ _ (fun a b _ _ => by
              constructor
              · intro h
                have hT := (Prod.mk.inj h).1
                have hq1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1
                have hx2 := (Prod.mk.inj (Prod.mk.inj h).2).2
                have hR1 : R1 b = R1 a := by
                  have hc := congrArg (fun z => gG.add z (gG.neg (X2 b))) hT
                  dsimp only [T] at hc
                  rw [ab_add_neg_cancel_right, hx2, ab_add_neg_cancel_right] at hc
                  exact hc
                exact Prod.ext (Prod.ext hR1 hq1) hx2
              · intro h
                have hR1 := (Prod.mk.inj (Prod.mk.inj h).1).1
                have hq1 := (Prod.mk.inj (Prod.mk.inj h).1).2
                have hx2 := (Prod.mk.inj h).2
                exact Prod.ext (by dsimp only [T]; rw [hR1, hx2])
                  (Prod.ext (Prod.ext hq1 (by dsimp only [Q2]; rw [hx2])) hx2))
          rw [hfg, hgh, hfgh] at hsub
          -- Exact independence lower bounds (0 slack!) & upper bound (+1 W_J) via `S_prod_pair_band`!
          have hind_RQ_X2 := (S_prod_pair_band M (condJoin L π) L (fun p => (gG.add p.1 p.2, π p.1)) id hM).1
          change S M J (fun t => (R1 t, Q1 t)) + S M J X2 ≤ S M J (fun t => ((R1 t, Q1 t), X2 t)) at hind_RQ_X2
          have hind_Q1_Q2 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) π hM).1
          change S M J Q1 + S M J Q2 ≤ S M J (fun t => (Q1 t, Q2 t)) at hind_Q1_Q2
          have hind_Q1_X2 := (S_prod_pair_band M (condJoin L π) L (fun p => π p.1) id hM).2
          change S M J (fun t => (Q1 t, X2 t)) ≤ S M J Q1 + S M J X2 + (J.pts.length : Int) at hind_Q1_X2
          change 1 * S M J (fun t => (R1 t, Q1 t)) +
            (1 * S M J Q1 + (-1 * S M J (fun t => (T t, Q1 t, Q2 t)) + 0)) ≤
            3 * (J.pts.length : Int)
          omega
        · cases hr

/-- **1-Line `17/M` Spec Corollary (Exact Constant `K = 17` Corollary):** -/
theorem concrete_theorem_H2_1_genuine_on_Law_17 {G H : Type} [DecidableEq G] [DecidableEq H]
    [gG : AbelianGroup G] [gH : AbelianGroup H]
    (π : G → H) (hπ : ∀ a b, π (gG.add a b) = gH.add (π a) (π b))
    (M : Nat) (L : Law G) (hM : 0 < M) :
    let J := h21Join L π
    let X1 : (G × G) × G → G := fun t => t.1.1
    let Y1 : (G × G) × G → G := fun t => t.1.2
    let X2 : (G × G) × G → G := fun t => t.2
    let Q1 : (G × G) × G → H := fun t => π (X1 t)
    let S12 : (G × G) × G → G := fun t => gG.add (X1 t) (X2 t)
    let R1 : (G × G) × G → G := fun t => gG.add (X1 t) (Y1 t)
    (S M J (fun t => (R1 t, Q1 t)) - S M J X1) ≤
      2 * ((S M J S12 - S M J X1) - (S M J (fun t => π (S12 t)) - S M J Q1)) +
      17 * (J.pts.length : Int) := by
  intro J X1 Y1 X2 Q1 S12 R1
  have h14 := concrete_theorem_H2_1_genuine_on_Law π hπ M L hM
  change (S M J (fun t => (R1 t, Q1 t)) - S M J X1) ≤
      2 * ((S M J S12 - S M J X1) - (S M J (fun t => π (S12 t)) - S M J Q1)) +
      14 * (J.pts.length : Int) at h14
  have hW : (0 : Int) ≤ (J.pts.length : Int) := Int.natCast_nonneg _
  omega

end H21ConcreteW10
