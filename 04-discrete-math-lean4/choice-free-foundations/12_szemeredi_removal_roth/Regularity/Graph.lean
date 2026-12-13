-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Regularity.Rat

/-!
# Finite Simple Graphs, Edge Density, Regularity & Exact Energy Increment (`Init`-Only)

Choice-free formalization of finite simple graphs on `Fin n`, subsets as boolean
indicators, constructive decidability and witness extraction for ε-regular pairs,
partition energy, refinement monotonicity (`energy_refinement_ge`), and the exact
irregular-pair energy increment (`energy_increment_of_irregular_pair`).
-/

namespace Regularity

/-! ### Finite Enumeration & Fiber Summation -/

/-- Canonical duplicate-free list of all elements of `Fin n`. -/
def finList (n : Nat) : List (Fin n) := List.finRange n

theorem length_finList (n : Nat) : (finList n).length = n := List.length_finRange

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := List.mem_finRange i

theorem nodup_finList (n : Nat) : (finList n).Nodup := List.nodup_finRange n

/-- Cartesian product of two lists. -/
def listProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ listProd as bs

theorem mem_listProd {α β : Type} {la : List α} {lb : List β} {a : α} {b : β}
    (ha : a ∈ la) (hb : b ∈ lb) : (a, b) ∈ listProd la lb := by
  induction la with
  | nil => cases ha
  | cons x xs ih =>
    simp only [listProd, List.mem_append, List.mem_map]
    cases List.mem_cons.mp ha with
    | inl h =>
      subst h
      exact Or.inl ⟨b, hb, rfl⟩
    | inr h =>
      exact Or.inr (ih h)

theorem sumQ_map {α β : Type} (l : List α) (g : α → β) (f : β → Q) :
    Q.sumQ (l.map g) f = Q.sumQ l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Q.sumQ, ih]

theorem sumQ_listProd {α β : Type} (la : List α) (lb : List β) (f : α × β → Q) :
    Q.sumQ (listProd la lb) f = Q.sumQ la (fun a => Q.sumQ lb (fun b => f (a, b))) := by
  induction la with
  | nil => rfl
  | cons x xs ih =>
    simp only [listProd, Q.sumQ_append, sumQ_map, Q.sumQ, ih]

theorem sumNat_eq_zero_of_all_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : Q.sumNat l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [Q.sumNat, h x (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem sumNat_pos_of_mem_pos {α : Type} (l : List α) (f : α → Nat) {a : α}
    (ha : a ∈ l) (hpos : 0 < f a) : 0 < Q.sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [Q.sumNat]
    cases List.mem_cons.mp ha with
    | inl heq => subst heq; exact Nat.add_pos_left hpos _
    | inr hmem => exact Nat.add_pos_right _ (ih hmem)

theorem sumNat_single_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (a : α) (ha : a ∈ l) (v : Nat) :
    Q.sumNat l (fun x => if x = a then v else 0) = v := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [Q.sumNat]
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      simp only [ite_true]
      have h0 : Q.sumNat xs (fun y => if y = a then v else 0) = 0 := by
        apply sumNat_eq_zero_of_all_zero
        intro y hy
        have hne : y ≠ a := fun h => hxnot (h ▸ hy)
        simp [hne]
      rw [h0, Nat.add_zero]
    | inr hmem =>
      have hne : x ≠ a := fun h => hxnot (h ▸ hmem)
      simp only [hne, ite_false, Nat.zero_add]
      exact ih hxs hmem

theorem sumNat_fin_single {n : Nat} (a : Fin n) (v : Nat) :
    Q.sumNat (finList n) (fun x => if x = a then v else 0) = v :=
  sumNat_single_of_nodup (finList n) (nodup_finList n) a (mem_finList a) v

theorem sumQ_single_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (a : α) (ha : a ∈ l) (v : Q) :
    Q.sumQ l (fun x => if x = a then v else 0) = v := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [Q.sumQ]
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    cases List.mem_cons.mp ha with
    | inl heq =>
      subst heq
      simp only [ite_true]
      have h0 : Q.sumQ xs (fun y => if y = a then v else 0) = 0 := by
        calc Q.sumQ xs (fun y => if y = a then v else 0)
            = Q.sumQ xs (fun _ => (0 : Q)) := by
              apply Q.sumQ_eq_of_eq
              intro y hy
              have hne : y ≠ a := fun h => hxnot (h ▸ hy)
              simp [hne]
          _ = 0 := Q.sumQ_zero xs
      rw [h0, Q.add_zero]
    | inr hmem =>
      have hne : x ≠ a := fun h => hxnot (h ▸ hmem)
      simp only [hne, ite_false, Q.zero_add]
      exact ih hxs hmem

theorem sumQ_fin_single {n : Nat} (a : Fin n) (v : Q) :
    Q.sumQ (finList n) (fun x => if x = a then v else 0) = v :=
  sumQ_single_of_nodup (finList n) (nodup_finList n) a (mem_finList a) v

theorem sumNat_fiber {k1 k2 : Nat} (π : Fin k2 → Fin k1) (f : Fin k2 → Nat) :
    Q.sumNat (finList k1) (fun i => Q.sumNat (finList k2) (fun j => if π j = i then f j else 0)) =
    Q.sumNat (finList k2) f := by
  rw [Q.sumNat_swap]
  apply Q.sumNat_eq_of_eq
  intro j _
  have h : Q.sumNat (finList k1) (fun i => if π j = i then f j else 0) =
      Q.sumNat (finList k1) (fun i => if i = π j then f j else 0) := by
    apply Q.sumNat_eq_of_eq
    intro i _
    by_cases hEq : i = π j
    · subst hEq; simp
    · have hEq2 : π j ≠ i := fun h => hEq h.symm
      simp [hEq, hEq2]
  rw [h, sumNat_fin_single]

theorem sumQ_fiber {k1 k2 : Nat} (π : Fin k2 → Fin k1) (f : Fin k2 → Q) :
    Q.sumQ (finList k1) (fun i => Q.sumQ (finList k2) (fun j => if π j = i then f j else 0)) =
    Q.sumQ (finList k2) f := by
  rw [Q.sumQ_swap]
  apply Q.sumQ_eq_of_eq
  intro j _
  have h : Q.sumQ (finList k1) (fun i => if π j = i then f j else 0) =
      Q.sumQ (finList k1) (fun i => if i = π j then f j else 0) := by
    apply Q.sumQ_eq_of_eq
    intro i _
    by_cases hEq : i = π j
    · subst hEq; simp
    · have hEq2 : π j ≠ i := fun h => hEq h.symm
      simp [hEq, hEq2]
  rw [h, sumQ_fin_single]

theorem sumQ_fiber2 {k1 k2 : Nat} (π : Fin k2 → Fin k1) (f : Fin k2 → Fin k2 → Q) :
    Q.sumQ (finList k1) (fun i => Q.sumQ (finList k1) (fun j =>
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j then f i' j' else 0)))) =
    Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' => f i' j')) := by
  have step1 : ∀ i : Fin k1,
      Q.sumQ (finList k1) (fun j =>
        Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
          if π i' = i ∧ π j' = j then f i' j' else 0))) =
      Q.sumQ (finList k2) (fun i' => if π i' = i then Q.sumQ (finList k2) (fun j' => f i' j') else 0) := by
    intro i
    rw [Q.sumQ_swap]
    apply Q.sumQ_eq_of_eq
    intro i' _
    by_cases hi : π i' = i
    · simp only [hi, true_and, ite_true]
      exact sumQ_fiber π (fun j' => f i' j')
    · simp only [hi, false_and, ite_false]
      calc Q.sumQ (finList k1) (fun _ => Q.sumQ (finList k2) (fun _ => (0 : Q)))
          = Q.sumQ (finList k1) (fun _ => (0 : Q)) := by
            apply Q.sumQ_eq_of_eq; intro j _; exact Q.sumQ_zero (finList k2)
        _ = 0 := Q.sumQ_zero (finList k1)
  have step2 : Q.sumQ (finList k1) (fun i =>
      Q.sumQ (finList k1) (fun j =>
        Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
          if π i' = i ∧ π j' = j then f i' j' else 0)))) =
      Q.sumQ (finList k1) (fun i =>
        Q.sumQ (finList k2) (fun i' => if π i' = i then Q.sumQ (finList k2) (fun j' => f i' j') else 0)) :=
    Q.sumQ_eq_of_eq _ _ _ (fun i _ => step1 i)
  rw [step2]
  exact sumQ_fiber π (fun i' => Q.sumQ (finList k2) (fun j' => f i' j'))

theorem sumNat_sq_le_sq_sumNat {α : Type} (l : List α) (f : α → Nat) :
    Q.sumNat l (fun x => f x * f x) ≤ Q.sumNat l f * Q.sumNat l f := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [Q.sumNat]
    have hmul : (f x + Q.sumNat xs f) * (f x + Q.sumNat xs f) =
        f x * f x + (f x * Q.sumNat xs f + Q.sumNat xs f * f x) + Q.sumNat xs f * Q.sumNat xs f := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hmul]
    omega

/-! ### Simple Graphs, Subsets, Edges, Density & Pair Energy -/

/-- Finite simple undirected loopless graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Subgraph relation between two simple graphs on `Fin n`. -/
def IsSubgraph {n : Nat} (G' G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G'.adj u v = true → G.adj u v = true

/-- Boolean indicator subset inclusion. -/
def SubsetOf {n : Nat} (A X : Fin n → Bool) : Prop :=
  ∀ v : Fin n, A v = true → X v = true

/-- Cardinality of a boolean-indicator subset of `Fin n`. -/
def card {n : Nat} (X : Fin n → Bool) : Nat :=
  Q.sumNat (finList n) (fun v => if X v then 1 else 0)

def cardQ {n : Nat} (X : Fin n → Bool) : Q := Q.ofNat (card X)

/-- Number of ordered adjacent pairs `(u, v) ∈ X × Y`. -/
def edges {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) : Nat :=
  Q.sumNat (finList n) (fun u =>
    if X u then Q.sumNat (finList n) (fun v => if Y v && G.adj u v then 1 else 0) else 0)

def edgesQ {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) : Q := Q.ofNat (edges G X Y)

/-- Exact rational edge density `d(X, Y) = e(X, Y) / (|X| * |Y|)`. -/
def density {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) : Q :=
  if card X * card Y = 0 then 0 else edgesQ G X Y / (cardQ X * cardQ Y)

/-- Unnormalized pair energy `|X| * |Y| * d(X, Y)^2`. -/
def pairEnergy {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) : Q :=
  cardQ X * cardQ Y * Q.sq (density G X Y)

theorem card_le_n {n : Nat} (X : Fin n → Bool) : card X ≤ n := by
  unfold card
  have h1 : Q.sumNat (finList n) (fun v => if X v then 1 else 0) ≤
      Q.sumNat (finList n) (fun _ => 1) := by
    apply Q.sumNat_le_sumNat
    intro v _; cases X v <;> simp
  rw [Q.sumNat_const, length_finList, Nat.mul_one] at h1
  exact h1

theorem card_eq_of_ext {n : Nat} {X Y : Fin n → Bool} (h : ∀ v, X v = Y v) :
    card X = card Y := by
  unfold card
  apply Q.sumNat_eq_of_eq
  intro v _
  rw [h v]

theorem edges_eq_of_ext {n : Nat} (G : SimpleGraph n) {X1 X2 Y1 Y2 : Fin n → Bool}
    (hx : ∀ v, X1 v = X2 v) (hy : ∀ v, Y1 v = Y2 v) :
    edges G X1 Y1 = edges G X2 Y2 := by
  unfold edges
  apply Q.sumNat_eq_of_eq
  intro u _
  rw [hx u]
  cases X2 u
  · rfl
  · simp only [ite_true]
    apply Q.sumNat_eq_of_eq
    intro v _
    rw [hy v]

theorem density_eq_of_ext {n : Nat} (G : SimpleGraph n) {X1 X2 Y1 Y2 : Fin n → Bool}
    (hx : ∀ v, X1 v = X2 v) (hy : ∀ v, Y1 v = Y2 v) :
    density G X1 Y1 = density G X2 Y2 := by
  unfold density edgesQ cardQ
  rw [card_eq_of_ext hx, card_eq_of_ext hy, edges_eq_of_ext G hx hy]

theorem edges_eq_double_sum {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    edges G X Y = Q.sumNat (finList n) (fun u =>
      Q.sumNat (finList n) (fun v => if X u && Y v && G.adj u v then 1 else 0)) := by
  unfold edges
  apply Q.sumNat_eq_of_eq
  intro u _
  cases hXu : X u
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    symm
    exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  · simp only [ite_true, Bool.true_and]

theorem edges_symm {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    edges G X Y = edges G Y X := by
  rw [edges_eq_double_sum, edges_eq_double_sum, Q.sumNat_swap]
  apply Q.sumNat_eq_of_eq
  intro v _
  apply Q.sumNat_eq_of_eq
  intro u _
  rw [G.symm u v]
  cases X u <;> cases Y v <;> cases G.adj v u <;> rfl

theorem density_symm {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    density G X Y = density G Y X := by
  unfold density edgesQ cardQ
  rw [Nat.mul_comm (card X) (card Y), edges_symm G X Y, Q.mul_comm (Q.ofNat (card X)) (Q.ofNat (card Y))]

theorem edges_le_mul {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    edges G X Y ≤ card X * card Y := by
  unfold edges
  have h1 : Q.sumNat (finList n) (fun u =>
      if X u then Q.sumNat (finList n) (fun v => if Y v && G.adj u v then 1 else 0) else 0) ≤
      Q.sumNat (finList n) (fun u => if X u then card Y else 0) := by
    apply Q.sumNat_le_sumNat
    intro u _
    cases X u
    · exact Nat.le_refl 0
    · simp only [ite_true]
      unfold card
      apply Q.sumNat_le_sumNat
      intro v _
      cases Y v <;> cases G.adj u v <;> simp
  have h2 : Q.sumNat (finList n) (fun u => if X u then card Y else 0) = card X * card Y := by
    unfold card
    rw [← Q.sumNat_mul_right]
    apply Q.sumNat_eq_of_eq
    intro u _
    cases X u <;> simp
  exact Nat.le_trans h1 (Nat.le_of_eq h2)

theorem cardQ_nonneg {n : Nat} (X : Fin n → Bool) : 0 ≤ cardQ X := Q.ofNat_nonneg _

theorem edgesQ_nonneg {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) : 0 ≤ edgesQ G X Y :=
  Q.ofNat_nonneg _

theorem density_nonneg {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    0 ≤ density G X Y := by
  unfold density
  split
  · exact Q.le_refl 0
  · exact Q.div_nonneg (edgesQ_nonneg G X Y) (Q.mul_nonneg (cardQ_nonneg X) (cardQ_nonneg Y))

theorem density_le_one {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    density G X Y ≤ 1 := by
  unfold density
  split
  · exact Q.ofNat_nonneg 1
  · rename_i hne
    have hpos : 0 < card X * card Y := Nat.pos_of_ne_zero hne
    have hqpos : 0 < cardQ X * cardQ Y := by
      unfold cardQ; rw [← Q.ofNat_mul]; exact Q.ofNat_pos hpos
    apply Q.div_le_one_of_le _ hqpos
    unfold edgesQ cardQ
    rw [← Q.ofNat_mul]
    exact (Q.ofNat_le _ _).mpr (edges_le_mul G X Y)

theorem cardQ_mul_density {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    cardQ X * cardQ Y * density G X Y = edgesQ G X Y := by
  unfold density
  split
  · rename_i h0
    have he0 : edges G X Y = 0 := Nat.eq_zero_of_le_zero (h0 ▸ edges_le_mul G X Y)
    unfold edgesQ
    rw [he0, Q.ofNat_zero, Q.mul_zero]
  · rename_i hne
    have hpos : 0 < card X * card Y := Nat.pos_of_ne_zero hne
    have hqne : cardQ X * cardQ Y ≠ 0 := by
      unfold cardQ; rw [← Q.ofNat_mul]; exact Q.ofNat_ne_zero hpos
    rw [Q.mul_comm, Q.div_mul_cancel _ hqne]

theorem pairEnergy_nonneg {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    0 ≤ pairEnergy G X Y := by
  unfold pairEnergy
  exact Q.mul_nonneg (Q.mul_nonneg (cardQ_nonneg X) (cardQ_nonneg Y)) (Q.sq_nonneg _)

theorem pairEnergy_le_weight {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool) :
    pairEnergy G X Y ≤ cardQ X * cardQ Y := by
  unfold pairEnergy
  have hsq : Q.sq (density G X Y) ≤ 1 := by
    have hle := density_le_one G X Y
    have hnn := density_nonneg G X Y
    have h1 := Q.sq_le_sq_of_nonneg hnn hle
    have hsq1 : Q.sq (1 : Q) = 1 := Q.one_mul 1
    rw [hsq1] at h1
    exact h1
  have h := Q.mul_le_mul_of_nonneg_left hsq (Q.mul_nonneg (cardQ_nonneg X) (cardQ_nonneg Y))
  rw [Q.mul_one] at h
  exact h

theorem pairEnergy_eq_div {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (h : 0 < card X * card Y) :
    pairEnergy G X Y = Q.sq (edgesQ G X Y) / (cardQ X * cardQ Y) := by
  unfold pairEnergy density
  have hne : card X * card Y ≠ 0 := Nat.ne_of_gt h
  simp only [hne, ite_false]
  have hqne : cardQ X * cardQ Y ≠ 0 := by
    unfold cardQ; rw [← Q.ofNat_mul]; exact Q.ofNat_ne_zero h
  unfold Q.sq
  rw [← Q.mul_assoc, Q.mul_comm (cardQ X * cardQ Y), Q.div_mul_cancel _ hqne, ← Q.mul_div_assoc]

theorem pairEnergy_eq_zero_of_zero {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (h : card X * card Y = 0) : pairEnergy G X Y = 0 := by
  unfold pairEnergy density
  simp [h, Q.sq, Q.mul_zero]

theorem pairEnergy_eq_of_ext {n : Nat} (G : SimpleGraph n) {X1 X2 Y1 Y2 : Fin n → Bool}
    (hx : ∀ v, X1 v = X2 v) (hy : ∀ v, Y1 v = Y2 v) :
    pairEnergy G X1 Y1 = pairEnergy G X2 Y2 := by
  unfold pairEnergy cardQ
  rw [card_eq_of_ext hx, card_eq_of_ext hy, density_eq_of_ext G hx hy]

theorem card_split {n : Nat} (X P : Fin n → Bool) :
    card (fun v => X v && P v) + card (fun v => X v && !P v) = card X := by
  unfold card
  rw [← Q.sumNat_add]
  apply Q.sumNat_eq_of_eq
  intro v _
  cases hX : X v <;> cases hP : P v <;> simp [hX, hP]

theorem edges_split_left {n : Nat} (G : SimpleGraph n) (X P Y : Fin n → Bool) :
    edges G (fun v => X v && P v) Y + edges G (fun v => X v && !P v) Y = edges G X Y := by
  unfold edges
  rw [← Q.sumNat_add]
  apply Q.sumNat_eq_of_eq
  intro u _
  cases hX : X u <;> cases hP : P u <;> simp [hX, hP]

theorem edges_split_right {n : Nat} (G : SimpleGraph n) (X Y P : Fin n → Bool) :
    edges G X (fun v => Y v && P v) + edges G X (fun v => Y v && !P v) = edges G X Y := by
  rw [edges_symm G X _, edges_symm G X _, edges_symm G X Y]
  exact edges_split_left G Y P X

/-! ### Constructive Bitmask Enumeration & Decidable ε-Regularity -/

/-- Decode a natural number bitmask into a subset `Fin n → Bool`. -/
def maskToSet : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _, v => Fin.elim0 v
  | n + 1, m, v =>
    if h : v.val = 0 then decide (m % 2 = 1)
    else maskToSet n (m / 2) ⟨v.val - 1, by have := v.isLt; omega⟩

/-- Encode a subset `Fin n → Bool` as a natural number `< 2^n`. -/
def setToMask : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S =>
    (if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
    2 * setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem setToMask_lt : ∀ (n : Nat) (S : Fin n → Bool), setToMask n S < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, S => by
    unfold setToMask
    have ih := setToMask_lt n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h2 : 1 + 2 * setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) < 2 * 2 ^ n := by
      have hle : setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + 1 ≤ 2 ^ n := ih
      have hmul := Nat.mul_le_mul_left 2 hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_refl 2) _) hmul)
    cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (by rw [Nat.add_comm 1] at h2; exact h2))
    · simp only [ite_true]
      exact h2

theorem maskToSet_setToMask : ∀ (n : Nat) (S : Fin n → Bool) (v : Fin n),
    maskToSet n (setToMask n S) v = S v
  | 0, _, v => Fin.elim0 v
  | n + 1, S, v => by
    unfold maskToSet setToMask
    by_cases hv : v.val = 0
    · simp only [hv, dite_true]
      have hveq : v = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hv
      rw [hveq]
      cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
      · simp
      · simp
    · simp only [hv, dite_false]
      have hdiv : ((if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          2 * setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
          setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        cases S ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
      rw [hdiv]
      have ih := maskToSet_setToMask n (fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        ⟨v.val - 1, by have := v.isLt; omega⟩
      rw [ih]
      congr 1
      apply Fin.ext
      simp only
      omega

/-- Witness predicate that `(A, B)` refutes ε-regularity of `(X, Y)`. -/
def IsIrregWitness {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y A B : Fin n → Bool) : Prop :=
  SubsetOf A X ∧ SubsetOf B Y ∧
  ε * cardQ X ≤ cardQ A ∧ ε * cardQ Y ≤ cardQ B ∧
  ε < Q.abs (density G A B - density G X Y)

/-- A pair `(X, Y)` is ε-regular if it admits no irregular witness `(A, B)`. -/
def IsEpsRegular {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) : Prop :=
  ∀ A B : Fin n → Bool, ¬ IsIrregWitness G ε X Y A B

theorem isEpsRegular_iff {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) :
    IsEpsRegular G ε X Y ↔
    ∀ A B : Fin n → Bool, SubsetOf A X → SubsetOf B Y →
      ε * cardQ X ≤ cardQ A → ε * cardQ Y ≤ cardQ B →
      Q.abs (density G A B - density G X Y) ≤ ε := by
  constructor
  · intro h A B hAX hBY hA hB
    apply Q.le_of_not_lt
    intro hlt
    exact h A B ⟨hAX, hBY, hA, hB, hlt⟩
  · intro h A B ⟨hAX, hBY, hA, hB, hlt⟩
    exact Q.not_lt_of_le (h A B hAX hBY hA hB) hlt

theorem isIrregWitness_symm {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y A B : Fin n → Bool) :
    IsIrregWitness G ε X Y A B ↔ IsIrregWitness G ε Y X B A := by
  unfold IsIrregWitness
  rw [density_symm G A B, density_symm G X Y]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, h5⟩,
         fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, h5⟩⟩

theorem isEpsRegular_symm {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) :
    IsEpsRegular G ε X Y ↔ IsEpsRegular G ε Y X := by
  unfold IsEpsRegular
  constructor
  · intro h B A hw; exact h A B ((isIrregWitness_symm G ε X Y A B).mpr hw)
  · intro h A B hw; exact h B A ((isIrregWitness_symm G ε X Y A B).mp hw)

def subsetBool {n : Nat} (A X : Fin n → Bool) : Bool :=
  (finList n).all (fun v => !A v || X v)

theorem subsetBool_iff {n : Nat} (A X : Fin n → Bool) :
    subsetBool A X = true ↔ SubsetOf A X := by
  unfold subsetBool SubsetOf
  rw [List.all_eq_true]
  constructor
  · intro h v hAv
    have := h v (mem_finList v)
    rw [hAv] at this
    simpa using this
  · intro h v _
    cases hAv : A v
    · simp
    · simp [h v hAv]

def checkIrregWitness {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y A B : Fin n → Bool) : Bool :=
  subsetBool A X && subsetBool B Y &&
  decide (ε * cardQ X ≤ cardQ A) &&
  decide (ε * cardQ Y ≤ cardQ B) &&
  decide (ε < Q.abs (density G A B - density G X Y))

theorem checkIrregWitness_iff {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y A B : Fin n → Bool) :
    checkIrregWitness G ε X Y A B = true ↔ IsIrregWitness G ε X Y A B := by
  unfold checkIrregWitness IsIrregWitness
  simp only [Bool.and_eq_true, subsetBool_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
         fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

/-- Constructive finite search for an irregular witness pair `(A, B)` over `2^n × 2^n`. -/
def findIrregularWitness {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) :
    Option ((Fin n → Bool) × (Fin n → Bool)) :=
  let masks := List.range (2 ^ n)
  let found := (listProd masks masks).find? (fun p =>
    checkIrregWitness G ε X Y (maskToSet n p.1) (maskToSet n p.2))
  found.map (fun p => (maskToSet n p.1, maskToSet n p.2))

theorem findIrregularWitness_some {n : Nat} {G : SimpleGraph n} {ε : Q} {X Y A B : Fin n → Bool}
    (h : findIrregularWitness G ε X Y = some (A, B)) :
    IsIrregWitness G ε X Y A B := by
  unfold findIrregularWitness at h
  cases hfind : (listProd (List.range (2 ^ n)) (List.range (2 ^ n))).find?
      (fun p => checkIrregWitness G ε X Y (maskToSet n p.1) (maskToSet n p.2)) with
  | none => simp [hfind] at h
  | some p =>
    simp [hfind] at h
    have hchk := List.find?_some hfind
    rcases h with ⟨hA, hB⟩
    rw [← hA, ← hB]
    exact (checkIrregWitness_iff G ε X Y _ _).mp hchk

theorem findIrregularWitness_none {n : Nat} {G : SimpleGraph n} {ε : Q} {X Y : Fin n → Bool}
    (h : findIrregularWitness G ε X Y = none) :
    IsEpsRegular G ε X Y := by
  unfold findIrregularWitness at h
  cases hfind : (listProd (List.range (2 ^ n)) (List.range (2 ^ n))).find?
      (fun p => checkIrregWitness G ε X Y (maskToSet n p.1) (maskToSet n p.2)) with
  | some p => simp [hfind] at h
  | none =>
    intro A B hw
    let mA := setToMask n A
    let mB := setToMask n B
    have hmA : mA ∈ List.range (2 ^ n) := List.mem_range.mpr (setToMask_lt n A)
    have hmB : mB ∈ List.range (2 ^ n) := List.mem_range.mpr (setToMask_lt n B)
    have hmem : (mA, mB) ∈ listProd (List.range (2 ^ n)) (List.range (2 ^ n)) :=
      mem_listProd hmA hmB
    have hfalse := List.find?_eq_none.mp hfind (mA, mB) hmem
    have hAext : ∀ v, maskToSet n mA v = A v := maskToSet_setToMask n A
    have hBext : ∀ v, maskToSet n mB v = B v := maskToSet_setToMask n B
    have hw' : IsIrregWitness G ε X Y (maskToSet n mA) (maskToSet n mB) := by
      rcases hw with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact h1 v (by rwa [← hAext v])
      · intro v hv; exact h2 v (by rwa [← hBext v])
      · unfold cardQ; rw [card_eq_of_ext hAext]; exact h3
      · unfold cardQ; rw [card_eq_of_ext hBext]; exact h4
      · rw [density_eq_of_ext G hAext hBext]; exact h5
    have htrue := (checkIrregWitness_iff G ε X Y (maskToSet n mA) (maskToSet n mB)).mpr hw'
    exact hfalse htrue

def isEpsRegularBool {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) : Bool :=
  (findIrregularWitness G ε X Y).isNone

theorem isEpsRegularBool_iff {n : Nat} (G : SimpleGraph n) (ε : Q) (X Y : Fin n → Bool) :
    isEpsRegularBool G ε X Y = true ↔ IsEpsRegular G ε X Y := by
  unfold isEpsRegularBool
  cases h : findIrregularWitness G ε X Y with
  | none =>
    simp only [Option.isNone_none, true_iff]
    exact findIrregularWitness_none h
  | some p =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    intro hreg
    exact hreg p.1 p.2 (findIrregularWitness_some h)

/-! ### Partitions, Energy, Refinement Monotonicity & Exact Irregular-Pair Increment -/

/-- Indicator of part `i` under partition `c : Fin n → Fin k`. -/
def partSet {n k : Nat} (c : Fin n → Fin k) (i : Fin k) : Fin n → Bool :=
  fun v => decide (c v = i)

/-- Unnormalized partition energy `∑_{i,j} |V_i| |V_j| d(V_i, V_j)^2`. -/
def totalPairEnergy {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) : Q :=
  Q.sumQ (finList k) (fun i =>
    Q.sumQ (finList k) (fun j => pairEnergy G (partSet c i) (partSet c j)))

/-- Normalized mean-square partition index `q(P) ∈ [0, 1]`. -/
def partitionEnergy {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) : Q :=
  if n = 0 then 0 else totalPairEnergy G c / (Q.ofNat n * Q.ofNat n)

/-- Diagonal weight `∑_i |V_i|^2`. -/
def diagSqWeight {n k : Nat} (c : Fin n → Fin k) : Nat :=
  Q.sumNat (finList k) (fun i => card (partSet c i) * card (partSet c i))

/-- Total weight of non-ε-regular pairs `∑_{(i,j) irreg} |V_i| |V_j|`. -/
def irregularWeight {n k : Nat} (G : SimpleGraph n) (ε : Q) (c : Fin n → Fin k) : Nat :=
  Q.sumNat (finList k) (fun i =>
    Q.sumNat (finList k) (fun j =>
      if isEpsRegularBool G ε (partSet c i) (partSet c j) then 0
      else card (partSet c i) * card (partSet c j)))

theorem sum_partSet_card {n k : Nat} (c : Fin n → Fin k) :
    Q.sumNat (finList k) (fun i => card (partSet c i)) = n := by
  unfold card partSet
  rw [Q.sumNat_swap]
  have h1 : Q.sumNat (finList n) (fun v =>
      Q.sumNat (finList k) (fun i => if decide (c v = i) then 1 else 0)) =
      Q.sumNat (finList n) (fun _ => 1) := by
    apply Q.sumNat_eq_of_eq
    intro v _
    have h2 : Q.sumNat (finList k) (fun i => if decide (c v = i) then 1 else 0) =
        Q.sumNat (finList k) (fun i => if i = c v then 1 else 0) := by
      apply Q.sumNat_eq_of_eq
      intro i _
      by_cases hEq : i = c v
      · subst hEq; simp
      · have hne : c v ≠ i := fun h => hEq h.symm
        simp [hEq, hne]
    rw [h2, sumNat_fin_single]
  rw [h1, Q.sumNat_const, length_finList, Nat.mul_one]

theorem sumQ_partSet_cardQ {n k : Nat} (c : Fin n → Fin k) :
    Q.sumQ (finList k) (fun i => cardQ (partSet c i)) = Q.ofNat n := by
  unfold cardQ
  rw [← Q.ofNat_sumNat, sum_partSet_card]

theorem totalPairEnergy_nonneg {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) :
    0 ≤ totalPairEnergy G c := by
  unfold totalPairEnergy
  exact Q.sumQ_nonneg _ _ (fun i _ => Q.sumQ_nonneg _ _ (fun j _ => pairEnergy_nonneg G _ _))

theorem totalPairEnergy_le_sq {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) :
    totalPairEnergy G c ≤ Q.ofNat n * Q.ofNat n := by
  unfold totalPairEnergy
  have h1 : Q.sumQ (finList k) (fun i =>
      Q.sumQ (finList k) (fun j => pairEnergy G (partSet c i) (partSet c j))) ≤
      Q.sumQ (finList k) (fun i =>
      Q.sumQ (finList k) (fun j => cardQ (partSet c i) * cardQ (partSet c j))) := by
    apply Q.sumQ_le_sumQ
    intro i _
    apply Q.sumQ_le_sumQ
    intro j _
    exact pairEnergy_le_weight G _ _
  have h2 : Q.sumQ (finList k) (fun i =>
      Q.sumQ (finList k) (fun j => cardQ (partSet c i) * cardQ (partSet c j))) =
      Q.ofNat n * Q.ofNat n := by
    have hinner : ∀ i : Fin k,
        Q.sumQ (finList k) (fun j => cardQ (partSet c i) * cardQ (partSet c j)) =
        cardQ (partSet c i) * Q.ofNat n := by
      intro i
      rw [Q.sumQ_mul_left, sumQ_partSet_cardQ]
    rw [Q.sumQ_eq_of_eq _ _ _ (fun i _ => hinner i), Q.sumQ_mul_right, sumQ_partSet_cardQ]
  rw [h2] at h1
  exact h1

theorem partitionEnergy_nonneg {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) :
    0 ≤ partitionEnergy G c := by
  unfold partitionEnergy
  split
  · exact Q.le_refl 0
  · exact Q.div_nonneg (totalPairEnergy_nonneg G c) (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n))

theorem partitionEnergy_le_one {n k : Nat} (G : SimpleGraph n) (c : Fin n → Fin k) :
    partitionEnergy G c ≤ 1 := by
  unfold partitionEnergy
  split
  · exact Q.ofNat_nonneg 1
  · rename_i hn
    have hpos : 0 < Q.ofNat n * Q.ofNat n :=
      Q.mul_pos (Q.ofNat_pos (Nat.pos_of_ne_zero hn)) (Q.ofNat_pos (Nat.pos_of_ne_zero hn))
    exact Q.div_le_one_of_le (totalPairEnergy_le_sq G c) hpos

/-- Refinement: every part of `c2` sits inside a unique part of `c1` via `π`. -/
def Refines {n k1 k2 : Nat} (c2 : Fin n → Fin k2) (c1 : Fin n → Fin k1)
    (π : Fin k2 → Fin k1) : Prop :=
  ∀ v : Fin n, π (c2 v) = c1 v

theorem card_fiber_of_refines {n k1 k2 : Nat} {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1}
    {π : Fin k2 → Fin k1} (href : Refines c2 c1 π) (i : Fin k1) :
    Q.sumNat (finList k2) (fun i' => if π i' = i then card (partSet c2 i') else 0) =
    card (partSet c1 i) := by
  unfold card partSet
  have h1 : Q.sumNat (finList k2) (fun i' =>
      if π i' = i then Q.sumNat (finList n) (fun v => if decide (c2 v = i') then 1 else 0) else 0) =
      Q.sumNat (finList k2) (fun i' =>
        Q.sumNat (finList n) (fun v => if π i' = i ∧ c2 v = i' then 1 else 0)) := by
    apply Q.sumNat_eq_of_eq
    intro i' _
    by_cases hpi : π i' = i
    · simp only [hpi, ite_true, true_and]
      apply Q.sumNat_eq_of_eq
      intro v _; simp
    · simp only [hpi, ite_false, false_and]
      symm
      exact sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  rw [h1, Q.sumNat_swap]
  apply Q.sumNat_eq_of_eq
  intro v _
  by_cases hv : c1 v = i
  · simp only [hv, decide_true, ite_true]
    have h2 : Q.sumNat (finList k2) (fun i' => if π i' = i ∧ c2 v = i' then 1 else 0) =
        Q.sumNat (finList k2) (fun i' => if i' = c2 v then 1 else 0) := by
      apply Q.sumNat_eq_of_eq
      intro i' _
      by_cases hEq : i' = c2 v
      · subst hEq
        have hpi : π (c2 v) = i := by rw [href v, hv]
        simp [hpi]
      · have hne : c2 v ≠ i' := fun h => hEq h.symm
        simp [hEq, hne]
    rw [h2, sumNat_fin_single]
  · simp only [hv, decide_false]
    apply sumNat_eq_zero_of_all_zero
    intro i' _
    have hno : ¬ (π i' = i ∧ c2 v = i') := by
      rintro ⟨hpi, hcv⟩
      apply hv
      rw [← href v, hcv, hpi]
    simp [hno]

theorem edges_fiber_of_refines {n k1 k2 : Nat} (G : SimpleGraph n)
    {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1} {π : Fin k2 → Fin k1}
    (href : Refines c2 c1 π) (i j : Fin k1) :
    Q.sumNat (finList k2) (fun i' => Q.sumNat (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j then edges G (partSet c2 i') (partSet c2 j') else 0)) =
    edges G (partSet c1 i) (partSet c1 j) := by
  have hre : ∀ i' j' : Fin k2,
      (if π i' = i ∧ π j' = j then edges G (partSet c2 i') (partSet c2 j') else 0) =
      Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
        if π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0)) := by
    intro i' j'
    by_cases hpi : π i' = i ∧ π j' = j
    · simp only [hpi, ite_true, true_and]
      rw [edges_eq_double_sum]
      apply Q.sumNat_eq_of_eq; intro u _
      apply Q.sumNat_eq_of_eq; intro v _
      unfold partSet
      by_cases hu : c2 u = i' <;> by_cases hv : c2 v = j' <;> cases hG : G.adj u v <;> simp [hu, hv]
    · simp only [hpi, ite_false]
      symm
      apply sumNat_eq_zero_of_all_zero; intro u _
      apply sumNat_eq_zero_of_all_zero; intro v _
      have hno : ¬ (π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true) :=
        fun ⟨h1, h2, _⟩ => hpi ⟨h1, h2⟩
      simp [hno]
  have hstep1 : Q.sumNat (finList k2) (fun i' => Q.sumNat (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j then edges G (partSet c2 i') (partSet c2 j') else 0)) =
      Q.sumNat (finList k2) (fun i' => Q.sumNat (finList k2) (fun j' =>
        Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
          if π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0)))) :=
    Q.sumNat_eq_of_eq _ _ _ (fun i' _ => Q.sumNat_eq_of_eq _ _ _ (fun j' _ => hre i' j'))
  rw [hstep1]
  -- Swap j' and u, then i' and u, then j' and v, then i' and v
  have hs1 : ∀ i' : Fin k2,
      Q.sumNat (finList k2) (fun j' => Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
        if π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0))) =
      Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
        if π i' = i ∧ c2 u = i' ∧ c1 v = j ∧ G.adj u v = true then 1 else 0)) := by
    intro i'
    rw [Q.sumNat_swap]
    apply Q.sumNat_eq_of_eq; intro u _
    rw [Q.sumNat_swap]
    apply Q.sumNat_eq_of_eq; intro v _
    by_cases hcond : π i' = i ∧ c2 u = i' ∧ c1 v = j ∧ G.adj u v = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hcond with ⟨h1, h2, h3, h4⟩
      have hsingle : Q.sumNat (finList k2) (fun j' =>
          if π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0) =
          Q.sumNat (finList k2) (fun j' => if j' = c2 v then 1 else 0) := by
        apply Q.sumNat_eq_of_eq; intro j' _
        by_cases hj : j' = c2 v
        · subst hj
          have hpj : π (c2 v) = j := by rw [href v, h3]
          simp [h1, h2, h4, hpj]
        · have hne : c2 v ≠ j' := fun h => hj h.symm
          simp [hj, hne]
      rw [hsingle, sumNat_fin_single]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      apply sumNat_eq_zero_of_all_zero; intro j' _
      have hno : ¬ (π i' = i ∧ π j' = j ∧ c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true) := by
        rintro ⟨h1, h2, h3, h4, h5⟩
        apply hcond
        refine ⟨h1, h3, ?_, h5⟩
        rw [← href v, h4, h2]
      simp [hno]
  rw [Q.sumNat_eq_of_eq _ _ _ (fun i' _ => hs1 i')]
  rw [Q.sumNat_swap]
  rw [edges_eq_double_sum]
  apply Q.sumNat_eq_of_eq; intro u _
  rw [Q.sumNat_swap]
  apply Q.sumNat_eq_of_eq; intro v _
  unfold partSet
  by_cases hcond : c1 u = i ∧ c1 v = j ∧ G.adj u v = true
  · rcases hcond with ⟨h1, h2, h3⟩
    have hrhs : (if decide (c1 u = i) && decide (c1 v = j) && G.adj u v then 1 else 0) = 1 := by
      simp [h1, h2, h3]
    rw [hrhs]
    have hsingle : Q.sumNat (finList k2) (fun i' =>
        if π i' = i ∧ c2 u = i' ∧ c1 v = j ∧ G.adj u v = true then 1 else 0) =
        Q.sumNat (finList k2) (fun i' => if i' = c2 u then 1 else 0) := by
      apply Q.sumNat_eq_of_eq; intro i' _
      by_cases hi : i' = c2 u
      · subst hi
        have hpi : π (c2 u) = i := by rw [href u, h1]
        simp [h2, h3, hpi]
      · have hne : c2 u ≠ i' := fun h => hi h.symm
        simp [hi, hne]
    rw [hsingle, sumNat_fin_single]
  · have hrhs : (if decide (c1 u = i) && decide (c1 v = j) && G.adj u v then 1 else 0) = 0 := by
      by_cases hu : c1 u = i <;> by_cases hv : c1 v = j <;> cases hG : G.adj u v
      · simp [hu, hv]
      · exact absurd ⟨hu, hv, hG⟩ hcond
      all_goals simp [hu, hv]
    rw [hrhs]
    apply sumNat_eq_zero_of_all_zero; intro i' _
    have hno : ¬ (π i' = i ∧ c2 u = i' ∧ c1 v = j ∧ G.adj u v = true) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hcond
      refine ⟨?_, h3, h4⟩
      rw [← href u, h2, h1]
    simp [hno]

/-- Generic energy inequality for any finite family of pairs covering `(X, Y)`. -/
theorem pairEnergy_le_sum_family {n : Nat} {α : Type} (G : SimpleGraph n)
    (X Y : Fin n → Bool) (l : List α) (L R : α → Fin n → Bool)
    (hw : Q.sumQ l (fun a => cardQ (L a) * cardQ (R a)) = cardQ X * cardQ Y)
    (he : Q.sumQ l (fun a => edgesQ G (L a) (R a)) = edgesQ G X Y) :
    pairEnergy G X Y ≤ Q.sumQ l (fun a => pairEnergy G (L a) (R a)) := by
  by_cases h0 : card X * card Y = 0
  · rw [pairEnergy_eq_zero_of_zero G X Y h0]
    exact Q.sumQ_nonneg l _ (fun a _ => pairEnergy_nonneg G _ _)
  · have hpos : 0 < card X * card Y := Nat.pos_of_ne_zero h0
    have hWpos : 0 < Q.sumQ l (fun a => cardQ (L a) * cardQ (R a)) := by
      rw [hw]; unfold cardQ; rw [← Q.ofNat_mul]; exact Q.ofNat_pos hpos
    have hcs := Q.weighted_sq_ge l
      (fun a => cardQ (L a) * cardQ (R a))
      (fun a => density G (L a) (R a))
      (fun a _ => Q.mul_nonneg (cardQ_nonneg _) (cardQ_nonneg _))
      hWpos
    have hS : Q.sumQ l (fun a => cardQ (L a) * cardQ (R a) * density G (L a) (R a)) = edgesQ G X Y := by
      rw [← he]
      apply Q.sumQ_eq_of_eq
      intro a _
      exact cardQ_mul_density G (L a) (R a)
    rw [hw, hS] at hcs
    rw [pairEnergy_eq_div G X Y hpos]
    exact hcs

/-- Quantitative energy increment for a 4-cell split of an irregular pair `(X, Y)`. -/
theorem four_cell_energy_increment {n : Nat} (G : SimpleGraph n) {ε : Q} (hε : 0 < ε)
    (X Y A B : Fin n → Bool) (hwit : IsIrregWitness G ε X Y A B) :
    let X0 : Fin n → Bool := fun v => X v && A v
    let X1 : Fin n → Bool := fun v => X v && !A v
    let Y0 : Fin n → Bool := fun v => Y v && B v
    let Y1 : Fin n → Bool := fun v => Y v && !B v
    pairEnergy G X Y + Q.sq (Q.sq ε) * (cardQ X * cardQ Y) ≤
      pairEnergy G X0 Y0 + pairEnergy G X0 Y1 + pairEnergy G X1 Y0 + pairEnergy G X1 Y1 := by
  intro X0 X1 Y0 Y1
  rcases hwit with ⟨hAX, hBY, hAsize, hBsize, hdiff⟩
  have hX0ext : ∀ v, X0 v = A v := by
    intro v; show (X v && A v) = A v
    cases hAv : A v
    · simp
    · simp [hAX v hAv]
  have hY0ext : ∀ v, Y0 v = B v := by
    intro v; show (Y v && B v) = B v
    cases hBv : B v
    · simp
    · simp [hBY v hBv]
  by_cases h0 : card X * card Y = 0
  · have hq0 : cardQ X * cardQ Y = 0 := by
      unfold cardQ; rw [← Q.ofNat_mul, h0, Q.ofNat_zero]
    rw [pairEnergy_eq_zero_of_zero G X Y h0, hq0, Q.mul_zero, Q.add_zero]
    exact Q.add_le_add (Q.add_le_add (Q.add_le_add (pairEnergy_nonneg G X0 Y0) (pairEnergy_nonneg G X0 Y1))
      (pairEnergy_nonneg G X1 Y0)) (pairEnergy_nonneg G X1 Y1) |> fun h => by
      simpa [Q.zero_add] using h
  · have hpos : 0 < card X * card Y := Nat.pos_of_ne_zero h0
    let cells : List ((Fin n → Bool) × (Fin n → Bool)) :=
      [(X0, Y0), (X0, Y1), (X1, Y0), (X1, Y1)]
    have hXsum : cardQ X0 + cardQ X1 = cardQ X := by
      unfold cardQ; rw [← Q.ofNat_add, card_split]
    have hYsum : cardQ Y0 + cardQ Y1 = cardQ Y := by
      unfold cardQ; rw [← Q.ofNat_add, card_split]
    have hW : Q.sumQ cells (fun p => cardQ p.1 * cardQ p.2) = cardQ X * cardQ Y := by
      simp only [cells, Q.sumQ, Q.add_zero]
      rw [← hXsum, ← hYsum, Q.left_distrib, Q.right_distrib, Q.right_distrib]
      ac_rfl
    have hE : Q.sumQ cells (fun p => edgesQ G p.1 p.2) = edgesQ G X Y := by
      simp only [cells, Q.sumQ, Q.add_zero]
      unfold edgesQ
      rw [← Q.ofNat_add, ← Q.ofNat_add, ← Q.ofNat_add]
      congr 1
      have h1 : edges G X0 Y0 + edges G X0 Y1 = edges G X0 Y := edges_split_right G X0 Y B
      have h2 : edges G X1 Y0 + edges G X1 Y1 = edges G X1 Y := edges_split_right G X1 Y B
      have h3 : edges G X0 Y + edges G X1 Y = edges G X Y := edges_split_left G X A Y
      omega
    have hWpos : 0 < Q.sumQ cells (fun p => cardQ p.1 * cardQ p.2) := by
      rw [hW]; unfold cardQ; rw [← Q.ofNat_mul]; exact Q.ofNat_pos hpos
    have hS : Q.sumQ cells (fun p => cardQ p.1 * cardQ p.2 * density G p.1 p.2) = edgesQ G X Y := by
      rw [← hE]
      apply Q.sumQ_eq_of_eq
      intro p _
      exact cardQ_mul_density G p.1 p.2
    have hinc := Q.weighted_sq_ge_add_mem cells
      (fun p => cardQ p.1 * cardQ p.2)
      (fun p => density G p.1 p.2)
      (fun p _ => Q.mul_nonneg (cardQ_nonneg _) (cardQ_nonneg _))
      hWpos
      (List.mem_cons_self ..)
    rw [hW, hS] at hinc
    have hμ : edgesQ G X Y / (cardQ X * cardQ Y) = density G X Y := by
      unfold density; simp [h0]
    rw [hμ, ← pairEnergy_eq_div G X Y hpos] at hinc
    have hsum_cells : Q.sumQ cells (fun p => cardQ p.1 * cardQ p.2 * Q.sq (density G p.1 p.2)) =
        pairEnergy G X0 Y0 + pairEnergy G X0 Y1 + pairEnergy G X1 Y0 + pairEnergy G X1 Y1 := by
      simp only [cells, Q.sumQ, Q.add_zero, pairEnergy]
      ac_rfl
    rw [hsum_cells] at hinc
    -- Lower bound the deviation term: |X0|*|Y0| * (d(X0,Y0) - d(X,Y))^2 ≥ ε^4 * |X|*|Y|
    have hX0card : cardQ X0 = cardQ A := by unfold cardQ; rw [card_eq_of_ext hX0ext]
    have hY0card : cardQ Y0 = cardQ B := by unfold cardQ; rw [card_eq_of_ext hY0ext]
    have hd0 : density G X0 Y0 = density G A B := density_eq_of_ext G hX0ext hY0ext
    have hw_lb : Q.sq ε * (cardQ X * cardQ Y) ≤ cardQ X0 * cardQ Y0 := by
      rw [hX0card, hY0card]
      have hprod := Q.mul_le_mul hAsize hBsize
        (Q.mul_nonneg (Q.le_of_lt hε) (cardQ_nonneg Y)) (cardQ_nonneg A)
      have heq : ε * cardQ X * (ε * cardQ Y) = Q.sq ε * (cardQ X * cardQ Y) := by
        unfold Q.sq; ac_rfl
      rw [heq] at hprod
      exact hprod
    have hd_lb : Q.sq ε ≤ Q.sq (density G X0 Y0 - density G X Y) := by
      rw [hd0, ← Q.abs_sq (density G A B - density G X Y)]
      exact Q.sq_le_sq_of_nonneg (Q.le_of_lt hε) (Q.le_of_lt hdiff)
    have hterm_lb : Q.sq (Q.sq ε) * (cardQ X * cardQ Y) ≤
        cardQ X0 * cardQ Y0 * Q.sq (density G X0 Y0 - density G X Y) := by
      have hmul := Q.mul_le_mul hw_lb hd_lb (Q.sq_nonneg ε) (Q.mul_nonneg (cardQ_nonneg X0) (cardQ_nonneg Y0))
      have heq : Q.sq ε * (cardQ X * cardQ Y) * Q.sq ε = Q.sq (Q.sq ε) * (cardQ X * cardQ Y) := by
        unfold Q.sq; ac_rfl
      rw [heq] at hmul
      exact hmul
    exact Q.le_trans (Q.add_le_add_left hterm_lb (pairEnergy G X Y)) hinc

/-- Fiber-level energy monotonicity for any refinement `c2` of `c1`. -/
theorem fiber_energy_ge {n k1 k2 : Nat} (G : SimpleGraph n)
    {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1} {π : Fin k2 → Fin k1}
    (href : Refines c2 c1 π) (i j : Fin k1) :
    pairEnergy G (partSet c1 i) (partSet c1 j) ≤
    Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
  let pairs := listProd (finList k2) (finList k2)
  let L : Fin k2 × Fin k2 → Fin n → Bool :=
    fun p => if π p.1 = i ∧ π p.2 = j then partSet c2 p.1 else fun _ => false
  let R : Fin k2 × Fin k2 → Fin n → Bool :=
    fun p => if π p.1 = i ∧ π p.2 = j then partSet c2 p.2 else fun _ => false
  have hzero_card : card (fun _ : Fin n => false) = 0 :=
    sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  have hzero_edges : edges G (fun _ : Fin n => false) (fun _ : Fin n => false) = 0 :=
    sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  have hW : Q.sumQ pairs (fun p => cardQ (L p) * cardQ (R p)) =
      cardQ (partSet c1 i) * cardQ (partSet c1 j) := by
    rw [sumQ_listProd]
    have hinner : ∀ i' : Fin k2,
        Q.sumQ (finList k2) (fun j' => cardQ (L (i', j')) * cardQ (R (i', j'))) =
        if π i' = i then cardQ (partSet c2 i') * cardQ (partSet c1 j) else 0 := by
      intro i'
      by_cases hi : π i' = i
      · simp only [hi, ite_true]
        have h1 : Q.sumQ (finList k2) (fun j' => cardQ (L (i', j')) * cardQ (R (i', j'))) =
            cardQ (partSet c2 i') * Q.sumQ (finList k2) (fun j' =>
              if π j' = j then cardQ (partSet c2 j') else 0) := by
          rw [← Q.sumQ_mul_left]
          apply Q.sumQ_eq_of_eq; intro j' _
          show cardQ (if π i' = i ∧ π j' = j then partSet c2 i' else fun _ => false) *
               cardQ (if π i' = i ∧ π j' = j then partSet c2 j' else fun _ => false) = _
          by_cases hj : π j' = j
          · simp [hi, hj]
          · simp [hi, hj, cardQ, hzero_card, Q.ofNat_zero, Q.mul_zero]
        rw [h1]
        congr 1
        have hcj : Q.sumQ (finList k2) (fun j' => if π j' = j then cardQ (partSet c2 j') else 0) =
            Q.ofNat (Q.sumNat (finList k2) (fun j' => if π j' = j then card (partSet c2 j') else 0)) := by
          rw [Q.ofNat_sumNat]
          apply Q.sumQ_eq_of_eq; intro j' _
          by_cases hj : π j' = j <;> simp [hj, cardQ, Q.ofNat_zero]
        rw [hcj, card_fiber_of_refines href j]
        rfl
      · simp only [hi, ite_false]
        rw [← Q.sumQ_zero (finList k2)]
        apply Q.sumQ_eq_of_eq; intro j' _
        show cardQ (if π i' = i ∧ π j' = j then partSet c2 i' else fun _ => false) *
             cardQ (if π i' = i ∧ π j' = j then partSet c2 j' else fun _ => false) = 0
        simp [hi, cardQ, hzero_card, Q.ofNat_zero, Q.zero_mul]
    rw [Q.sumQ_eq_of_eq _ _ _ (fun i' _ => hinner i')]
    have h2 : Q.sumQ (finList k2) (fun i' =>
        if π i' = i then cardQ (partSet c2 i') * cardQ (partSet c1 j) else 0) =
        Q.sumQ (finList k2) (fun i' => if π i' = i then cardQ (partSet c2 i') else 0) *
        cardQ (partSet c1 j) := by
      rw [← Q.sumQ_mul_right]
      apply Q.sumQ_eq_of_eq; intro i' _
      by_cases hi : π i' = i <;> simp [hi, Q.zero_mul]
    rw [h2]
    congr 1
    have hci : Q.sumQ (finList k2) (fun i' => if π i' = i then cardQ (partSet c2 i') else 0) =
        Q.ofNat (Q.sumNat (finList k2) (fun i' => if π i' = i then card (partSet c2 i') else 0)) := by
      rw [Q.ofNat_sumNat]
      apply Q.sumQ_eq_of_eq; intro i' _
      by_cases hi : π i' = i <;> simp [hi, cardQ, Q.ofNat_zero]
    rw [hci, card_fiber_of_refines href i]
    rfl
  have hE : Q.sumQ pairs (fun p => edgesQ G (L p) (R p)) =
      edgesQ G (partSet c1 i) (partSet c1 j) := by
    rw [sumQ_listProd]
    have h1 : Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' => edgesQ G (L (i', j')) (R (i', j')))) =
        Q.ofNat (Q.sumNat (finList k2) (fun i' => Q.sumNat (finList k2) (fun j' =>
          if π i' = i ∧ π j' = j then edges G (partSet c2 i') (partSet c2 j') else 0))) := by
      rw [Q.ofNat_sumNat]
      apply Q.sumQ_eq_of_eq; intro i' _
      rw [Q.ofNat_sumNat]
      apply Q.sumQ_eq_of_eq; intro j' _
      show edgesQ G (if π i' = i ∧ π j' = j then partSet c2 i' else fun _ => false)
                    (if π i' = i ∧ π j' = j then partSet c2 j' else fun _ => false) = _
      by_cases hcond : π i' = i ∧ π j' = j
      · simp [hcond, edgesQ]
      · simp [hcond, edgesQ, hzero_edges]
    rw [h1, edges_fiber_of_refines G href i j]
    rfl
  have hmain := pairEnergy_le_sum_family G (partSet c1 i) (partSet c1 j) pairs L R hW hE
  rw [sumQ_listProd] at hmain
  have hpe_eq : Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' => pairEnergy G (L (i', j')) (R (i', j')))) =
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
    apply Q.sumQ_eq_of_eq; intro i' _
    apply Q.sumQ_eq_of_eq; intro j' _
    show pairEnergy G (if π i' = i ∧ π j' = j then partSet c2 i' else fun _ => false)
                      (if π i' = i ∧ π j' = j then partSet c2 j' else fun _ => false) = _
    by_cases hcond : π i' = i ∧ π j' = j
    · simp [hcond]
    · simp only [hcond, ite_false]
      exact pairEnergy_eq_zero_of_zero G _ _ (by simp [hzero_card])
  rw [← hpe_eq]
  exact hmain

/-- **THEOREM (Energy Monotonicity under Refinement):**
Refining any vertex partition never decreases the mean-square partition index `q(P)`. -/
theorem energy_refinement_ge {n k1 k2 : Nat} (G : SimpleGraph n)
    {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1} {π : Fin k2 → Fin k1}
    (href : Refines c2 c1 π) :
    partitionEnergy G c1 ≤ partitionEnergy G c2 := by
  have htot : totalPairEnergy G c1 ≤ totalPairEnergy G c2 := by
    unfold totalPairEnergy
    have hsum : Q.sumQ (finList k1) (fun i => Q.sumQ (finList k1) (fun j =>
        pairEnergy G (partSet c1 i) (partSet c1 j))) ≤
        Q.sumQ (finList k1) (fun i => Q.sumQ (finList k1) (fun j =>
          Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
            if π i' = i ∧ π j' = j then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)))) :=
      Q.sumQ_le_sumQ _ _ _ (fun i _ => Q.sumQ_le_sumQ _ _ _ (fun j _ => fiber_energy_ge G href i j))
    rw [sumQ_fiber2] at hsum
    exact hsum
  unfold partitionEnergy
  split
  · exact Q.le_refl 0
  · exact Q.div_le_div_of_nonneg_right htot (Q.mul_nonneg (Q.ofNat_nonneg n) (Q.ofNat_nonneg n))

/-- Helper: a subset `A` is respected by `c2` inside part `i` of `c1` if `A` is constant on each fiber part. -/
def RespectsSubset {n k1 k2 : Nat} (c2 : Fin n → Fin k2) (π : Fin k2 → Fin k1)
    (i : Fin k1) (A : Fin n → Bool) (flag : Fin k2 → Bool) : Prop :=
  ∀ i' : Fin k2, π i' = i → ∀ v : Fin n, c2 v = i' → A v = flag i'

theorem fiber_cell_energy_ge {n k1 k2 : Nat} (G : SimpleGraph n)
    {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1} {π : Fin k2 → Fin k1}
    (href : Refines c2 c1 π) (i j : Fin k1) (A B : Fin n → Bool)
    (fA fB : Fin k2 → Bool) (hA : RespectsSubset c2 π i A fA) (hB : RespectsSubset c2 π j B fB)
    (bA bB : Bool) :
    pairEnergy G (fun v => partSet c1 i v && (A v == bA)) (fun v => partSet c1 j v && (B v == bB)) ≤
    Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
      then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
  let Xc : Fin n → Bool := fun v => partSet c1 i v && (A v == bA)
  let Yc : Fin n → Bool := fun v => partSet c1 j v && (B v == bB)
  let pairs := listProd (finList k2) (finList k2)
  let L : Fin k2 × Fin k2 → Fin n → Bool :=
    fun p => if π p.1 = i ∧ π p.2 = j ∧ fA p.1 = bA ∧ fB p.2 = bB then partSet c2 p.1 else fun _ => false
  let R : Fin k2 × Fin k2 → Fin n → Bool :=
    fun p => if π p.1 = i ∧ π p.2 = j ∧ fA p.1 = bA ∧ fB p.2 = bB then partSet c2 p.2 else fun _ => false
  have hzero_card : card (fun _ : Fin n => false) = 0 :=
    sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  have hzero_edges : edges G (fun _ : Fin n => false) (fun _ : Fin n => false) = 0 :=
    sumNat_eq_zero_of_all_zero _ _ (fun _ _ => rfl)
  have hcard_i : Q.sumNat (finList k2) (fun i' => if π i' = i ∧ fA i' = bA then card (partSet c2 i') else 0) = card Xc := by
    unfold card partSet Xc
    have h1 : Q.sumNat (finList k2) (fun i' =>
        if π i' = i ∧ fA i' = bA then Q.sumNat (finList n) (fun v => if decide (c2 v = i') then 1 else 0) else 0) =
        Q.sumNat (finList k2) (fun i' =>
          Q.sumNat (finList n) (fun v => if π i' = i ∧ fA i' = bA ∧ c2 v = i' then 1 else 0)) := by
      apply Q.sumNat_eq_of_eq; intro i' _
      by_cases hcond : π i' = i ∧ fA i' = bA
      · simp only [hcond, ite_true, true_and]
        apply Q.sumNat_eq_of_eq; intro v _; simp
      · simp only [hcond, ite_false]
        symm; apply sumNat_eq_zero_of_all_zero; intro v _
        have hno : ¬ (π i' = i ∧ fA i' = bA ∧ c2 v = i') := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp [hno]
    rw [h1, Q.sumNat_swap]
    apply Q.sumNat_eq_of_eq; intro v _
    show Q.sumNat (finList k2) (fun i' => if π i' = i ∧ fA i' = bA ∧ c2 v = i' then 1 else 0) =
         if (decide (c1 v = i) && (A v == bA)) = true then 1 else 0
    by_cases hv : c1 v = i ∧ A v = bA
    · rcases hv with ⟨hv1, hv2⟩
      have hrhs : (if decide (c1 v = i) && (A v == bA) then 1 else 0) = 1 := by simp [hv1, hv2]
      rw [hrhs]
      have hsingle : Q.sumNat (finList k2) (fun i' => if π i' = i ∧ fA i' = bA ∧ c2 v = i' then 1 else 0) =
          Q.sumNat (finList k2) (fun i' => if i' = c2 v then 1 else 0) := by
        apply Q.sumNat_eq_of_eq; intro i' _
        by_cases hi : i' = c2 v
        · subst hi
          have hpi : π (c2 v) = i := by rw [href v, hv1]
          have hf : fA (c2 v) = bA := by rw [← hA (c2 v) hpi v rfl, hv2]
          simp [hpi, hf]
        · have hne : c2 v ≠ i' := fun h => hi h.symm; simp [hi, hne]
      rw [hsingle, sumNat_fin_single]
    · have hrhs : (if decide (c1 v = i) && (A v == bA) then 1 else 0) = 0 := by
        by_cases hv1 : c1 v = i <;> by_cases hv2 : A v = bA
        · exact absurd ⟨hv1, hv2⟩ hv
        all_goals simp [hv1, hv2]
      rw [hrhs]
      apply sumNat_eq_zero_of_all_zero; intro i' _
      have hno : ¬ (π i' = i ∧ fA i' = bA ∧ c2 v = i') := by
        rintro ⟨h1, h2, h3⟩
        apply hv
        refine ⟨by rw [← href v, h3, h1], by rw [hA i' h1 v h3, h2]⟩
      simp [hno]
  have hcard_j : Q.sumNat (finList k2) (fun j' => if π j' = j ∧ fB j' = bB then card (partSet c2 j') else 0) = card Yc := by
    unfold card partSet Yc
    have h1 : Q.sumNat (finList k2) (fun j' =>
        if π j' = j ∧ fB j' = bB then Q.sumNat (finList n) (fun v => if decide (c2 v = j') then 1 else 0) else 0) =
        Q.sumNat (finList k2) (fun j' =>
          Q.sumNat (finList n) (fun v => if π j' = j ∧ fB j' = bB ∧ c2 v = j' then 1 else 0)) := by
      apply Q.sumNat_eq_of_eq; intro j' _
      by_cases hcond : π j' = j ∧ fB j' = bB
      · simp only [hcond, ite_true, true_and]
        apply Q.sumNat_eq_of_eq; intro v _; simp
      · simp only [hcond, ite_false]
        symm; apply sumNat_eq_zero_of_all_zero; intro v _
        have hno : ¬ (π j' = j ∧ fB j' = bB ∧ c2 v = j') := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp [hno]
    rw [h1, Q.sumNat_swap]
    apply Q.sumNat_eq_of_eq; intro v _
    show Q.sumNat (finList k2) (fun j' => if π j' = j ∧ fB j' = bB ∧ c2 v = j' then 1 else 0) =
         if (decide (c1 v = j) && (B v == bB)) = true then 1 else 0
    by_cases hv : c1 v = j ∧ B v = bB
    · rcases hv with ⟨hv1, hv2⟩
      have hrhs : (if decide (c1 v = j) && (B v == bB) then 1 else 0) = 1 := by simp [hv1, hv2]
      rw [hrhs]
      have hsingle : Q.sumNat (finList k2) (fun j' => if π j' = j ∧ fB j' = bB ∧ c2 v = j' then 1 else 0) =
          Q.sumNat (finList k2) (fun j' => if j' = c2 v then 1 else 0) := by
        apply Q.sumNat_eq_of_eq; intro j' _
        by_cases hj : j' = c2 v
        · subst hj
          have hpj : π (c2 v) = j := by rw [href v, hv1]
          have hf : fB (c2 v) = bB := by rw [← hB (c2 v) hpj v rfl, hv2]
          simp [hpj, hf]
        · have hne : c2 v ≠ j' := fun h => hj h.symm; simp [hj, hne]
      rw [hsingle, sumNat_fin_single]
    · have hrhs : (if decide (c1 v = j) && (B v == bB) then 1 else 0) = 0 := by
        by_cases hv1 : c1 v = j <;> by_cases hv2 : B v = bB
        · exact absurd ⟨hv1, hv2⟩ hv
        all_goals simp [hv1, hv2]
      rw [hrhs]
      apply sumNat_eq_zero_of_all_zero; intro j' _
      have hno : ¬ (π j' = j ∧ fB j' = bB ∧ c2 v = j') := by
        rintro ⟨h1, h2, h3⟩
        apply hv
        refine ⟨by rw [← href v, h3, h1], by rw [hB j' h1 v h3, h2]⟩
      simp [hno]
  have hW : Q.sumQ pairs (fun p => cardQ (L p) * cardQ (R p)) = cardQ Xc * cardQ Yc := by
    rw [sumQ_listProd]
    have hinner : ∀ i' : Fin k2,
        Q.sumQ (finList k2) (fun j' => cardQ (L (i', j')) * cardQ (R (i', j'))) =
        if π i' = i ∧ fA i' = bA then cardQ (partSet c2 i') * cardQ Yc else 0 := by
      intro i'
      by_cases hi : π i' = i ∧ fA i' = bA
      · simp only [hi]
        have h1 : Q.sumQ (finList k2) (fun j' => cardQ (L (i', j')) * cardQ (R (i', j'))) =
            cardQ (partSet c2 i') * Q.sumQ (finList k2) (fun j' =>
              if π j' = j ∧ fB j' = bB then cardQ (partSet c2 j') else 0) := by
          rw [← Q.sumQ_mul_left]
          apply Q.sumQ_eq_of_eq; intro j' _
          show cardQ (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 i' else fun _ => false) *
               cardQ (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 j' else fun _ => false) = _
          by_cases hj : π j' = j ∧ fB j' = bB
          · simp [hi.1, hi.2, hj.1, hj.2]
          · have hno : ¬ (π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB) :=
              fun ⟨_, h2, _, h4⟩ => hj ⟨h2, h4⟩
            simp [hj, hno, cardQ, hzero_card, Q.ofNat_zero, Q.mul_zero]
        rw [h1]
        congr 1
        have hcj : Q.sumQ (finList k2) (fun j' => if π j' = j ∧ fB j' = bB then cardQ (partSet c2 j') else 0) =
            Q.ofNat (Q.sumNat (finList k2) (fun j' => if π j' = j ∧ fB j' = bB then card (partSet c2 j') else 0)) := by
          rw [Q.ofNat_sumNat]
          apply Q.sumQ_eq_of_eq; intro j' _
          by_cases hj : π j' = j ∧ fB j' = bB <;> simp [hj, cardQ, Q.ofNat_zero]
        rw [hcj, hcard_j]; rfl
      · simp only [hi, ite_false]
        rw [← Q.sumQ_zero (finList k2)]
        apply Q.sumQ_eq_of_eq; intro j' _
        show cardQ (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 i' else fun _ => false) *
             cardQ (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 j' else fun _ => false) = 0
        have hno : ¬ (π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB) := fun ⟨h1, _, h3, _⟩ => hi ⟨h1, h3⟩
        simp [hno, cardQ, hzero_card, Q.ofNat_zero, Q.zero_mul]
    rw [Q.sumQ_eq_of_eq _ _ _ (fun i' _ => hinner i')]
    have h2 : Q.sumQ (finList k2) (fun i' =>
        if π i' = i ∧ fA i' = bA then cardQ (partSet c2 i') * cardQ Yc else 0) =
        Q.sumQ (finList k2) (fun i' => if π i' = i ∧ fA i' = bA then cardQ (partSet c2 i') else 0) *
        cardQ Yc := by
      rw [← Q.sumQ_mul_right]
      apply Q.sumQ_eq_of_eq; intro i' _
      by_cases hi : π i' = i ∧ fA i' = bA <;> simp [hi, Q.zero_mul]
    rw [h2]
    congr 1
    have hci : Q.sumQ (finList k2) (fun i' => if π i' = i ∧ fA i' = bA then cardQ (partSet c2 i') else 0) =
        Q.ofNat (Q.sumNat (finList k2) (fun i' => if π i' = i ∧ fA i' = bA then card (partSet c2 i') else 0)) := by
      rw [Q.ofNat_sumNat]
      apply Q.sumQ_eq_of_eq; intro i' _
      by_cases hi : π i' = i ∧ fA i' = bA <;> simp [hi, cardQ, Q.ofNat_zero]
    rw [hci, hcard_i]; rfl
  have hE_nat : Q.sumNat (finList k2) (fun i' => Q.sumNat (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
      then edges G (partSet c2 i') (partSet c2 j') else 0)) = edges G Xc Yc := by
    have hre : ∀ i' j' : Fin k2,
        (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
         then edges G (partSet c2 i') (partSet c2 j') else 0) =
        Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
          if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB ∧
             c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0)) := by
      intro i' j'
      by_cases hcond : π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
      · simp only [hcond, ite_true, true_and]
        rw [edges_eq_double_sum]
        apply Q.sumNat_eq_of_eq; intro u _
        apply Q.sumNat_eq_of_eq; intro v _
        unfold partSet
        by_cases hu : c2 u = i' <;> by_cases hv : c2 v = j' <;> cases hG : G.adj u v <;> simp [hu, hv]
      · simp only [hcond, ite_false]
        symm
        apply sumNat_eq_zero_of_all_zero; intro u _
        apply sumNat_eq_zero_of_all_zero; intro v _
        have hno : ¬ (π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB ∧
            c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true) := fun ⟨h1, h2, h3, h4, _⟩ => hcond ⟨h1, h2, h3, h4⟩
        simp [hno]
    rw [Q.sumNat_eq_of_eq _ _ _ (fun i' _ => Q.sumNat_eq_of_eq _ _ _ (fun j' _ => hre i' j'))]
    have hs1 : ∀ i' : Fin k2,
        Q.sumNat (finList k2) (fun j' => Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
          if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB ∧
             c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0))) =
        Q.sumNat (finList n) (fun u => Q.sumNat (finList n) (fun v =>
          if π i' = i ∧ fA i' = bA ∧ c2 u = i' ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true then 1 else 0)) := by
      intro i'
      rw [Q.sumNat_swap]
      apply Q.sumNat_eq_of_eq; intro u _
      rw [Q.sumNat_swap]
      apply Q.sumNat_eq_of_eq; intro v _
      by_cases hc : π i' = i ∧ fA i' = bA ∧ c2 u = i' ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩
        have hsingle : Q.sumNat (finList k2) (fun j' =>
            if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB ∧
               c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true then 1 else 0) =
            Q.sumNat (finList k2) (fun j' => if j' = c2 v then 1 else 0) := by
          apply Q.sumNat_eq_of_eq; intro j' _
          by_cases hj : j' = c2 v
          · subst hj
            have hpj : π (c2 v) = j := by rw [href v, h4]
            have hfb : fB (c2 v) = bB := by rw [← hB (c2 v) hpj v rfl, h5]
            simp [h1, h2, h3, h6, hpj, hfb]
          · have hne : c2 v ≠ j' := fun h => hj h.symm; simp [hj, hne]
        rw [hsingle, sumNat_fin_single]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        apply sumNat_eq_zero_of_all_zero; intro j' _
        have hno : ¬ (π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB ∧
            c2 u = i' ∧ c2 v = j' ∧ G.adj u v = true) := by
          rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
          apply hc
          refine ⟨h1, h3, h5, by rw [← href v, h6, h2], by rw [hB j' h2 v h6, h4], h7⟩
        simp [hno]
    rw [Q.sumNat_eq_of_eq _ _ _ (fun i' _ => hs1 i'), Q.sumNat_swap, edges_eq_double_sum]
    apply Q.sumNat_eq_of_eq; intro u _
    rw [Q.sumNat_swap]
    apply Q.sumNat_eq_of_eq; intro v _
    show Q.sumNat (finList k2) (fun i' =>
        if π i' = i ∧ fA i' = bA ∧ c2 u = i' ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true then 1 else 0) =
      if ((decide (c1 u = i) && (A u == bA)) && (decide (c1 v = j) && (B v == bB)) && G.adj u v) = true
      then 1 else 0
    by_cases hc : c1 u = i ∧ A u = bA ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true
    · rcases hc with ⟨h1, h2, h3, h4, h5⟩
      have hrhs : (if (decide (c1 u = i) && (A u == bA)) && (decide (c1 v = j) && (B v == bB)) && G.adj u v
          then 1 else 0) = 1 := by simp [h1, h2, h3, h4, h5]
      rw [hrhs]
      have hsingle : Q.sumNat (finList k2) (fun i' =>
          if π i' = i ∧ fA i' = bA ∧ c2 u = i' ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true then 1 else 0) =
          Q.sumNat (finList k2) (fun i' => if i' = c2 u then 1 else 0) := by
        apply Q.sumNat_eq_of_eq; intro i' _
        by_cases hi : i' = c2 u
        · subst hi
          have hpi : π (c2 u) = i := by rw [href u, h1]
          have hfa : fA (c2 u) = bA := by rw [← hA (c2 u) hpi u rfl, h2]
          simp [hpi, hfa, h3, h4, h5]
        · have hne : c2 u ≠ i' := fun h => hi h.symm; simp [hi, hne]
      rw [hsingle, sumNat_fin_single]
    · have hrhs : (if (decide (c1 u = i) && (A u == bA)) && (decide (c1 v = j) && (B v == bB)) && G.adj u v
          then 1 else 0) = 0 := by
        by_cases h1 : c1 u = i <;> by_cases h2 : A u = bA <;>
        by_cases h3 : c1 v = j <;> by_cases h4 : B v = bB <;> cases h5 : G.adj u v
        · simp [h1, h2, h3, h4]
        · exact absurd ⟨h1, h2, h3, h4, h5⟩ hc
        all_goals simp [h1, h2, h3, h4]
      rw [hrhs]
      apply sumNat_eq_zero_of_all_zero; intro i' _
      have hno : ¬ (π i' = i ∧ fA i' = bA ∧ c2 u = i' ∧ c1 v = j ∧ B v = bB ∧ G.adj u v = true) := by
        rintro ⟨h1, h2, h3, h4, h5, h6⟩
        apply hc
        refine ⟨by rw [← href u, h3, h1], by rw [hA i' h1 u h3, h2], h4, h5, h6⟩
      simp [hno]
  have hE : Q.sumQ pairs (fun p => edgesQ G (L p) (R p)) = edgesQ G Xc Yc := by
    rw [sumQ_listProd]
    unfold edgesQ
    rw [← hE_nat, Q.ofNat_sumNat]
    apply Q.sumQ_eq_of_eq; intro i' _
    rw [Q.ofNat_sumNat]
    apply Q.sumQ_eq_of_eq; intro j' _
    show Q.ofNat (edges G (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 i' else fun _ => false)
                          (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 j' else fun _ => false)) = _
    by_cases hcond : π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
    · simp [hcond]
    · simp [hcond, hzero_edges]
  have hmain := pairEnergy_le_sum_family G Xc Yc pairs L R hW hE
  rw [sumQ_listProd] at hmain
  have hpe_eq : Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' => pairEnergy G (L (i', j')) (R (i', j')))) =
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
        then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
    apply Q.sumQ_eq_of_eq; intro i' _
    apply Q.sumQ_eq_of_eq; intro j' _
    show pairEnergy G (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 i' else fun _ => false)
                      (if π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB then partSet c2 j' else fun _ => false) = _
    by_cases hcond : π i' = i ∧ π j' = j ∧ fA i' = bA ∧ fB j' = bB
    · simp [hcond]
    · simp only [hcond, ite_false]
      exact pairEnergy_eq_zero_of_zero G _ _ (by simp [hzero_card])
  rw [← hpe_eq]
  exact hmain

/-- **THEOREM (Exact Irregular-Pair Energy Increment under Refinement):**
If `c2` refines `c1` via `π` and respects an irregular witness `(A, B)` of `(V_i, V_j)`,
then the refined energy over the `(i, j)` fiber strictly increases by at least
`ε^4 * |V_i| * |V_j|`. -/
theorem energy_increment_of_irregular_pair {n k1 k2 : Nat} (G : SimpleGraph n)
    {ε : Q} (hε : 0 < ε) {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1} {π : Fin k2 → Fin k1}
    (href : Refines c2 c1 π) (i j : Fin k1) (A B : Fin n → Bool)
    (hwit : IsIrregWitness G ε (partSet c1 i) (partSet c1 j) A B)
    (fA fB : Fin k2 → Bool) (hA : RespectsSubset c2 π i A fA) (hB : RespectsSubset c2 π j B fB) :
    pairEnergy G (partSet c1 i) (partSet c1 j) +
      Q.sq (Q.sq ε) * (cardQ (partSet c1 i) * cardQ (partSet c1 j)) ≤
    Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
      if π i' = i ∧ π j' = j then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
  have h4 := four_cell_energy_increment G hε (partSet c1 i) (partSet c1 j) A B hwit
  dsimp only at h4
  have hcTT := fiber_cell_energy_ge G href i j A B fA fB hA hB true true
  have hcTF := fiber_cell_energy_ge G href i j A B fA fB hA hB true false
  have hcFT := fiber_cell_energy_ge G href i j A B fA fB hA hB false true
  have hcFF := fiber_cell_energy_ge G href i j A B fA fB hA hB false false
  have hTT_eq : pairEnergy G (fun v => partSet c1 i v && A v) (fun v => partSet c1 j v && B v) =
      pairEnergy G (fun v => partSet c1 i v && (A v == true)) (fun v => partSet c1 j v && (B v == true)) :=
    pairEnergy_eq_of_ext G (fun v => by cases A v <;> simp) (fun v => by cases B v <;> simp)
  have hTF_eq : pairEnergy G (fun v => partSet c1 i v && A v) (fun v => partSet c1 j v && !B v) =
      pairEnergy G (fun v => partSet c1 i v && (A v == true)) (fun v => partSet c1 j v && (B v == false)) :=
    pairEnergy_eq_of_ext G (fun v => by cases A v <;> simp) (fun v => by cases B v <;> simp)
  have hFT_eq : pairEnergy G (fun v => partSet c1 i v && !A v) (fun v => partSet c1 j v && B v) =
      pairEnergy G (fun v => partSet c1 i v && (A v == false)) (fun v => partSet c1 j v && (B v == true)) :=
    pairEnergy_eq_of_ext G (fun v => by cases A v <;> simp) (fun v => by cases B v <;> simp)
  have hFF_eq : pairEnergy G (fun v => partSet c1 i v && !A v) (fun v => partSet c1 j v && !B v) =
      pairEnergy G (fun v => partSet c1 i v && (A v == false)) (fun v => partSet c1 j v && (B v == false)) :=
    pairEnergy_eq_of_ext G (fun v => by cases A v <;> simp) (fun v => by cases B v <;> simp)
  rw [hTT_eq, hTF_eq, hFT_eq, hFF_eq] at h4
  have hsum4 := Q.add_le_add (Q.add_le_add (Q.add_le_add hcTT hcTF) hcFT) hcFF
  have hcombine :
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j ∧ fA i' = true ∧ fB j' = true then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) +
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j ∧ fA i' = true ∧ fB j' = false then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) +
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j ∧ fA i' = false ∧ fB j' = true then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) +
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j ∧ fA i' = false ∧ fB j' = false then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) =
      Q.sumQ (finList k2) (fun i' => Q.sumQ (finList k2) (fun j' =>
        if π i' = i ∧ π j' = j then pairEnergy G (partSet c2 i') (partSet c2 j') else 0)) := by
    rw [← Q.sumQ_add, ← Q.sumQ_add, ← Q.sumQ_add]
    apply Q.sumQ_eq_of_eq; intro i' _
    rw [← Q.sumQ_add, ← Q.sumQ_add, ← Q.sumQ_add]
    apply Q.sumQ_eq_of_eq; intro j' _
    by_cases hpi : π i' = i ∧ π j' = j
    · cases hfa : fA i' <;> cases hfb : fB j' <;> simp [hpi.1, hpi.2, Q.zero_add, Q.add_zero]
    · have h1 : ¬ (π i' = i ∧ π j' = j ∧ fA i' = true ∧ fB j' = true) := fun ⟨a, b, _⟩ => hpi ⟨a, b⟩
      have h2 : ¬ (π i' = i ∧ π j' = j ∧ fA i' = true ∧ fB j' = false) := fun ⟨a, b, _⟩ => hpi ⟨a, b⟩
      have h3 : ¬ (π i' = i ∧ π j' = j ∧ fA i' = false ∧ fB j' = true) := fun ⟨a, b, _⟩ => hpi ⟨a, b⟩
      have h4' : ¬ (π i' = i ∧ π j' = j ∧ fA i' = false ∧ fB j' = false) := fun ⟨a, b, _⟩ => hpi ⟨a, b⟩
      simp [hpi, h1, h2, h3, h4', Q.zero_add]
  rw [hcombine] at hsum4
  exact Q.le_trans h4 hsum4

/-- Refining a partition never increases the diagonal squared weight `∑_i |V_i|^2`. -/
theorem diag_sq_refinement_le {n k1 k2 : Nat} {c2 : Fin n → Fin k2} {c1 : Fin n → Fin k1}
    {π : Fin k2 → Fin k1} (href : Refines c2 c1 π) :
    diagSqWeight c2 ≤ diagSqWeight c1 := by
  unfold diagSqWeight
  rw [← sumNat_fiber π (fun i' => card (partSet c2 i') * card (partSet c2 i'))]
  apply Q.sumNat_le_sumNat
  intro i _
  rw [← card_fiber_of_refines href i]
  have h1 : Q.sumNat (finList k2) (fun i' => if π i' = i then card (partSet c2 i') * card (partSet c2 i') else 0) =
      Q.sumNat (finList k2) (fun i' =>
        (if π i' = i then card (partSet c2 i') else 0) * (if π i' = i then card (partSet c2 i') else 0)) := by
    apply Q.sumNat_eq_of_eq; intro i' _
    by_cases hpi : π i' = i <;> simp [hpi]
  rw [h1]
  exact sumNat_sq_le_sq_sumNat (finList k2) (fun i' => if π i' = i then card (partSet c2 i') else 0)

end Regularity
