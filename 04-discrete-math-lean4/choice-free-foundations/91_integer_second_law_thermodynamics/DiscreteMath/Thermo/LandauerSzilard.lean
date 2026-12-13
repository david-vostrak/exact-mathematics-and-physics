-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Landauer Erasure and Szilard Engine in Counting Form over `Nat`

Core Lean 4 (`Init` only). Entropies are represented by cardinalities of finite lists of
microstates or by the multiplicative quantity `Π(p) = ∏ p_i^{p_i}`.

1. Constructive finite-set counting: duplicate-free lists, a pigeonhole bound, and
   cardinality conservation under injective and bijective maps.
2. Landauer erasure in counting form: any globally injective map that resets an
   `m`-state memory to one state multiplies the accessible bath cardinality by at least
   `m`; the `k`-bit case gives the factor `2^k`.
3. Multiplicative entropy `Π(p)`: invariance under relabelling, the product-state
   identity, integer AM–GM, the multiplicative Gibbs inequality, subadditivity, and the
   entropy–heat trade-off including correlated final states.
4. A discrete 4-step Szilard cycle: work bound `w_ext ≤ m`, the erasure cost of the reset,
   bath non-contraction over the cycle, and a no-go statement for any globally injective
   cyclic evolution of gas, memory and bath.
5. Concrete witnesses for 1-bit and 3-bit erasure, a complete 1-bit Szilard cycle, and a
   correlated final state.

Scope: heat and work are represented by multiplicative changes of microstate counts;
the factor `k_B T ln 2` appears only through this counting correspondence.
-/

namespace DiscreteMath.Thermo.LandauerSzilard

/-!
## Section 1: Constructive Finite-Set Counting (`NoDup`), Injection Cardinality,
and Combinatorial Liouville Conservation
-/

/-- Duplicate-free finite list (constructive finite set representation). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Remove the first occurrence of `x` from `xs` using decidable equality. -/
def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseOne x ys

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hne : y ≠ x) (hmem : y ∈ xs) : y ∈ eraseOne x xs := by
  induction xs with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseOne]
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      cases hmem with
      | head => exact absurd rfl hne
      | tail _ h => exact h
    · simp only [hxz, ↓reduceIte]
      cases hmem with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (ih h)

theorem length_eraseOne_succ {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hmem : x ∈ xs) : (eraseOne x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseOne]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp only [hxz, ↓reduceIte]
      cases hmem with
      | head => exact absurd rfl hxz
      | tail _ h =>
        simp only [List.length_cons]
        have hlen := ih h
        omega

/-- Constructive Pigeonhole / Subset Cardinality Bound: any duplicate-free list
    whose elements all lie in `ys` has length at most `ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : NoDup xs) (hsub : ∀ a, a ∈ xs → a ∈ ys) : xs.length ≤ ys.length := by
  induction hx generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons x xs hnot hx ih =>
    have hxmem : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ a, a ∈ xs → a ∈ eraseOne x ys := by
      intro a ha
      have hne : a ≠ x := fun h => hnot (h ▸ ha)
      exact mem_eraseOne_of_ne hne (hsub a (List.Mem.tail _ ha))
    have hle := ih hsub'
    have hlen := length_eraseOne_succ hxmem
    simp only [List.length_cons]
    omega

theorem mem_map_iff {α β : Type} {f : α → β} {xs : List α} {b : β} :
    b ∈ xs.map f ↔ ∃ a, a ∈ xs ∧ f a = b := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨_, h, _⟩; cases h
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨x, List.Mem.head _, rfl⟩
      | tail _ h =>
        have ⟨a, ha, hfa⟩ := ih.mp h
        exact ⟨a, List.Mem.tail _ ha, hfa⟩
    · intro ⟨a, ha, hfa⟩
      cases ha with
      | head =>
        subst hfa
        exact List.Mem.head _
      | tail _ h =>
        exact List.Mem.tail _ (ih.mpr ⟨a, h, hfa⟩)

/-- An injective map on `xs` preserves `NoDup`. -/
theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {xs : List α}
    (hx : NoDup xs)
    (hinj : ∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → f a₁ = f a₂ → a₁ = a₂) :
    NoDup (xs.map f) := by
  induction hx with
  | nil => exact NoDup.nil
  | @cons x xs hnot hx ih =>
    apply NoDup.cons
    · intro hmem
      have ⟨a, ha, hfa⟩ := mem_map_iff.mp hmem
      have hax : a = x := hinj a x (List.Mem.tail _ ha) (List.Mem.head _) hfa
      exact hnot (hax ▸ ha)
    · apply ih
      intro a₁ a₂ h₁ h₂ heq
      exact hinj a₁ a₂ (List.Mem.tail _ h₁) (List.Mem.tail _ h₂) heq

/-- **Combinatorial Liouville Inequality**: any injective micro-evolution
    mapping a duplicate-free accessible region `A` into a finite region `B`
    cannot shrink cardinality: `|A| ≤ |B|`. -/
theorem liouville_injective_card_le {α β : Type} [DecidableEq β]
    {U : α → β} {A : List α} {B : List β}
    (hA : NoDup A)
    (hinj : ∀ x₁ x₂, x₁ ∈ A → x₂ ∈ A → U x₁ = U x₂ → x₁ = x₂)
    (hmaps : ∀ x, x ∈ A → U x ∈ B) :
    A.length ≤ B.length := by
  have hnodup : NoDup (A.map U) := nodup_map_of_inj_on hA hinj
  have hsub : ∀ y, y ∈ A.map U → y ∈ B := by
    intro y hy
    have ⟨x, hx, hux⟩ := mem_map_iff.mp hy
    exact hux ▸ hmaps x hx
  have hle := nodup_length_le_of_subset hnodup hsub
  simpa [List.length_map] using hle

/-- **Exact Combinatorial Liouville Bijection Conservation Theorem**:
    any bijective (logically reversible) micro-evolution between finite
    phase-space sets `A` and `B` preserves exact microstate cardinality `|A| = |B|`. -/
theorem liouville_bijection_card_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {U : α → β} {Uinv : β → α} {A : List α} {B : List β}
    (hA : NoDup A) (hB : NoDup B)
    (hmaps : ∀ x, x ∈ A → U x ∈ B)
    (hmapsInv : ∀ y, y ∈ B → Uinv y ∈ A)
    (hleft : ∀ x, x ∈ A → Uinv (U x) = x)
    (hright : ∀ y, y ∈ B → U (Uinv y) = y) :
    A.length = B.length := by
  have hle₁ : A.length ≤ B.length :=
    liouville_injective_card_le hA
      (fun x₁ x₂ hx₁ hx₂ heq => by
        have h1 := hleft x₁ hx₁
        have h2 := hleft x₂ hx₂
        rw [heq] at h1
        exact h1.symm.trans h2)
      hmaps
  have hle₂ : B.length ≤ A.length :=
    liouville_injective_card_le hB
      (fun y₁ y₂ hy₁ hy₂ heq => by
        have h1 := hright y₁ hy₁
        have h2 := hright y₂ hy₂
        rw [heq] at h1
        exact h1.symm.trans h2)
      hmapsInv
  exact Nat.le_antisymm hle₁ hle₂

/-- Length is preserved by `List.map`. -/
theorem length_map_eq {α β : Type} {U : α → β} {A : List α} :
    (A.map U).length = A.length :=
  List.length_map U

/-- Constructive Cartesian product of two lists. -/
def cartProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun a => ys.map (fun b => (a, b)))

theorem mem_append_iff {α : Type} {a : α} {xs ys : List α} :
    a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys :=
  List.mem_append

theorem mem_cartProd {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ cartProd xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  induction xs with
  | nil =>
    simp [cartProd]
  | cons x xs ih =>
    simp only [cartProd, List.flatMap_cons, List.mem_append]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        have ⟨b, hb, hpair⟩ := mem_map_iff.mp h1
        cases p with
        | mk p1 p2 =>
          injection hpair with hp1 hp2
          subst hp1; subst hp2
          exact ⟨List.Mem.head _, hb⟩
      | inr h2 =>
        have ⟨h1, h2⟩ := ih.mp h2
        exact ⟨List.Mem.tail _ h1, h2⟩
    · intro ⟨h1, h2⟩
      cases h1 with
      | head =>
        left
        exact mem_map_iff.mpr ⟨p.2, h2, by cases p; rfl⟩
      | tail _ h1' =>
        right
        exact ih.mpr ⟨h1', h2⟩

theorem length_cartProd {α β : Type} (xs : List α) (ys : List β) :
    (cartProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartProd]
  | cons x xs ih =>
    simp only [cartProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have hih : (cartProd xs ys).length = xs.length * ys.length := ih
    rw [show (List.flatMap (fun a => List.map (fun b => (a, b)) ys) xs).length = (cartProd xs ys).length from rfl]
    rw [hih, Nat.succ_mul, Nat.add_comm]

theorem nodup_append {α : Type} {xs ys : List α}
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    NoDup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x xs hnot hx ih =>
    apply NoDup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl h1 => exact hnot h1
      | inr h2 => exact hdisj x (List.Mem.head _) h2
    · exact ih (fun a ha => hdisj a (List.Mem.tail _ ha))

theorem nodup_cartProd {α β : Type} {xs : List α} {ys : List β}
    (hx : NoDup xs) (hy : NoDup ys) : NoDup (cartProd xs ys) := by
  induction hx with
  | nil => exact NoDup.nil
  | @cons x xs hnot hx ih =>
    simp only [cartProd, List.flatMap_cons]
    apply nodup_append
    · apply nodup_map_of_inj_on hy
      intro b₁ b₂ _ _ heq
      injection heq
    · exact ih
    · intro p hp hmem
      have ⟨b, _, hpair⟩ := mem_map_iff.mp hp
      have ⟨hp1, _⟩ := mem_cartProd.mp hmem
      rw [← hpair] at hp1
      exact hnot hp1

/-!
## Section 2: Exact Multiplicative Landauer Erasure Principle
-/

/-- **Exact Multiplicative Landauer Erasure Theorem (General `m`-to-`1` Reset)**:
    Suppose a memory register has `m = M_in.length` distinct logical states `M_in`
    and a thermal bath starts in accessible microstates `B_in`. Any microscopically
    reversible (globally injective) physical evolution `U : α × β → α × β` that
    deterministically resets every `(x, b) ∈ M_in × B_in` to a single reset state `x0`
    while landing the bath in `B_out` MUST expand the accessible bath cardinality
    by an exact multiplicative factor at least `m`:

        M_in.length * B_in.length ≤ B_out.length -/
theorem landauer_erasure_bath_expansion_exact {α β : Type} [DecidableEq β]
    {U : α × β → α × β} {M_in : List α} {B_in B_out : List β} {x0 : α}
    (hM : NoDup M_in) (hBin : NoDup B_in)
    (hinj : ∀ s₁ s₂, s₁ ∈ cartProd M_in B_in → s₂ ∈ cartProd M_in B_in → U s₁ = U s₂ → s₁ = s₂)
    (hreset : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).1 = x0)
    (hbath : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).2 ∈ B_out) :
    M_in.length * B_in.length ≤ B_out.length := by
  let projB : α × β → β := fun s => (U s).2
  have hprod : NoDup (cartProd M_in B_in) := nodup_cartProd hM hBin
  have hinjB : ∀ s₁ s₂, s₁ ∈ cartProd M_in B_in → s₂ ∈ cartProd M_in B_in →
      projB s₁ = projB s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ heq2
    have ⟨h1a, h1b⟩ := mem_cartProd.mp hs₁
    have ⟨h2a, h2b⟩ := mem_cartProd.mp hs₂
    have heq1 : (U s₁).1 = (U s₂).1 := by
      have r1 := hreset s₁.1 s₁.2 h1a h1b
      have r2 := hreset s₂.1 s₂.2 h2a h2b
      exact r1.trans r2.symm
    have hU : U s₁ = U s₂ := by
      cases hu1 : U s₁ with
      | mk a1 b1 =>
        cases hu2 : U s₂ with
        | mk a2 b2 =>
          rw [hu1, hu2] at heq1
          simp only [projB, hu1, hu2] at heq2
          subst heq1; subst heq2; rfl
    exact hinj s₁ s₂ hs₁ hs₂ hU
  have hmapsB : ∀ s, s ∈ cartProd M_in B_in → projB s ∈ B_out := by
    intro s hs
    have ⟨ha, hb⟩ := mem_cartProd.mp hs
    exact hbath s.1 s.2 ha hb
  have hle := liouville_injective_card_le hprod hinjB hmapsB
  rwa [length_cartProd] at hle

/-- **Exact `k`-Bit Multiplicative Landauer Erasure Theorem**:
    Erasing a `k`-bit memory register (`|M_in| = 2^k`) to a single blank state
    forces the accessible thermal bath cardinality to expand by an exact factor
    of at least `2^k`: `2^k * |B_in| ≤ |B_out|`. -/
theorem landauer_k_bit_erasure_exact {α β : Type} [DecidableEq β]
    {U : α × β → α × β} {M_in : List α} {B_in B_out : List β} {x0 : α} {k : Nat}
    (hM : NoDup M_in) (hBin : NoDup B_in) (hbits : M_in.length = 2 ^ k)
    (hinj : ∀ s₁ s₂, s₁ ∈ cartProd M_in B_in → s₂ ∈ cartProd M_in B_in → U s₁ = U s₂ → s₁ = s₂)
    (hreset : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).1 = x0)
    (hbath : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).2 ∈ B_out) :
    2 ^ k * B_in.length ≤ B_out.length := by
  rw [← hbits]
  exact landauer_erasure_bath_expansion_exact hM hBin hinj hreset hbath

/-- **Exact Partial Logical Compression Landauer Theorem**:
    Any microscopically injective evolution compressing memory `M_in` into `M_out`
    and mapping bath `B_in` into `B_out` satisfies the division-free phase-space bound
    `|M_in| * |B_in| ≤ |M_out| * |B_out|`. -/
theorem landauer_partial_compression_exact {α β : Type} [DecidableEq α] [DecidableEq β]
    {U : α × β → α × β} {M_in M_out : List α} {B_in B_out : List β}
    (hM : NoDup M_in) (hBin : NoDup B_in)
    (hinj : ∀ s₁ s₂, s₁ ∈ cartProd M_in B_in → s₂ ∈ cartProd M_in B_in → U s₁ = U s₂ → s₁ = s₂)
    (hmapsM : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).1 ∈ M_out)
    (hmapsB : ∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).2 ∈ B_out) :
    M_in.length * B_in.length ≤ M_out.length * B_out.length := by
  have hprod : NoDup (cartProd M_in B_in) := nodup_cartProd hM hBin
  have hmaps : ∀ s, s ∈ cartProd M_in B_in → U s ∈ cartProd M_out B_out := by
    intro s hs
    have ⟨ha, hb⟩ := mem_cartProd.mp hs
    exact mem_cartProd.mpr ⟨hmapsM s.1 s.2 ha hb, hmapsB s.1 s.2 ha hb⟩
  have hle := liouville_injective_card_le hprod hinj hmaps
  rwa [length_cartProd, length_cartProd] at hle

/-!
## Section 3: Exact Multiplicative Entropy `Π(p) = ∏ p_i^{p_i}`,
Bijection Invariance, Constructive Integer AM-GM, Gibbs, Subadditivity,
and Exact Multiplicative Entropy-Heat Tradeoff (Reeb-Wolf / Landauer)
-/

/-- Total count `∑ p_i` of an integer distribution list. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Product `∏ p_i` of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

/-- Exact multiplicative negentropy `Π(p) = ∏_i p_i^{p_i}` (with `0^0 = 1`).
    In continuum notation, `N^N / Π(p) = exp(N · H_Shannon(p / N))`. -/
def mulNegEntropy : List Nat → Nat
  | [] => 1
  | x :: xs => x ^ x * mulNegEntropy xs

/-- Product (independent joint) distribution `p ⊗ q` of two count lists. -/
def prodDist (p q : List Nat) : List Nat :=
  p.flatMap (fun a => q.map (fun b => a * b))

/-- Constructive permutation relation on lists. -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {xs ys : List α} : ListPerm xs ys → ListPerm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : ListPerm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List α} : ListPerm xs ys → ListPerm ys zs → ListPerm xs zs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem mulNegEntropy_append (xs ys : List Nat) :
    mulNegEntropy (xs ++ ys) = mulNegEntropy xs * mulNegEntropy ys := by
  induction xs with
  | nil => simp [mulNegEntropy]
  | cons x xs ih => simp [mulNegEntropy, ih, Nat.mul_assoc]

theorem sumList_perm {p q : List Nat} (hp : ListPerm p q) : sumList p = sumList q := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y xs => simp [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Exact Multiplicative Entropy Conservation Under Micro-Reversible Relabeling**:
    any permutation of microstate/macrostate counts preserves `Π(p) = ∏ p_i^{p_i}` exactly. -/
theorem mulNegEntropy_perm {p q : List Nat} (hp : ListPerm p q) :
    mulNegEntropy p = mulNegEntropy q := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [mulNegEntropy, ih]
  | swap x y xs =>
    simp only [mulNegEntropy]
    rw [← Nat.mul_assoc, Nat.mul_comm (x ^ x) (y ^ y), Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mulNegEntropy_pos (p : List Nat) : 0 < mulNegEntropy p := by
  induction p with
  | nil => decide
  | cons x xs ih =>
    simp only [mulNegEntropy]
    have hx : 0 < x ^ x := by
      cases x with
      | zero => decide
      | succ k => exact Nat.pow_pos (Nat.succ_pos k)
    exact Nat.mul_pos hx ih

theorem sumList_map_mul (c : Nat) (q : List Nat) :
    sumList (q.map (fun b => c * b)) = c * sumList q := by
  induction q with
  | nil => simp [sumList]
  | cons b bs ih =>
    simp only [List.map_cons, sumList, ih]
    rw [Nat.mul_add]

theorem sumList_prodDist (p q : List Nat) :
    sumList (prodDist p q) = sumList p * sumList q := by
  induction p with
  | nil => simp [prodDist, sumList]
  | cons a as ih =>
    simp only [prodDist, List.flatMap_cons, sumList_append, sumList_map_mul, sumList]
    have hih : sumList (prodDist as q) = sumList as * sumList q := ih
    rw [show sumList (List.flatMap (fun a => List.map (fun b => a * b) q) as) = sumList (prodDist as q) from rfl]
    rw [hih, Nat.add_mul]

/-- Scaling identity: `Π(c · q) = c^{c · N_q} · Π(q)^c`. -/
theorem mulNegEntropy_map_mul (c : Nat) (q : List Nat) :
    mulNegEntropy (q.map (fun b => c * b)) = (c ^ c) ^ (sumList q) * (mulNegEntropy q) ^ c := by
  induction q with
  | nil => simp [mulNegEntropy, sumList]
  | cons b bs ih =>
    simp only [List.map_cons, mulNegEntropy, sumList]
    rw [ih]
    have h1 : (c * b) ^ (c * b) = c ^ (c * b) * b ^ (c * b) := Nat.mul_pow c b (c * b)
    have h2 : c ^ (c * b) = (c ^ c) ^ b := Nat.pow_mul c c b
    have h3 : b ^ (c * b) = (b ^ b) ^ c := by
      rw [Nat.mul_comm c b, Nat.pow_mul]
    have h4 : (c ^ c) ^ (b + sumList bs) = (c ^ c) ^ b * (c ^ c) ^ (sumList bs) :=
      Nat.pow_add (c ^ c) b (sumList bs)
    have h5 : (b ^ b * mulNegEntropy bs) ^ c = (b ^ b) ^ c * (mulNegEntropy bs) ^ c :=
      Nat.mul_pow (b ^ b) (mulNegEntropy bs) c
    rw [h1, h2, h3, h4, h5]
    -- Rearrange four factors cleanly
    calc
      ((c ^ c) ^ b * (b ^ b) ^ c) * ((c ^ c) ^ sumList bs * mulNegEntropy bs ^ c)
          = (c ^ c) ^ b * ((b ^ b) ^ c * ((c ^ c) ^ sumList bs * mulNegEntropy bs ^ c)) := by
            rw [Nat.mul_assoc]
      _   = (c ^ c) ^ b * (((c ^ c) ^ sumList bs * (b ^ b) ^ c) * mulNegEntropy bs ^ c) := by
            rw [← Nat.mul_assoc ((b ^ b) ^ c), Nat.mul_comm ((b ^ b) ^ c) ((c ^ c) ^ sumList bs)]
      _   = ((c ^ c) ^ b * (c ^ c) ^ sumList bs) * ((b ^ b) ^ c * mulNegEntropy bs ^ c) := by
            rw [Nat.mul_assoc ((c ^ c) ^ sumList bs), ← Nat.mul_assoc ((c ^ c) ^ b)]

/-- **Exact Product-State Multiplicative Entropy Identity**:
    `Π(p ⊗ q) = Π(p)^{sum q} · Π(q)^{sum p}` (the exact division-free exponential
    of `H(M, B) = H(M) + H(B)` for independent systems). -/
theorem mulNegEntropy_prodDist (p q : List Nat) :
    mulNegEntropy (prodDist p q) = (mulNegEntropy p) ^ (sumList q) * (mulNegEntropy q) ^ (sumList p) := by
  induction p with
  | nil => simp [prodDist, mulNegEntropy, sumList]
  | cons a as ih =>
    simp only [prodDist, List.flatMap_cons, mulNegEntropy_append, mulNegEntropy_map_mul,
               mulNegEntropy, sumList]
    have hih : mulNegEntropy (prodDist as q) = (mulNegEntropy as) ^ (sumList q) * (mulNegEntropy q) ^ (sumList as) := ih
    rw [show mulNegEntropy (List.flatMap (fun a => List.map (fun b => a * b) q) as) = mulNegEntropy (prodDist as q) from rfl]
    rw [hih, Nat.mul_pow, Nat.pow_add]
    calc
      ((a ^ a) ^ sumList q * mulNegEntropy q ^ a) * (mulNegEntropy as ^ sumList q * mulNegEntropy q ^ sumList as)
          = (a ^ a) ^ sumList q * (mulNegEntropy q ^ a * (mulNegEntropy as ^ sumList q * mulNegEntropy q ^ sumList as)) := by
            rw [Nat.mul_assoc]
      _   = (a ^ a) ^ sumList q * ((mulNegEntropy as ^ sumList q * mulNegEntropy q ^ a) * mulNegEntropy q ^ sumList as) := by
            rw [← Nat.mul_assoc (mulNegEntropy q ^ a), Nat.mul_comm (mulNegEntropy q ^ a) (mulNegEntropy as ^ sumList q)]
      _   = ((a ^ a) ^ sumList q * mulNegEntropy as ^ sumList q) * (mulNegEntropy q ^ a * mulNegEntropy q ^ sumList as) := by
            rw [Nat.mul_assoc (mulNegEntropy as ^ sumList q), ← Nat.mul_assoc ((a ^ a) ^ sumList q)]

/-- Strict monotonicity of positive-exponent `Nat` powers: `a^n ≤ b^n` with `n > 0` implies `a ≤ b`. -/
theorem nat_le_of_pow_le_pow {a b n : Nat} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := Nat.lt_of_not_ge hab
    have hpow : b ^ n < a ^ n := by
      cases n with
      | zero => omega
      | succ k =>
        clear hn h hab
        induction k with
        | zero => simpa using hba
        | succ m ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have hle : b ^ (m + 1) ≤ a ^ (m + 1) := Nat.le_of_lt ih
          have hpos : 0 < a ^ (m + 1) := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le b) hba)
          calc
            b ^ (m + 1) * b ≤ a ^ (m + 1) * b := Nat.mul_le_mul_right b hle
            _ < a ^ (m + 1) * a := Nat.mul_lt_mul_of_pos_left hba hpos
    exact Nat.not_lt_of_ge h hpow

/-- **Exact Multiplicative Landauer Entropy-Heat Tradeoff (Product-State Form)**:
    If a joint system `M ⊗ B` evolves with non-decreasing joint multiplicative entropy
    (`Π(p_out ⊗ q_out) ≤ Π(p_in ⊗ q_in)`), and the system's multiplicative entropy
    decreases by at least factor `R` (`R^{N_M} · Π(p_in) ≤ Π(p_out)`), then the bath's
    multiplicative entropy MUST increase by at least factor `R`:

        R^{N_B} · Π(q_out) ≤ Π(q_in).

    Taking `ln` gives `ΔS_bath ≥ ln R ≥ -ΔS_sys`. -/
theorem landauer_multiplicative_entropy_heat_tradeoff
    {p_in p_out q_in q_out : List Nat} {N_M N_B R : Nat}
    (hNM_pos : 0 < N_M)
    (hNM_in : sumList p_in = N_M) (hNM_out : sumList p_out = N_M)
    (hNB_in : sumList q_in = N_B) (hNB_out : sumList q_out = N_B)
    (hjoint : mulNegEntropy (prodDist p_out q_out) ≤ mulNegEntropy (prodDist p_in q_in))
    (hsys_drop : R ^ N_M * mulNegEntropy p_in ≤ mulNegEntropy p_out) :
    R ^ N_B * mulNegEntropy q_out ≤ mulNegEntropy q_in := by
  rw [mulNegEntropy_prodDist, mulNegEntropy_prodDist, hNM_in, hNM_out, hNB_in, hNB_out] at hjoint
  have hpow_sys : (R ^ N_M * mulNegEntropy p_in) ^ N_B ≤ (mulNegEntropy p_out) ^ N_B :=
    Nat.pow_le_pow_left hsys_drop N_B
  have hchain : (R ^ N_M * mulNegEntropy p_in) ^ N_B * (mulNegEntropy q_out) ^ N_M ≤
      (mulNegEntropy p_in) ^ N_B * (mulNegEntropy q_in) ^ N_M :=
    Nat.le_trans (Nat.mul_le_mul_right _ hpow_sys) hjoint
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm N_M N_B, Nat.pow_mul] at hchain
  have hrearr : (mulNegEntropy p_in) ^ N_B * (R ^ N_B * mulNegEntropy q_out) ^ N_M ≤
      (mulNegEntropy p_in) ^ N_B * (mulNegEntropy q_in) ^ N_M := by
    rw [Nat.mul_pow]
    calc
      mulNegEntropy p_in ^ N_B * ((R ^ N_B) ^ N_M * mulNegEntropy q_out ^ N_M)
          = (mulNegEntropy p_in ^ N_B * (R ^ N_B) ^ N_M) * mulNegEntropy q_out ^ N_M := by
            rw [Nat.mul_assoc]
      _   = ((R ^ N_B) ^ N_M * mulNegEntropy p_in ^ N_B) * mulNegEntropy q_out ^ N_M := by
            rw [Nat.mul_comm (mulNegEntropy p_in ^ N_B)]
      _   ≤ mulNegEntropy p_in ^ N_B * mulNegEntropy q_in ^ N_M := hchain
  have hpin_pos : 0 < (mulNegEntropy p_in) ^ N_B := Nat.pow_pos (mulNegEntropy_pos p_in)
  have hcancel : (R ^ N_B * mulNegEntropy q_out) ^ N_M ≤ (mulNegEntropy q_in) ^ N_M :=
    Nat.le_of_mul_le_mul_left hrearr hpin_pos
  exact nat_le_of_pow_le_pow hNM_pos hcancel

/-- Uniform `m`-state distribution `[1, 1, ..., 1]` has `sum = m` and `Π = 1`. -/
theorem sumList_replicate_one (m : Nat) : sumList (List.replicate m 1) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, sumList, ih]
    omega

theorem mulNegEntropy_replicate_one (m : Nat) : mulNegEntropy (List.replicate m 1) = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, mulNegEntropy, ih]

/-- **Exact Uniform-to-Reset Landauer Entropy Bound**:
    Resetting a uniform `m`-state memory (`p_in = replicate m 1`, `m > 0`) to a single
    deterministic state (`p_out = [m]`) forces `m^{N_B} · Π(q_out) ≤ Π(q_in)`. -/
theorem landauer_uniform_reset_entropy_bound
    {q_in q_out : List Nat} {m N_B : Nat}
    (hm : 0 < m)
    (hNB_in : sumList q_in = N_B) (hNB_out : sumList q_out = N_B)
    (hjoint : mulNegEntropy (prodDist [m] q_out) ≤ mulNegEntropy (prodDist (List.replicate m 1) q_in)) :
    m ^ N_B * mulNegEntropy q_out ≤ mulNegEntropy q_in := by
  apply landauer_multiplicative_entropy_heat_tradeoff hm
    (sumList_replicate_one m) (by simp [sumList]) hNB_in hNB_out hjoint
  rw [mulNegEntropy_replicate_one]
  simp [mulNegEntropy]

/-!
### Section 3.1: Constructive Integer AM-GM, Multiplicative Gibbs, and
Exact Multiplicative Subadditivity (Correlated Final States)
-/

/-- Additive Bernoulli inequality over `Nat`: `x^m + m · d · x^{m-1} ≤ (x + d)^m`. -/
theorem nat_bernoulli_add (m x d : Nat) :
    x ^ (m + 1) + (m + 1) * d * x ^ m ≤ (x + d) ^ (m + 1) := by
  induction m with
  | zero =>
    simp [Nat.pow_one]
  | succ k ih =>
    have hmul : (x ^ (k + 1) + (k + 1) * d * x ^ k) * (x + d) ≤ (x + d) ^ (k + 1) * (x + d) :=
      Nat.mul_le_mul_right (x + d) ih
    rw [← Nat.pow_succ (x + d) (k + 1)] at hmul
    have hexp : x ^ (k + 2) + (k + 2) * d * x ^ (k + 1) ≤
        (x ^ (k + 1) + (k + 1) * d * x ^ k) * (x + d) := by
      have h1 : x ^ (k + 1) * x = x ^ (k + 2) := (Nat.pow_succ x (k + 1)).symm
      have h2 : (k + 1) * d * x ^ k * x = (k + 1) * d * x ^ (k + 1) := by
        rw [Nat.mul_assoc ((k + 1) * d), ← Nat.pow_succ]
      have h3 : (k + 2) * d * x ^ (k + 1) = x ^ (k + 1) * d + (k + 1) * d * x ^ (k + 1) := by
        rw [show k + 2 = 1 + (k + 1) by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d (x ^ (k + 1))]
      have hrhs : (x ^ (k + 1) + (k + 1) * d * x ^ k) * (x + d) =
          (x ^ (k + 1) * x + (k + 1) * d * x ^ k * x) +
          (x ^ (k + 1) * d + (k + 1) * d * x ^ k * d) := by
        rw [Nat.mul_add]
        have ha := Nat.add_mul (x ^ (k + 1)) ((k + 1) * d * x ^ k) x
        have hb := Nat.add_mul (x ^ (k + 1)) ((k + 1) * d * x ^ k) d
        rw [ha, hb]
      rw [hrhs, h1, h2, h3]
      omega
    exact Nat.le_trans hexp hmul

/-- Subtraction-free reverse Bernoulli inequality over `Nat`:
    `(x + d)^{m+1} ≤ x^{m+1} + (m + 1) · d · (x + d)^m`. -/
theorem nat_bernoulli_upper (m x d : Nat) :
    (x + d) ^ (m + 1) ≤ x ^ (m + 1) + (m + 1) * d * (x + d) ^ m := by
  induction m with
  | zero =>
    simp [Nat.pow_one]
  | succ k ih =>
    rw [Nat.pow_succ (x + d) (k + 1), Nat.mul_add]
    have h1 : (x + d) ^ (k + 1) * x ≤ (x ^ (k + 1) + (k + 1) * d * (x + d) ^ k) * x :=
      Nat.mul_le_mul_right x ih
    have h2 : (x ^ (k + 1) + (k + 1) * d * (x + d) ^ k) * x
        ≤ x ^ (k + 2) + (k + 1) * d * (x + d) ^ (k + 1) := by
      rw [Nat.add_mul, ← Nat.pow_succ x (k + 1)]
      apply Nat.add_le_add_left
      rw [Nat.mul_assoc ((k + 1) * d)]
      apply Nat.mul_le_mul_left
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left ((x + d) ^ k) (Nat.le_add_right x d)
    have h3 : (x + d) ^ (k + 1) * x + (x + d) ^ (k + 1) * d
        ≤ x ^ (k + 2) + (k + 1) * d * (x + d) ^ (k + 1) + (x + d) ^ (k + 1) * d :=
      Nat.add_le_add_right (Nat.le_trans h1 h2) _
    have h4 : x ^ (k + 2) + (k + 1) * d * (x + d) ^ (k + 1) + (x + d) ^ (k + 1) * d
        = x ^ (k + 2) + (k + 2) * d * (x + d) ^ (k + 1) := by
      have ht : (k + 1) * d * (x + d) ^ (k + 1) + (x + d) ^ (k + 1) * d = (k + 2) * d * (x + d) ^ (k + 1) := by
        rw [Nat.mul_comm ((x + d) ^ (k + 1)) d, show d * (x + d) ^ (k + 1) = 1 * d * (x + d) ^ (k + 1) by simp,
            ← Nat.add_mul, ← Nat.add_mul]
      rw [Nat.add_assoc, ht]
    exact h4 ▸ h3

/-- Fundamental two-weight `Nat` AM-GM inequality:
    `(n + 1)^{n+1} · a · b^n ≤ (a + n · b)^{n+1}` for all `n, a, b : Nat`. -/
theorem nat_weighted_two_am_gm (n a b : Nat) :
    (n + 1) ^ (n + 1) * a * b ^ n ≤ (a + n * b) ^ (n + 1) := by
  by_cases hab : b ≤ a
  · let d := a - b
    have ha : a = b + d := (Nat.add_sub_of_le hab).symm
    have hsum : a + n * b = (n + 1) * b + d := by
      rw [ha, Nat.succ_mul]
      omega
    rw [hsum]
    have hbern := nat_bernoulli_add n ((n + 1) * b) d
    have hlhs : (n + 1) ^ (n + 1) * a * b ^ n =
        ((n + 1) * b) ^ (n + 1) + (n + 1) * d * ((n + 1) * b) ^ n := by
      rw [ha, Nat.mul_pow, Nat.mul_pow, Nat.mul_add, Nat.add_mul]
      have t1 : (n + 1) ^ (n + 1) * b * b ^ n = (n + 1) ^ (n + 1) * b ^ (n + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm b (b ^ n), ← Nat.pow_succ]
      have t2 : (n + 1) * d * ((n + 1) ^ n * b ^ n) = (n + 1) ^ (n + 1) * d * b ^ n := by
        calc
          (n + 1) * d * ((n + 1) ^ n * b ^ n)
              = ((n + 1) * (n + 1) ^ n) * d * b ^ n := by
                rw [← Nat.mul_assoc, Nat.mul_assoc (n + 1) d ((n + 1) ^ n),
                    Nat.mul_comm d ((n + 1) ^ n), ← Nat.mul_assoc]
          _   = (n + 1) ^ (n + 1) * d * b ^ n := by
                rw [Nat.mul_comm (n + 1) ((n + 1) ^ n), ← Nat.pow_succ]
      rw [t1, t2]
    exact hlhs.symm ▸ hbern
  · have hlt : a ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hab)
    let d := b - a
    have hb : b = a + d := (Nat.add_sub_of_le hlt).symm
    have hsum : (a + n * b) + d = (n + 1) * b := by
      rw [Nat.succ_mul]
      omega
    have hbern := nat_bernoulli_upper n (a + n * b) d
    rw [hsum] at hbern
    have hsplit : ((n + 1) * b) ^ (n + 1) =
        (n + 1) ^ (n + 1) * a * b ^ n + (n + 1) * d * ((n + 1) * b) ^ n := by
      rw [Nat.mul_pow, Nat.mul_pow]
      have t2 : (n + 1) * d * ((n + 1) ^ n * b ^ n) = (n + 1) ^ (n + 1) * d * b ^ n := by
        calc
          (n + 1) * d * ((n + 1) ^ n * b ^ n)
              = ((n + 1) * (n + 1) ^ n) * d * b ^ n := by
                rw [← Nat.mul_assoc, Nat.mul_assoc (n + 1) d ((n + 1) ^ n),
                    Nat.mul_comm d ((n + 1) ^ n), ← Nat.mul_assoc]
          _   = (n + 1) ^ (n + 1) * d * b ^ n := by
                rw [Nat.mul_comm (n + 1) ((n + 1) ^ n), ← Nat.pow_succ]
      rw [t2, ← Nat.add_mul, ← Nat.mul_add, ← hb, Nat.mul_assoc, Nat.mul_comm b (b ^ n), ← Nat.pow_succ]
    rw [hsplit] at hbern
    exact Nat.le_of_add_le_add_right hbern

/-- **Constructive Unweighted Integer AM-GM Inequality**:
    For every finite list `xs : List Nat`,
    `xs.length^{xs.length} · ∏ xs ≤ (∑ xs)^{xs.length}`. -/
theorem nat_am_gm (xs : List Nat) :
    xs.length ^ xs.length * prodList xs ≤ (sumList xs) ^ xs.length := by
  induction xs with
  | nil => simp [prodList, sumList]
  | cons x xs ih =>
    simp only [List.length_cons, prodList, sumList]
    cases hxs : xs.length with
    | zero =>
      cases xs with
      | nil => simp [prodList, sumList]
      | cons _ _ => simp at hxs
    | succ k =>
      let m := k + 1
      let S := sumList xs
      let P := prodList xs
      have hih : m ^ m * P ≤ S ^ m := by
        simpa [m, S, P, hxs] using ih
      have hstep2 : m ^ (m + 1) * ((m + 1) ^ (m + 1) * (x * P)) ≤ m ^ (m + 1) * (x + S) ^ (m + 1) := by
        have htwo := nat_weighted_two_am_gm m (m * x) S
        have hpow_m : (m * x + m * S) ^ (m + 1) = m ^ (m + 1) * (x + S) ^ (m + 1) := by
          rw [← Nat.mul_add, Nat.mul_pow]
        rw [hpow_m] at htwo
        calc
          m ^ (m + 1) * ((m + 1) ^ (m + 1) * (x * P))
              = (m + 1) ^ (m + 1) * (m * x) * (m ^ m * P) := by
                rw [Nat.pow_succ m m]
                calc
                  m ^ m * m * ((m + 1) ^ (m + 1) * (x * P))
                      = (m + 1) ^ (m + 1) * (m ^ m * m * (x * P)) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm (m ^ m * m) ((m + 1) ^ (m + 1)), Nat.mul_assoc]
                  _   = (m + 1) ^ (m + 1) * ((m * x) * (m ^ m * P)) := by
                        congr 1
                        calc
                          m ^ m * m * (x * P) = m ^ m * (m * (x * P)) := Nat.mul_assoc _ _ _
                          _ = m ^ m * ((m * x) * P) := by rw [Nat.mul_assoc m x P]
                          _ = (m * x) * (m ^ m * P) := by
                            rw [← Nat.mul_assoc (m ^ m), Nat.mul_comm (m ^ m) (m * x), Nat.mul_assoc]
                  _   = (m + 1) ^ (m + 1) * (m * x) * (m ^ m * P) := by rw [← Nat.mul_assoc]
          _   ≤ (m + 1) ^ (m + 1) * (m * x) * S ^ m :=
                Nat.mul_le_mul_left _ hih
          _   ≤ m ^ (m + 1) * (x + S) ^ (m + 1) := htwo
      exact Nat.le_of_mul_le_mul_left hstep2 (Nat.pow_pos (Nat.succ_pos k))

/-- Helper: repeat `v` exactly `k` times and accumulate into a flat list. -/
def expandWeights : List (Nat × Nat) → List Nat
  | [] => []
  | (w, v) :: rest => List.replicate w v ++ expandWeights rest

theorem length_expandWeights (pairs : List (Nat × Nat)) :
    (expandWeights pairs).length = sumList (pairs.map Prod.fst) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk w v =>
      simp [expandWeights, sumList, List.length_append, List.length_replicate, ih]

theorem sumList_replicate (k v : Nat) : sumList (List.replicate k v) = k * v := by
  induction k with
  | zero => simp [sumList]
  | succ m ih =>
    simp only [List.replicate_succ, sumList, ih, Nat.succ_mul]
    omega

theorem prodList_append (xs ys : List Nat) : prodList (xs ++ ys) = prodList xs * prodList ys := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Nat.mul_assoc]

theorem prodList_replicate (k v : Nat) : prodList (List.replicate k v) = v ^ k := by
  induction k with
  | zero => simp [prodList]
  | succ m ih =>
    simp only [List.replicate_succ, prodList, ih, Nat.pow_succ, Nat.mul_comm]

theorem sumList_expandWeights (pairs : List (Nat × Nat)) :
    sumList (expandWeights pairs) = sumList (pairs.map (fun p => p.1 * p.2)) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk w v =>
      simp [expandWeights, sumList_append, sumList_replicate, sumList, ih]

theorem prodList_expandWeights (pairs : List (Nat × Nat)) :
    prodList (expandWeights pairs) = prodList (pairs.map (fun p => p.2 ^ p.1)) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk w v =>
      simp [expandWeights, prodList_append, prodList_replicate, prodList, ih]

/-- Weighted integer AM-GM for pairs `(w_i, v_i)`:
    `(∑ w_i)^{∑ w_i} · ∏ v_i^{w_i} ≤ (∑ w_i v_i)^{∑ w_i}`. -/
theorem nat_weighted_am_gm (pairs : List (Nat × Nat)) :
    (sumList (pairs.map Prod.fst)) ^ (sumList (pairs.map Prod.fst)) *
      prodList (pairs.map (fun p => p.2 ^ p.1))
    ≤ (sumList (pairs.map (fun p => p.1 * p.2))) ^ (sumList (pairs.map Prod.fst)) := by
  have h := nat_am_gm (expandWeights pairs)
  rwa [length_expandWeights, sumList_expandWeights, prodList_expandWeights] at h

/-- Common denominator for all positive entries `a_i` in a list of `(a_i, b_i)` pairs. -/
def posProdFst : List (Nat × Nat) → Nat
  | [] => 1
  | (a, _) :: rest => (if a = 0 then 1 else a) * posProdFst rest

theorem posProdFst_pos (pairs : List (Nat × Nat)) : 0 < posProdFst pairs := by
  induction pairs with
  | nil => decide
  | cons p ps ih =>
    cases p with
    | mk a b =>
      simp only [posProdFst]
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, Nat.one_mul]; exact ih
      · simp only [ha, ↓reduceIte]; exact Nat.mul_pos (Nat.pos_of_ne_zero ha) ih

theorem dvd_posProdFst {a b : Nat} {pairs : List (Nat × Nat)}
    (hmem : (a, b) ∈ pairs) (ha : a ≠ 0) : a ∣ posProdFst pairs := by
  induction pairs with
  | nil => cases hmem
  | cons p ps ih =>
    cases p with
    | mk a' b' =>
      simp only [posProdFst]
      cases hmem with
      | head =>
        simp only [ha, ↓reduceIte]
        exact Nat.dvd_mul_right a (posProdFst ps)
      | tail _ h =>
        exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem sumList_weighted_cleared (L : Nat) (pairs : List (Nat × Nat))
    (hdvd : ∀ p, p ∈ pairs → p.1 ≠ 0 → p.1 ∣ L) :
    sumList (pairs.map (fun p => p.1 * (p.2 * (L / p.1)))) ≤ L * sumList (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [sumList]
  | cons p ps ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, sumList]
      have hrest := ih (fun q hq => hdvd q (List.Mem.tail _ hq))
      rw [Nat.mul_add]
      apply Nat.add_le_add _ hrest
      by_cases ha : a = 0
      · subst ha; simp
      · have hdiv : a * (L / a) = L := Nat.mul_div_cancel' (hdvd (a, b) (List.Mem.head _) ha)
        have hterm : a * (b * (L / a)) = L * b := by
          rw [Nat.mul_comm b (L / a), ← Nat.mul_assoc, hdiv]
        rw [hterm]
        exact Nat.le_refl _

theorem prodList_weighted_cleared (L : Nat) (pairs : List (Nat × Nat))
    (hdvd : ∀ p, p ∈ pairs → p.1 ≠ 0 → p.1 ∣ L) :
    prodList (pairs.map (fun p => (p.2 * (L / p.1)) ^ p.1)) *
      mulNegEntropy (pairs.map Prod.fst) =
    L ^ (sumList (pairs.map Prod.fst)) * prodList (pairs.map (fun p => p.2 ^ p.1)) := by
  induction pairs with
  | nil => simp [prodList, mulNegEntropy, sumList]
  | cons p ps ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, prodList, mulNegEntropy, sumList]
      have hih := ih (fun q hq => hdvd q (List.Mem.tail _ hq))
      rw [Nat.pow_add]
      have hhead : (b * (L / a)) ^ a * a ^ a = L ^ a * b ^ a := by
        by_cases ha : a = 0
        · subst ha; simp
        · have hdiv : a * (L / a) = L := Nat.mul_div_cancel' (hdvd (a, b) (List.Mem.head _) ha)
          rw [← Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (L / a) a, hdiv, Nat.mul_comm b L, Nat.mul_pow]
      calc
        ((b * (L / a)) ^ a * prodList (List.map (fun p => (p.2 * (L / p.1)) ^ p.1) ps)) *
            (a ^ a * mulNegEntropy (List.map Prod.fst ps))
            = ((b * (L / a)) ^ a * a ^ a) *
              (prodList (List.map (fun p => (p.2 * (L / p.1)) ^ p.1) ps) *
               mulNegEntropy (List.map Prod.fst ps)) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (prodList _),
                  Nat.mul_comm (prodList _) (a ^ a), Nat.mul_assoc (a ^ a), ← Nat.mul_assoc]
        _   = (L ^ a * b ^ a) *
              (L ^ sumList (List.map Prod.fst ps) * prodList (List.map (fun p => p.2 ^ p.1) ps)) := by
              rw [hhead, hih]
        _   = (L ^ a * L ^ sumList (List.map Prod.fst ps)) *
              (b ^ a * prodList (List.map (fun p => p.2 ^ p.1) ps)) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ a),
                  Nat.mul_comm (b ^ a) (L ^ sumList _), Nat.mul_assoc (L ^ sumList _), ← Nat.mul_assoc]

/-- **Exact Multiplicative Gibbs Inequality (Over `Nat`)**:
    For any finite list of count pairs `(a_i, b_i)` with totals `A = ∑ a_i`, `B = ∑ b_i`:
    `A^A · ∏ b_i^{a_i} ≤ B^A · ∏ a_i^{a_i}`.
    (Equivalent to `D_KL(a/A ‖ b/B) ≥ 0`.) -/
theorem nat_mul_gibbs_inequality (pairs : List (Nat × Nat)) :
    let A := sumList (pairs.map Prod.fst)
    let B := sumList (pairs.map Prod.snd)
    A ^ A * prodList (pairs.map (fun p => p.2 ^ p.1))
      ≤ B ^ A * mulNegEntropy (pairs.map Prod.fst) := by
  intro A B
  let L := posProdFst pairs
  have hL_pos : 0 < L := posProdFst_pos pairs
  have hdvd : ∀ p, p ∈ pairs → p.1 ≠ 0 → p.1 ∣ L := by
    intro p hp ha
    cases p with
    | mk a b => exact dvd_posProdFst hp ha
  let scaled := pairs.map (fun p => (p.1, p.2 * (L / p.1)))
  have hmap_fst : scaled.map Prod.fst = pairs.map Prod.fst := by
    induction pairs with
    | nil => rfl
    | cons p ps _ => simp [scaled]
  have hmap_pow : scaled.map (fun p => p.2 ^ p.1) = pairs.map (fun p => (p.2 * (L / p.1)) ^ p.1) := by
    induction pairs with
    | nil => rfl
    | cons p ps _ => simp [scaled]
  have hmap_mul : scaled.map (fun p => p.1 * p.2) = pairs.map (fun p => p.1 * (p.2 * (L / p.1))) := by
    induction pairs with
    | nil => rfl
    | cons p ps _ => simp [scaled]
  have ham := nat_weighted_am_gm scaled
  rw [hmap_fst, hmap_pow, hmap_mul] at ham
  have hsum_le : sumList (pairs.map (fun p => p.1 * (p.2 * (L / p.1)))) ≤ L * B :=
    sumList_weighted_cleared L pairs hdvd
  have ham2 : A ^ A * prodList (pairs.map (fun p => (p.2 * (L / p.1)) ^ p.1)) ≤ (L * B) ^ A :=
    Nat.le_trans ham (Nat.pow_le_pow_left hsum_le A)
  have hmul_pi := Nat.mul_le_mul_right (mulNegEntropy (pairs.map Prod.fst)) ham2
  rw [Nat.mul_assoc, prodList_weighted_cleared L pairs hdvd, Nat.mul_pow] at hmul_pi
  have hrearr : L ^ A * (A ^ A * prodList (pairs.map (fun p => p.2 ^ p.1))) ≤
      L ^ A * (B ^ A * mulNegEntropy (pairs.map Prod.fst)) := by
    calc
      L ^ A * (A ^ A * prodList (pairs.map (fun p => p.2 ^ p.1)))
          = A ^ A * (L ^ A * prodList (pairs.map (fun p => p.2 ^ p.1))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (L ^ A) (A ^ A), Nat.mul_assoc]
      _   ≤ L ^ A * B ^ A * mulNegEntropy (pairs.map Prod.fst) := hmul_pi
      _   = L ^ A * (B ^ A * mulNegEntropy (pairs.map Prod.fst)) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hrearr (Nat.pow_pos hL_pos)

/-- Flatten a 2D joint count matrix `R : List (List Nat)` into a 1D list. -/
def flattenMatrix (R : List (List Nat)) : List Nat :=
  R.flatMap id

/-- Row marginals `P_i = ∑_j R_{ij}` of a joint count matrix. -/
def rowMarginals (R : List (List Nat)) : List Nat :=
  R.map sumList

/-- Entrywise addition of two lists (zero-padded). -/
def addLists : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

/-- Column marginals `Q_j = ∑_i R_{ij}` of a joint count matrix. -/
def colMarginals : List (List Nat) → List Nat
  | [] => []
  | r :: rs => addLists r (colMarginals rs)

/-- Pair every joint entry `R_{ij}` with its marginal product `P_i · Q_j`. -/
def jointMarginalPairs (R : List (List Nat)) (Q : List Nat) : List (Nat × Nat) :=
  R.flatMap (fun row => List.zipWith (fun r q => (r, sumList row * q)) row Q)

theorem sumList_addLists (xs ys : List Nat) :
    sumList (addLists xs ys) = sumList xs + sumList ys := by
  induction xs generalizing ys with
  | nil => simp [addLists, sumList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists, sumList]
    | cons y ys =>
      simp only [addLists, sumList, ih]
      omega

theorem sumList_colMarginals (R : List (List Nat)) :
    sumList (colMarginals R) = sumList (flattenMatrix R) := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    simp only [colMarginals, flattenMatrix, List.flatMap_cons, id, sumList_addLists, sumList_append]
    rw [ih]
    rfl

theorem sumList_rowMarginals (R : List (List Nat)) :
    sumList (rowMarginals R) = sumList (flattenMatrix R) := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    simp only [rowMarginals, List.map_cons, flattenMatrix, List.flatMap_cons, id, sumList, sumList_append]
    exact congrArg (sumList r + ·) ih

theorem zipWith_fst_eq {xs ys : List Nat} {f : Nat → Nat → Nat} (hlen : xs.length = ys.length) :
    (List.zipWith (fun x y => (x, f x y)) xs ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      exact congrArg (x :: ·) (ih (Nat.succ.inj hlen))

theorem zipWith_snd_sum {row Q : List Nat} (hlen : row.length = Q.length) :
    sumList ((List.zipWith (fun r q => (r, sumList row * q)) row Q).map Prod.snd) =
    sumList row * sumList Q := by
  have hgen : ∀ (c : Nat) (xs ys : List Nat), xs.length = ys.length →
      sumList ((List.zipWith (fun x y => (x, c * y)) xs ys).map Prod.snd) = c * sumList ys := by
    intro c xs
    induction xs with
    | nil =>
      intro ys h
      cases ys with
      | nil => simp [sumList]
      | cons _ _ => cases h
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => cases h
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.map_cons, sumList, Nat.mul_add]
        rw [ih ys (Nat.succ.inj h)]
  exact hgen (sumList row) row Q hlen

theorem prodList_zipWith_mul_pow (c : Nat) (row Q : List Nat) (hlen : row.length = Q.length) :
    prodList ((List.zipWith (fun r q => (r, c * q)) row Q).map (fun p => p.2 ^ p.1)) =
    c ^ (sumList row) * prodList (List.zipWith (fun r q => q ^ r) row Q) := by
  induction row generalizing Q with
  | nil =>
    cases Q with
    | nil => simp [prodList, sumList]
    | cons _ _ => cases hlen
  | cons r rs ih =>
    cases Q with
    | nil => cases hlen
    | cons q qs =>
      simp only [List.zipWith_cons_cons, List.map_cons, prodList, sumList]
      rw [ih qs (Nat.succ.inj hlen), Nat.mul_pow, Nat.pow_add]
      calc
        (c ^ r * q ^ r) * (c ^ sumList rs * prodList (List.zipWith (fun r q => q ^ r) rs qs))
            = c ^ r * (q ^ r * (c ^ sumList rs * prodList (List.zipWith (fun r q => q ^ r) rs qs))) :=
              Nat.mul_assoc _ _ _
        _   = c ^ r * ((c ^ sumList rs * q ^ r) * prodList (List.zipWith (fun r q => q ^ r) rs qs)) := by
              rw [← Nat.mul_assoc (q ^ r), Nat.mul_comm (q ^ r) (c ^ sumList rs)]
        _   = (c ^ r * c ^ sumList rs) * (q ^ r * prodList (List.zipWith (fun r q => q ^ r) rs qs)) := by
              rw [Nat.mul_assoc (c ^ sumList rs), ← Nat.mul_assoc (c ^ r)]

theorem zipWith_pow_addLists (xs ys Q : List Nat)
    (hx : xs.length = Q.length) (hy : ys.length = Q.length) :
    prodList (List.zipWith (fun r q => q ^ r) (addLists xs ys) Q) =
    prodList (List.zipWith (fun r q => q ^ r) xs Q) *
    prodList (List.zipWith (fun r q => q ^ r) ys Q) := by
  induction xs generalizing ys Q with
  | nil =>
    cases Q with
    | nil =>
      cases ys with
      | nil => simp [addLists, prodList]
      | cons _ _ => cases hy
    | cons _ _ => cases hx
  | cons x xs ih =>
    cases Q with
    | nil => cases hx
    | cons q qs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        simp only [addLists, List.zipWith_cons_cons, prodList]
        rw [ih ys qs (Nat.succ.inj hx) (Nat.succ.inj hy), Nat.pow_add]
        calc
          (q ^ x * q ^ y) * (prodList (List.zipWith (fun r q => q ^ r) xs qs) *
              prodList (List.zipWith (fun r q => q ^ r) ys qs))
              = q ^ x * (q ^ y * (prodList (List.zipWith (fun r q => q ^ r) xs qs) *
                  prodList (List.zipWith (fun r q => q ^ r) ys qs))) := Nat.mul_assoc _ _ _
          _   = q ^ x * ((prodList (List.zipWith (fun r q => q ^ r) xs qs) * q ^ y) *
                  prodList (List.zipWith (fun r q => q ^ r) ys qs)) := by
                rw [← Nat.mul_assoc (q ^ y), Nat.mul_comm (q ^ y)]
          _   = (q ^ x * prodList (List.zipWith (fun r q => q ^ r) xs qs)) *
                (q ^ y * prodList (List.zipWith (fun r q => q ^ r) ys qs)) := by
                rw [Nat.mul_assoc (prodList _), ← Nat.mul_assoc (q ^ x)]

theorem length_addLists_eq {xs ys : List Nat} (h : xs.length = ys.length) :
    (addLists xs ys).length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [addLists, List.length_cons]
      rw [ih (Nat.succ.inj h)]

theorem length_colMarginals_of_rect {R : List (List Nat)} {c : Nat}
    (hne : R ≠ []) (hrect : ∀ row, row ∈ R → row.length = c) :
    (colMarginals R).length = c := by
  induction R with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    have hr : r.length = c := hrect r (List.Mem.head _)
    cases rs with
    | nil =>
      simp only [colMarginals]
      cases r with
      | nil => simpa [addLists] using hr
      | cons _ _ => simpa [addLists] using hr
    | cons r2 rs2 =>
      have htail : (colMarginals (r2 :: rs2)).length = c :=
        ih (by intro h; cases h) (fun row hrow => hrect row (List.Mem.tail _ hrow))
      have hlen : r.length = (colMarginals (r2 :: rs2)).length := hr.trans htail.symm
      change (addLists r (colMarginals (r2 :: rs2))).length = c
      rw [length_addLists_eq hlen, htail]

theorem prodList_zipWith_self (Q : List Nat) :
    prodList (List.zipWith (fun r q => q ^ r) Q Q) = mulNegEntropy Q := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    change q ^ q * prodList (List.zipWith (fun r q => q ^ r) qs qs) = q ^ q * mulNegEntropy qs
    rw [ih]

theorem prodList_jointMarginalPairs_eq (R : List (List Nat)) (Q : List Nat)
    (hrect : ∀ row, row ∈ R → row.length = Q.length) :
    prodList ((jointMarginalPairs R Q).map (fun p => p.2 ^ p.1)) =
    mulNegEntropy (rowMarginals R) *
      (if R = [] then 1 else prodList (List.zipWith (fun r q => q ^ r) (colMarginals R) Q)) := by
  induction R with
  | nil => simp [jointMarginalPairs, rowMarginals, prodList, mulNegEntropy]
  | cons r rs ih =>
    have hr : r.length = Q.length := hrect r (List.Mem.head _)
    have hrect_rs : ∀ row, row ∈ rs → row.length = Q.length :=
      fun row hrow => hrect row (List.Mem.tail _ hrow)
    simp only [jointMarginalPairs, List.flatMap_cons, List.map_append, prodList_append,
               rowMarginals, List.map_cons, mulNegEntropy]
    rw [prodList_zipWith_mul_pow (sumList r) r Q hr]
    have hih := ih hrect_rs
    rw [show prodList (List.map (fun p => p.2 ^ p.1) (List.flatMap (fun row => List.zipWith (fun r q => (r, sumList row * q)) row Q) rs)) =
        prodList ((jointMarginalPairs rs Q).map (fun p => p.2 ^ p.1)) from rfl]
    rw [hih]
    cases rs with
    | nil =>
      simp only [rowMarginals, List.map_nil, mulNegEntropy, colMarginals, ↓reduceIte,
                 Nat.mul_one, List.cons_ne_self]
      cases r with
      | nil =>
        cases Q with
        | nil => simp [addLists, prodList]
        | cons _ _ => cases hr
      | cons _ _ => simp [addLists]
    | cons r2 rs2 =>
      have hne_tail : r2 :: rs2 ≠ [] := fun h => by cases h
      have hne_cons : r :: r2 :: rs2 ≠ [] := fun h => by cases h
      simp only [hne_tail, hne_cons, ↓reduceIte]
      have hcol_len : (colMarginals (r2 :: rs2)).length = Q.length :=
        length_colMarginals_of_rect hne_tail hrect_rs
      change (sumList r ^ sumList r * prodList (List.zipWith (fun r q => q ^ r) r Q)) *
          (mulNegEntropy (rowMarginals (r2 :: rs2)) *
           prodList (List.zipWith (fun r q => q ^ r) (colMarginals (r2 :: rs2)) Q)) =
          (sumList r ^ sumList r * mulNegEntropy (rowMarginals (r2 :: rs2))) *
          prodList (List.zipWith (fun r q => q ^ r) (addLists r (colMarginals (r2 :: rs2))) Q)
      rw [zipWith_pow_addLists r (colMarginals (r2 :: rs2)) Q hr hcol_len]
      calc
        (sumList r ^ sumList r * prodList (List.zipWith (fun r q => q ^ r) r Q)) *
            (mulNegEntropy (rowMarginals (r2 :: rs2)) *
             prodList (List.zipWith (fun r q => q ^ r) (colMarginals (r2 :: rs2)) Q))
            = (sumList r ^ sumList r * mulNegEntropy (rowMarginals (r2 :: rs2))) *
              (prodList (List.zipWith (fun r q => q ^ r) r Q) *
               prodList (List.zipWith (fun r q => q ^ r) (colMarginals (r2 :: rs2)) Q)) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (prodList _),
                  Nat.mul_comm (prodList _) (mulNegEntropy _),
                  Nat.mul_assoc (mulNegEntropy _), ← Nat.mul_assoc]

theorem jointMarginalPairs_fst (R : List (List Nat)) (Q : List Nat)
    (hrect : ∀ row, row ∈ R → row.length = Q.length) :
    (jointMarginalPairs R Q).map Prod.fst = flattenMatrix R := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    simp only [jointMarginalPairs, flattenMatrix, List.flatMap_cons, id, List.map_append]
    rw [zipWith_fst_eq (hrect r (List.Mem.head _))]
    congr 1
    exact ih (fun row hrow => hrect row (List.Mem.tail _ hrow))

theorem jointMarginalPairs_snd_sum (R : List (List Nat)) (Q : List Nat)
    (hrect : ∀ row, row ∈ R → row.length = Q.length) :
    sumList ((jointMarginalPairs R Q).map Prod.snd) = sumList (flattenMatrix R) * sumList Q := by
  induction R with
  | nil => simp [jointMarginalPairs, flattenMatrix, sumList]
  | cons r rs ih =>
    simp only [jointMarginalPairs, flattenMatrix, List.flatMap_cons, id, List.map_append, sumList_append]
    rw [zipWith_snd_sum (hrect r (List.Mem.head _))]
    have hih := ih (fun row hrow => hrect row (List.Mem.tail _ hrow))
    rw [show sumList (List.map Prod.snd (List.flatMap (fun row => List.zipWith (fun r q => (r, sumList row * q)) row Q) rs)) =
        sumList ((jointMarginalPairs rs Q).map Prod.snd) from rfl]
    rw [hih, Nat.add_mul]
    rfl

/-- **Exact Multiplicative Subadditivity of Entropy (`I(M:B) ≥ 0` Over `Nat`)**:
    For ANY rectangular joint count matrix `R` with total `N = ∑ R_{ij}`,
    row marginals `P`, and column marginals `Q`:

        Π(P) · Π(Q) ≤ N^N · Π(R).

    Equivalently `(N^N / Π(R)) ≤ (N^N / Π(P)) · (N^N / Π(Q))`, i.e., `H(M, B) ≤ H(M) + H(B)`. -/
theorem nat_mul_subadditivity (R : List (List Nat)) (c : Nat)
    (hrect : ∀ row, row ∈ R → row.length = c) :
    let N := sumList (flattenMatrix R)
    mulNegEntropy (rowMarginals R) * mulNegEntropy (colMarginals R) ≤
      N ^ N * mulNegEntropy (flattenMatrix R) := by
  intro N
  cases R with
  | nil => simp [N, rowMarginals, colMarginals, flattenMatrix, mulNegEntropy, sumList]
  | cons r rs =>
    let R' := r :: rs
    let Q := colMarginals R'
    have hne : R' ≠ [] := by intro h; simp [R'] at h
    have hQlen : Q.length = c := length_colMarginals_of_rect hne hrect
    have hrectQ : ∀ row, row ∈ R' → row.length = Q.length :=
      fun row hrow => (hrect row hrow).trans hQlen.symm
    have hgibbs := nat_mul_gibbs_inequality (jointMarginalPairs R' Q)
    simp only [] at hgibbs
    rw [jointMarginalPairs_fst R' Q hrectQ] at hgibbs
    rw [jointMarginalPairs_snd_sum R' Q hrectQ] at hgibbs
    rw [sumList_colMarginals R'] at hgibbs
    rw [prodList_jointMarginalPairs_eq R' Q hrectQ] at hgibbs
    simp only [hne, ↓reduceIte] at hgibbs
    have hself : prodList (List.zipWith (fun r q => q ^ r) (colMarginals R') Q) = mulNegEntropy Q :=
      prodList_zipWith_self Q
    rw [hself, Nat.mul_pow, Nat.mul_assoc] at hgibbs
    have hNN_pos : 0 < N ^ N := by
      cases N with
      | zero => decide
      | succ k => exact Nat.pow_pos (Nat.succ_pos k)
    exact Nat.le_of_mul_le_mul_left hgibbs hNN_pos

/-- **Exact General Landauer / Reeb-Wolf Inequality for Correlated Final States**:
    Start with an initially uncorrelated system-bath state `p_in ⊗ q_in` (totals `N_M`, `N_B`,
    joint total `N = N_M · N_B`), with scaled marginals `P_in = N_B · p_in` and `Q_in = N_M · q_in`.
    Apply ANY microscopically reversible (bijective / permutation) joint evolution producing a
    possibly correlated final joint count matrix `R_out` (`ListPerm (flattenMatrix R_out) (prodDist p_in q_in)`).
    Then:
    1. Exact Marginal Entropy-Sum Non-Decrease: `Π(P_out) · Π(Q_out) ≤ Π(P_in) · Π(Q_in)`.
    2. Exact Multiplicative Landauer Tradeoff: any reduction of system marginal multiplicative entropy
       by factor `R` (`R^N · Π(P_in) ≤ Π(P_out)`) forces bath marginal multiplicative entropy increase
       by at least factor `R`: `R^N · Π(Q_out) ≤ Π(Q_in)`. -/
theorem landauer_correlated_final_marginal_bound
    {p_in q_in : List Nat} {R_out : List (List Nat)} {c : Nat}
    (hrect : ∀ row, row ∈ R_out → row.length = c)
    (hliouville : ListPerm (flattenMatrix R_out) (prodDist p_in q_in)) :
    let N_M := sumList p_in
    let N_B := sumList q_in
    let P_in := p_in.map (fun a => N_B * a)
    let Q_in := q_in.map (fun b => N_M * b)
    mulNegEntropy (rowMarginals R_out) * mulNegEntropy (colMarginals R_out) ≤
      mulNegEntropy P_in * mulNegEntropy Q_in := by
  intro N_M N_B P_in Q_in
  have hsub := nat_mul_subadditivity R_out c hrect
  have hN : sumList (flattenMatrix R_out) = N_M * N_B := by
    rw [sumList_perm hliouville, sumList_prodDist]
  have hPi : mulNegEntropy (flattenMatrix R_out) =
      mulNegEntropy p_in ^ N_B * mulNegEntropy q_in ^ N_M := by
    rw [mulNegEntropy_perm hliouville, mulNegEntropy_prodDist]
  have hPin : mulNegEntropy P_in = N_B ^ (N_B * N_M) * mulNegEntropy p_in ^ N_B := by
    simp only [P_in, mulNegEntropy_map_mul, ← Nat.pow_mul]
    rfl
  have hQin : mulNegEntropy Q_in = N_M ^ (N_M * N_B) * mulNegEntropy q_in ^ N_M := by
    simp only [Q_in, mulNegEntropy_map_mul, ← Nat.pow_mul]
    rfl
  have hrhs : (N_M * N_B) ^ (N_M * N_B) * (mulNegEntropy p_in ^ N_B * mulNegEntropy q_in ^ N_M) =
      mulNegEntropy P_in * mulNegEntropy Q_in := by
    rw [hPin, hQin, Nat.mul_pow, Nat.mul_comm N_B N_M]
    calc
      (N_M ^ (N_M * N_B) * N_B ^ (N_M * N_B)) * (mulNegEntropy p_in ^ N_B * mulNegEntropy q_in ^ N_M)
          = (N_B ^ (N_M * N_B) * N_M ^ (N_M * N_B)) * (mulNegEntropy p_in ^ N_B * mulNegEntropy q_in ^ N_M) := by
            rw [Nat.mul_comm (N_M ^ _)]
      _   = (N_B ^ (N_M * N_B) * mulNegEntropy p_in ^ N_B) * (N_M ^ (N_M * N_B) * mulNegEntropy q_in ^ N_M) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (N_M ^ _),
                Nat.mul_comm (N_M ^ _) (mulNegEntropy p_in ^ N_B),
                Nat.mul_assoc (mulNegEntropy p_in ^ N_B), ← Nat.mul_assoc]
  dsimp only at hsub
  rw [hN, hPi, hrhs] at hsub
  exact hsub

theorem landauer_correlated_entropy_heat_tradeoff
    {p_in q_in : List Nat} {R_out : List (List Nat)} {c R : Nat}
    (hrect : ∀ row, row ∈ R_out → row.length = c)
    (hliouville : ListPerm (flattenMatrix R_out) (prodDist p_in q_in))
    (hsys_drop : R ^ (sumList p_in * sumList q_in) *
      mulNegEntropy (p_in.map (fun a => sumList q_in * a)) ≤
      mulNegEntropy (rowMarginals R_out)) :
    R ^ (sumList p_in * sumList q_in) * mulNegEntropy (colMarginals R_out) ≤
      mulNegEntropy (q_in.map (fun b => sumList p_in * b)) := by
  have hmarg := landauer_correlated_final_marginal_bound hrect hliouville
  let N := sumList p_in * sumList q_in
  let P_in := p_in.map (fun a => sumList q_in * a)
  let Q_in := q_in.map (fun b => sumList p_in * b)
  have h1 : (R ^ N * mulNegEntropy P_in) * mulNegEntropy (colMarginals R_out) ≤
      mulNegEntropy P_in * mulNegEntropy Q_in :=
    Nat.le_trans (Nat.mul_le_mul_right _ hsys_drop) hmarg
  have h2 : mulNegEntropy P_in * (R ^ N * mulNegEntropy (colMarginals R_out)) ≤
      mulNegEntropy P_in * mulNegEntropy Q_in := by
    calc
      mulNegEntropy P_in * (R ^ N * mulNegEntropy (colMarginals R_out))
          = (mulNegEntropy P_in * R ^ N) * mulNegEntropy (colMarginals R_out) := by
            rw [Nat.mul_assoc]
      _   = (R ^ N * mulNegEntropy P_in) * mulNegEntropy (colMarginals R_out) := by
            rw [Nat.mul_comm (mulNegEntropy P_in)]
      _   ≤ mulNegEntropy P_in * mulNegEntropy Q_in := h1
  exact Nat.le_of_mul_le_mul_left h2 (mulNegEntropy_pos P_in)

/-!
## Section 4: Exact Discrete Szilard Engine & Maxwell's Demon Closure
-/

/-- Formal specification of a 4-step discrete `m`-state Szilard Engine cycle
    over finite microstate lists `(Gas, Memory, Bath)`:
    - Step 1 (Measurement): Reversible bijection correlating Gas compartment `c ∈ G`
      with Demon memory `M` (initially blank `x0`), bath untouched (`B0 → B1`, `|B1| = |B0|`).
    - Step 2 (Controlled Expansion): Conditioned on memory `c`, an explicit microscopically
      injective gas+bath map `U_expand` expands the gas from compartment `g_c ∈ G` back into
      `G × B2`, from which `|B1| ≤ |G| · |B2|` is proved (`szilard_step2_liouville`), with
      work accounting assumed (hypothesis `hstep2_work_bound`: `w_ext · |B2| ≤ |B1|`).
    - Step 3 (Memory Reset / Erasure): Globally injective reset `U_erase` returning all `m`
      Demon memory states to blank `x0`, expanding the bath `B2 → B3`.
    - Step 4 (Cycle Closure): Net bath cardinality and net work balance over the complete cycle. -/
structure DiscreteSzilardCycle (γ μ β : Type) [DecidableEq γ] [DecidableEq μ] [DecidableEq β] where
  G : List γ
  M : List μ
  x0 : μ
  B0 : List β
  B1 : List β
  B2 : List β
  B3 : List β
  w_ext : Nat
  g_c : γ
  hg_c : g_c ∈ G
  U_expand : γ × β → γ × β
  U_erase : μ × β → μ × β
  hG_nodup : NoDup G
  hM_nodup : NoDup M
  hB0_nodup : NoDup B0
  hB1_nodup : NoDup B1
  hB2_nodup : NoDup B2
  hB3_nodup : NoDup B3
  hG_pos : 0 < G.length
  hB2_pos : 0 < B2.length
  /-- Demon memory has the same number of states as gas compartments (`|M| = |G|`). -/
  hMG_eq : M.length = G.length
  /-- Step 1 (Reversible Measurement): bath accessible microstate count is preserved. -/
  hstep1_meas : B1.length = B0.length
  /-- Step 2a (Microscopically Reversible Controlled Expansion): `U_expand` is injective on `{g_c} × B1`. -/
  hstep2_inj : ∀ b₁ b₂, b₁ ∈ B1 → b₂ ∈ B1 → U_expand (g_c, b₁) = U_expand (g_c, b₂) → b₁ = b₂
  /-- Step 2a (Target Closure): `U_expand` maps `{g_c} × B1` into `G × B2`. -/
  hstep2_maps : ∀ b, b ∈ B1 → (U_expand (g_c, b)).1 ∈ G ∧ (U_expand (g_c, b)).2 ∈ B2
  /-- Step 2b (Work Accounting Assumed — Hypothesis `hstep2_work_bound`):
      work accounting assumed (hypothesis `hstep2_work_bound`), bounding extracted work factor
      by bath volume contraction `w_ext * |B2| ≤ |B1|`. -/
  hstep2_work_bound : w_ext * B2.length ≤ B1.length
  /-- Step 3 (Microscopically Reversible Memory Reset `U_erase`): injective on `M × B2`. -/
  hstep3_inj : ∀ s₁ s₂, s₁ ∈ cartProd M B2 → s₂ ∈ cartProd M B2 → U_erase s₁ = U_erase s₂ → s₁ = s₂
  hstep3_reset : ∀ x b, x ∈ M → b ∈ B2 → (U_erase (x, b)).1 = x0
  hstep3_bath : ∀ x b, x ∈ M → b ∈ B2 → (U_erase (x, b)).2 ∈ B3

/-- **Step 2 Liouville Phase-Space Expansion Bound**:
    Derived directly from microscopic injectivity of `E.U_expand` on `{g_c} × B1` into `G × B2`
    via `liouville_injective_card_le` and `length_cartProd`. -/
theorem szilard_step2_liouville {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) :
    E.B1.length ≤ E.G.length * E.B2.length := by
  have hle : E.B1.length ≤ (cartProd E.G E.B2).length :=
    liouville_injective_card_le (U := fun b => E.U_expand (E.g_c, b))
      E.hB1_nodup
      (fun b₁ b₂ hb₁ hb₂ heq => E.hstep2_inj b₁ b₂ hb₁ hb₂ heq)
      (fun b hb => mem_cartProd.mpr (E.hstep2_maps b hb))
  rwa [length_cartProd] at hle

/-- **Step 2 Optimal Work Extraction Bound**:
    Conditioned on a `1`-out-of-`m` measurement, the multiplicative work factor
    extracted from the bath cannot exceed `m = |G|` (for `m = 2`, `w_ext ≤ 2`, i.e. `k_B T ln 2`),
    with work accounting assumed (hypothesis `hstep2_work_bound`) combined with the derived
    `szilard_step2_liouville`. -/
theorem szilard_step2_work_le_m {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) :
    E.w_ext ≤ E.G.length := by
  have h : E.w_ext * E.B2.length ≤ E.G.length * E.B2.length :=
    Nat.le_trans E.hstep2_work_bound (szilard_step2_liouville E)
  exact Nat.le_of_mul_le_mul_right h E.hB2_pos

/-- **Step 3 Mandatory Landauer Erasure Cost in the Szilard Cycle**:
    Resetting the Demon's `m`-state memory forces `|G| · |B2| ≤ |B3|`. -/
theorem szilard_step3_landauer_cost {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) :
    E.G.length * E.B2.length ≤ E.B3.length := by
  rw [← E.hMG_eq]
  exact landauer_erasure_bath_expansion_exact
    E.hM_nodup E.hB2_nodup E.hstep3_inj E.hstep3_reset E.hstep3_bath

/-- **Step 4a — Maxwell's Demon Closure (Bath Cannot Shrink Over a Cycle)**:
    Over a complete 4-step Szilard cycle returning both the gas and the Demon's memory
    to their initial states, the thermal bath's accessible microstate count cannot decrease:
    `|B0| ≤ |B3|`. -/
theorem szilard_cycle_bath_never_shrinks {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) :
    E.B0.length ≤ E.B3.length := by
  calc
    E.B0.length = E.B1.length := E.hstep1_meas.symm
    _ ≤ E.G.length * E.B2.length := szilard_step2_liouville E
    _ ≤ E.B3.length := szilard_step3_landauer_cost E

/-- **Step 4b — Maxwell's Demon Closure (No Net Cyclic Work Gain)**:
    With work accounting assumed (hypothesis `hstep2_work_bound`), the multiplicative work
    extracted in Step 2 is bounded by the multiplicative bath-expansion cost paid during
    Step 3 erasure: `w_ext · |B2| ≤ |B3|`, and for any integer erasure cost factor `w_cost`
    satisfying `|B3| ≤ w_cost · |B2|`, `w_ext ≤ w_cost`. -/
theorem szilard_cycle_no_net_work_gain {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) :
    E.w_ext * E.B2.length ≤ E.B3.length := by
  calc
    E.w_ext * E.B2.length ≤ E.B1.length := E.hstep2_work_bound
    _ = E.B0.length := E.hstep1_meas
    _ ≤ E.B3.length := szilard_cycle_bath_never_shrinks E

theorem szilard_cycle_work_le_erasure_cost {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β]
    (E : DiscreteSzilardCycle γ μ β) {w_cost : Nat}
    (hcost : E.B3.length ≤ w_cost * E.B2.length) :
    E.w_ext ≤ w_cost :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (szilard_cycle_no_net_work_gain E) hcost) E.hB2_pos

/-- **Cyclic Maxwell's Demon No-Go Theorem (Any Globally Injective Cycle)**:
    For ANY globally injective (Liouville-preserving) cyclic evolution
    `U_cycle : (γ × μ × β) → (γ × μ × β)` that starts with gas in `G`, Demon memory
    blank (`x0`), and bath in `B_in`, and ends with gas in `G`, Demon memory blank (`x0`),
    and bath in `B_out`, the thermal bath CANNOT contract: `|B_in| ≤ |B_out|`. -/
theorem maxwell_demon_universal_cyclic_impossibility {γ μ β : Type}
    [DecidableEq γ] [DecidableEq β]
    {U_cycle : γ × μ × β → γ × μ × β}
    {G : List γ} {x0 : μ} {B_in B_out : List β}
    (hG : NoDup G) (hBin : NoDup B_in) (hG_pos : 0 < G.length)
    (hinj : ∀ g₁ b₁ g₂ b₂, g₁ ∈ G → b₁ ∈ B_in → g₂ ∈ G → b₂ ∈ B_in →
      U_cycle (g₁, x0, b₁) = U_cycle (g₂, x0, b₂) → g₁ = g₂ ∧ b₁ = b₂)
    (hgas : ∀ g b, g ∈ G → b ∈ B_in → (U_cycle (g, x0, b)).1 ∈ G)
    (hmem : ∀ g b, g ∈ G → b ∈ B_in → (U_cycle (g, x0, b)).2.1 = x0)
    (hbath : ∀ g b, g ∈ G → b ∈ B_in → (U_cycle (g, x0, b)).2.2 ∈ B_out) :
    B_in.length ≤ B_out.length := by
  let f : γ × β → γ × β := fun p =>
    let res := U_cycle (p.1, x0, p.2)
    (res.1, res.2.2)
  have hprod : NoDup (cartProd G B_in) := nodup_cartProd hG hBin
  have hinj_f : ∀ s₁ s₂, s₁ ∈ cartProd G B_in → s₂ ∈ cartProd G B_in → f s₁ = f s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ hfeq
    have ⟨hg1, hb1⟩ := mem_cartProd.mp hs₁
    have ⟨hg2, hb2⟩ := mem_cartProd.mp hs₂
    have hm1 := hmem s₁.1 s₁.2 hg1 hb1
    have hm2 := hmem s₂.1 s₂.2 hg2 hb2
    have hUeq : U_cycle (s₁.1, x0, s₁.2) = U_cycle (s₂.1, x0, s₂.2) := by
      cases hu1 : U_cycle (s₁.1, x0, s₁.2) with
      | mk g1 mb1 =>
        cases mb1 with
        | mk m1 b1 =>
          cases hu2 : U_cycle (s₂.1, x0, s₂.2) with
          | mk g2 mb2 =>
            cases mb2 with
            | mk m2 b2 =>
              simp only [f, hu1, hu2] at hfeq
              injection hfeq with hgg hbb
              rw [hu1] at hm1
              rw [hu2] at hm2
              simp only at hm1 hm2
              subst hgg; subst hbb; rw [hm1, hm2]
    have ⟨hg, hb⟩ := hinj s₁.1 s₁.2 s₂.1 s₂.2 hg1 hb1 hg2 hb2 hUeq
    cases s₁; cases s₂; simp only at hg hb; subst hg; subst hb; rfl
  have hmaps_f : ∀ s, s ∈ cartProd G B_in → f s ∈ cartProd G B_out := by
    intro s hs
    have ⟨hg, hb⟩ := mem_cartProd.mp hs
    exact mem_cartProd.mpr ⟨hgas s.1 s.2 hg hb, hbath s.1 s.2 hg hb⟩
  have hle := liouville_injective_card_le hprod hinj_f hmaps_f
  rw [length_cartProd, length_cartProd] at hle
  exact Nat.le_of_mul_le_mul_left hle hG_pos

/-!
## Section 5: Concrete Verified Witnesses
(1-Bit Erasure `m=2`, 3-Bit Erasure `m=8`, Complete 4-Step Szilard Cycle,
 and Correlated Final-State Landauer Dissipation)
-/

/-- Helper to construct `NoDup` for concrete lists of `Nat`. -/
theorem nodup_2 : NoDup [0, 1] := by
  apply NoDup.cons
  · intro h; simp at h
  · apply NoDup.cons
    · intro h; cases h
    · exact NoDup.nil

theorem nodup_3 : NoDup [0, 1, 2] := by
  apply NoDup.cons
  · intro h; simp at h
  · apply NoDup.cons
    · intro h; simp at h
    · apply NoDup.cons
      · intro h; simp at h
      · exact NoDup.nil

theorem nodup_4 : NoDup [0, 1, 2, 3] := by
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  exact NoDup.nil

theorem nodup_8 : NoDup [0, 1, 2, 3, 4, 5, 6, 7] := by
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  apply NoDup.cons; · intro h; simp at h
  exact NoDup.nil

/-- Constructive linear pairing injectivity (`B * x1 + b1 = B * x2 + b2` with `b1, b2 < B`). -/
theorem linear_pair_inj {B x1 b1 x2 b2 : Nat}
    (hb1 : b1 < B) (hb2 : b2 < B) (heq : B * x1 + b1 = B * x2 + b2) :
    x1 = x2 ∧ b1 = b2 := by
  have hx : x1 = x2 := by
    by_cases h1 : x1 < x2
    · exfalso
      have hge : B * x1 + B ≤ B * x2 := by
        have hle : x1 + 1 ≤ x2 := h1
        have hm := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        exact hm
      have hlt : B * x1 + b1 < B * x2 + b2 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb1 (B * x1))
          (Nat.le_trans hge (Nat.le_add_right _ _))
      exact Nat.ne_of_lt hlt heq
    · by_cases h2 : x2 < x1
      · exfalso
        have hge : B * x2 + B ≤ B * x1 := by
          have hle : x2 + 1 ≤ x1 := h2
          have hm := Nat.mul_le_mul_left B hle
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        have hlt : B * x2 + b2 < B * x1 + b1 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb2 (B * x2))
            (Nat.le_trans hge (Nat.le_add_right _ _))
        exact Nat.ne_of_lt hlt heq.symm
      · exact Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
  subst hx
  exact ⟨rfl, Nat.add_left_cancel heq⟩

theorem mem_2_lt {x : Nat} (h : x ∈ [0, 1]) : x < 2 := by
  cases h with
  | head => decide
  | tail _ h => cases h with | head => decide | tail _ h => cases h

theorem mem_3_lt {x : Nat} (h : x ∈ [0, 1, 2]) : x < 3 := by
  cases h with
  | head => decide
  | tail _ h => cases h with | head => decide | tail _ h => cases h with | head => decide | tail _ h => cases h

theorem mem_8_lt {x : Nat} (h : x ∈ [0, 1, 2, 3, 4, 5, 6, 7]) : x < 8 := by
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h =>
  cases h with | head => decide | tail _ h => cases h

theorem lt_4_mem {n : Nat} (h : n < 4) : n ∈ [0, 1, 2, 3] := by
  match n with
  | 0 => exact List.Mem.head _
  | 1 => exact List.Mem.tail _ (List.Mem.head _)
  | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | k + 4 => exact absurd h (by omega)

theorem lt_6_mem {n : Nat} (h : n < 6) : n ∈ [0, 1, 2, 3, 4, 5] := by
  match n with
  | 0 => exact List.Mem.head _
  | 1 => exact List.Mem.tail _ (List.Mem.head _)
  | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 4 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | 5 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | k + 6 => exact absurd h (by omega)

theorem lt_16_mem {n : Nat} (h : n < 16) :
    n ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
  match n with
  | 0 => exact List.Mem.head _
  | 1 => exact List.Mem.tail _ (List.Mem.head _)
  | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 4 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | 5 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | 6 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | 7 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  | 8 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  | 9 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  | 10 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
  | 11 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
  | 12 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
  | 13 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
  | 14 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
  | 15 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))
  | k + 16 => exact absurd h (by omega)

/-- Concrete Witness 1: Reversible 1-bit Landauer reset (`m = 2`, `|B_in| = 3`, `|B_out| = 6`)
    using the exact bijective pairing `U(x, b) = (0, 3 * x + b)`. -/
def reset1BitMap (s : Nat × Nat) : Nat × Nat := (0, 3 * s.1 + s.2)

theorem witness_landauer_1bit_reset_exact :
    let B_in := [0, 1, 2]
    let B_out := [0, 1, 2, 3, 4, 5]
    2 ^ 1 * B_in.length ≤ B_out.length ∧
    B_out.length = 2 * B_in.length := by
  refine ⟨?_, rfl⟩
  exact landauer_k_bit_erasure_exact (U := reset1BitMap) (M_in := [0, 1]) (x0 := 0) (k := 1)
    nodup_2 nodup_3 rfl
    (by
      intro s₁ s₂ hs₁ hs₂ heq
      have ⟨_, h1b⟩ := mem_cartProd.mp hs₁
      have ⟨_, h2b⟩ := mem_cartProd.mp hs₂
      simp only [reset1BitMap] at heq
      injection heq with _ hval
      cases s₁ with | mk x1 b1 =>
      cases s₂ with | mk x2 b2 =>
      have ⟨hx, hb⟩ := linear_pair_inj (mem_3_lt h1b) (mem_3_lt h2b) hval
      simp only at hx hb
      rw [hx, hb])
    (by intro x b _ _; rfl)
    (by
      intro x b hx hb
      have hxlt := mem_2_lt hx
      have hblt := mem_3_lt hb
      simp only [reset1BitMap]
      exact lt_6_mem (by omega))

/-- Concrete Witness 2: Reversible 3-bit Landauer reset (`m = 2^3 = 8`, `|B_in| = 2`, `|B_out| = 16`)
    using `U(x, b) = (0, 2 * x + b)`. -/
def reset3BitMap (s : Nat × Nat) : Nat × Nat := (0, 2 * s.1 + s.2)

theorem witness_landauer_3bit_reset_exact :
    let B_in := [0, 1]
    let B_out := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    2 ^ 3 * B_in.length ≤ B_out.length ∧
    B_out.length = 8 * B_in.length := by
  refine ⟨?_, rfl⟩
  exact landauer_k_bit_erasure_exact (U := reset3BitMap) (M_in := [0, 1, 2, 3, 4, 5, 6, 7]) (x0 := 0) (k := 3)
    nodup_8 nodup_2 rfl
    (by
      intro s₁ s₂ hs₁ hs₂ heq
      have ⟨_, h1b⟩ := mem_cartProd.mp hs₁
      have ⟨_, h2b⟩ := mem_cartProd.mp hs₂
      simp only [reset3BitMap] at heq
      injection heq with _ hval
      cases s₁ with | mk x1 b1 =>
      cases s₂ with | mk x2 b2 =>
      have ⟨hx, hb⟩ := linear_pair_inj (mem_2_lt h1b) (mem_2_lt h2b) hval
      simp only at hx hb
      rw [hx, hb])
    (by intro x b _ _; rfl)
    (by
      intro x b hx hb
      have hxlt := mem_8_lt hx
      have hblt := mem_2_lt hb
      simp only [reset3BitMap]
      exact lt_16_mem (by omega))

/-- Concrete Witness 3: Complete reversible 4-step 1-bit Discrete Szilard Cycle
    (`G = [0, 1]`, `M = [0, 1]`, `B0 = B1 = B3 = [0, 1, 2, 3]`, `B2 = [0, 1]`, `w_ext = 2`)
    saturating BOTH Step 2 work extraction (`w_ext = 2`) AND Step 3 Landauer erasure
    (`|B3| = 2 * |B2| = 4 = |B0|`), with exact zero net cyclic gain. -/
def szilardExpand1BitTable (s : Nat × Nat) : Nat × Nat :=
  match s.2 with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (1, 1)

def concreteSzilard1Bit : DiscreteSzilardCycle Nat Nat Nat where
  G := [0, 1]
  M := [0, 1]
  x0 := 0
  B0 := [0, 1, 2, 3]
  B1 := [0, 1, 2, 3]
  B2 := [0, 1]
  B3 := [0, 1, 2, 3]
  w_ext := 2
  g_c := 0
  hg_c := List.Mem.head _
  U_expand := szilardExpand1BitTable
  U_erase := fun s => (0, 2 * s.1 + s.2)
  hG_nodup := nodup_2
  hM_nodup := nodup_2
  hB0_nodup := nodup_4
  hB1_nodup := nodup_4
  hB2_nodup := nodup_2
  hB3_nodup := nodup_4
  hG_pos := by decide
  hB2_pos := by decide
  hMG_eq := rfl
  hstep1_meas := rfl
  hstep2_inj := by
    intro b₁ b₂ hb₁ hb₂ heq
    cases hb₁ with
    | head =>
      cases hb₂ with
      | head => rfl
      | tail _ h2 =>
        cases h2 with | head => cases heq | tail _ h2 =>
        cases h2 with | head => cases heq | tail _ h2 =>
        cases h2 with | head => cases heq | tail _ h2 => cases h2
    | tail _ h1 =>
      cases h1 with
      | head =>
        cases hb₂ with
        | head => cases heq
        | tail _ h2 =>
          cases h2 with | head => rfl | tail _ h2 =>
          cases h2 with | head => cases heq | tail _ h2 =>
          cases h2 with | head => cases heq | tail _ h2 => cases h2
      | tail _ h1 =>
        cases h1 with
        | head =>
          cases hb₂ with
          | head => cases heq
          | tail _ h2 =>
            cases h2 with | head => cases heq | tail _ h2 =>
            cases h2 with | head => rfl | tail _ h2 =>
            cases h2 with | head => cases heq | tail _ h2 => cases h2
        | tail _ h1 =>
          cases h1 with
          | head =>
            cases hb₂ with
            | head => cases heq
            | tail _ h2 =>
              cases h2 with | head => cases heq | tail _ h2 =>
              cases h2 with | head => cases heq | tail _ h2 =>
              cases h2 with | head => rfl | tail _ h2 => cases h2
          | tail _ h1 => cases h1
  hstep2_maps := by
    intro b hb
    cases hb with | head => exact ⟨by decide, by decide⟩ | tail _ h =>
    cases h with | head => exact ⟨by decide, by decide⟩ | tail _ h =>
    cases h with | head => exact ⟨by decide, by decide⟩ | tail _ h =>
    cases h with | head => exact ⟨by decide, by decide⟩ | tail _ h => cases h
  hstep2_work_bound := by decide
  hstep3_inj := by
    intro s₁ s₂ hs₁ hs₂ heq
    have ⟨_, h1b⟩ := mem_cartProd.mp hs₁
    have ⟨_, h2b⟩ := mem_cartProd.mp hs₂
    injection heq with _ hval
    cases s₁ with | mk x1 b1 =>
    cases s₂ with | mk x2 b2 =>
    have ⟨hx, hb⟩ := linear_pair_inj (mem_2_lt h1b) (mem_2_lt h2b) hval
    simp only at hx hb
    rw [hx, hb]
  hstep3_reset := by intro x b _ _; rfl
  hstep3_bath := by
    intro x b hx hb
    have hxlt := mem_2_lt hx
    have hblt := mem_2_lt hb
    exact lt_4_mem (by omega)

theorem witness_szilard_4step_cycle_saturated :
    concreteSzilard1Bit.G.length * concreteSzilard1Bit.B2.length = concreteSzilard1Bit.B3.length ∧
    concreteSzilard1Bit.w_ext = concreteSzilard1Bit.G.length ∧
    concreteSzilard1Bit.B0.length = concreteSzilard1Bit.B3.length := by
  refine ⟨Nat.le_antisymm (szilard_step3_landauer_cost concreteSzilard1Bit) (by decide),
          Nat.le_antisymm (szilard_step2_work_le_m concreteSzilard1Bit) (by decide),
          Nat.le_antisymm (szilard_cycle_bath_never_shrinks concreteSzilard1Bit) (by decide)⟩

/-- Concrete Witness 4: Exact Multiplicative Entropy-Heat Tradeoff for 1-bit erasure
    with a 2-state thermal bath transitioning from pure `[2, 0]` (`Π = 4`) to uniform `[1, 1]` (`Π = 1`):
    `2^2 · Π([1, 1]) = 4 ≤ 4 = Π([2, 0])` (exact Landauer saturation). -/
theorem witness_multiplicative_landauer_entropy_tradeoff :
    2 ^ 2 * mulNegEntropy [1, 1] ≤ mulNegEntropy [2, 0] := by
  exact landauer_uniform_reset_entropy_bound (m := 2) (N_B := 2)
    (by decide) rfl rfl (by decide)

/-- Concrete Witness 5: Strict Correlated Final-State Subadditivity Witness (`I(M:B) > 0`):
    For the perfectly correlated joint matrix `R = [[1, 0], [0, 1]]` (`N = 2`),
    marginals are `P = [1, 1]` and `Q = [1, 1]`, giving
    `Π(P) · Π(Q) = 1 < 4 = 2^2 · Π(R)` (exact mutual information factor `4 = 2^2`, i.e. `1` bit). -/
theorem witness_correlated_subadditivity_strict :
    let R := [[1, 0], [0, 1]]
    mulNegEntropy (rowMarginals R) * mulNegEntropy (colMarginals R) <
      (sumList (flattenMatrix R)) ^ (sumList (flattenMatrix R)) * mulNegEntropy (flattenMatrix R) := by
  decide

/-- Concrete Witness 6: Saturated Correlated Landauer 1-Bit Entropy-Heat Tradeoff:
    instantiates `landauer_correlated_entropy_heat_tradeoff` on `p_in = [1, 1]`, `q_in = [2, 0]`,
    `R_out = [[2, 2], [0, 0]]`, `R = 2`, achieving exact saturation `256 ≤ 256`. -/
theorem witness_correlated_landauer_1bit :
    2 ^ (2 * 2) * mulNegEntropy (colMarginals [[2, 2], [0, 0]]) ≤
      mulNegEntropy ([2, 0].map (fun b => 2 * b)) :=
  landauer_correlated_entropy_heat_tradeoff
    (p_in := [1, 1]) (q_in := [2, 0]) (R_out := [[2, 2], [0, 0]]) (c := 2) (R := 2)
    (by
      intro row hrow
      cases hrow with
      | head => rfl
      | tail _ h => cases h with | head => rfl | tail _ h => cases h)
    (ListPerm.cons 2 (ListPerm.swap 2 0 [0]))
    (by decide)

/-!
## Section 6: Master Synthesis Theorem
-/

/-- **Master Synthesis (Exact Multiplicative Landauer & Discrete Szilard Closure)**:
    Packages three statements of this module:
    (1) Exact `k`-bit multiplicative Landauer bath expansion `2^k · |B_in| ≤ |B_out|`,
    (2) Exact multiplicative subadditivity `Π(P) · Π(Q) ≤ N^N · Π(R)` for correlated joint states,
    (3) Complete 4-step Szilard cycle closure (`|B0| ≤ |B3|` and `w_ext · |B2| ≤ |B3|`). -/
theorem pillar5_landauer_szilard_master_synthesis :
    (∀ {α β : Type} [DecidableEq β] (U : α × β → α × β) (M_in : List α) (B_in B_out : List β) (x0 : α) (k : Nat),
      NoDup M_in → NoDup B_in → M_in.length = 2 ^ k →
      (∀ s₁ s₂, s₁ ∈ cartProd M_in B_in → s₂ ∈ cartProd M_in B_in → U s₁ = U s₂ → s₁ = s₂) →
      (∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).1 = x0) →
      (∀ x b, x ∈ M_in → b ∈ B_in → (U (x, b)).2 ∈ B_out) →
      2 ^ k * B_in.length ≤ B_out.length) ∧
    (∀ (R : List (List Nat)) (c : Nat),
      (∀ row, row ∈ R → row.length = c) →
      mulNegEntropy (rowMarginals R) * mulNegEntropy (colMarginals R) ≤
        (sumList (flattenMatrix R)) ^ (sumList (flattenMatrix R)) * mulNegEntropy (flattenMatrix R)) ∧
    (∀ {γ μ β : Type} [DecidableEq γ] [DecidableEq μ] [DecidableEq β] (E : DiscreteSzilardCycle γ μ β),
      E.B0.length ≤ E.B3.length ∧ E.w_ext * E.B2.length ≤ E.B3.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β _ U M_in B_in B_out x0 k hM hB hlen hinj hres hbath
    exact landauer_k_bit_erasure_exact hM hB hlen hinj hres hbath
  · intro R c hrect
    exact nat_mul_subadditivity R c hrect
  · intro γ μ β _ _ _ E
    exact ⟨szilard_cycle_bath_never_shrinks E, szilard_cycle_no_net_work_gain E⟩

end DiscreteMath.Thermo.LandauerSzilard
