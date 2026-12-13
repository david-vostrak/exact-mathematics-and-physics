-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  TuranFlag/Basic.lean
  Choice-free Init-only foundations for finite simple graphs, exact finite sums
  over Fin n and List, constructive Cauchy-Schwarz, handshaking, and triangle counting.
-/

namespace TuranFlag

/-! ### 1. Constructive Finite Sums over `Fin n` in `Nat` -/

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_const (n c : Nat) : finSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp [finSum, ih, Nat.succ_mul]

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [finSum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.add_mul]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

theorem finSum_ite_eq {n : Nat} (a : Fin n) (c : Nat) :
    finSum (fun i : Fin n => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : a = Fin.last n
    · subst hlast
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have hv := congrArg Fin.val heq
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
      simp [h0]
    · have ha : a.val < n := by
        have hlt := a.isLt
        have hne : a.val ≠ n := by
          intro hv
          apply hlast
          exact Fin.ext hv
        omega
      let a' : Fin n := ⟨a.val, ha⟩
      have hcast : a'.castSucc = a := Fin.ext rfl
      have hneq : (Fin.last n = a) = False := propext ⟨fun h => hlast h.symm, False.elim⟩
      have hsub : finSum (fun i : Fin n => if i.castSucc = a then c else 0) =
                  finSum (fun i : Fin n => if i = a' then c else 0) := by
        apply finSum_congr
        intro i
        have hiff : (i.castSucc = a) ↔ (i = a') := by
          constructor
          · intro h
            exact Fin.ext (by simpa [Fin.castSucc, a'] using congrArg Fin.val h)
          · intro h
            subst h
            exact hcast
        by_cases hi : i = a'
        · subst hi
          simp only [hcast, ↓reduceIte]
        · have hi2 : i.castSucc ≠ a := fun h => hi (hiff.mp h)
          simp only [hi2, hi, ↓reduceIte]
      rw [hsub, ih a']
      have hne2 : Fin.last n ≠ a := fun h => hlast h.symm
      simp [hne2]

theorem finSum_eq_zero_of_all_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_pos_of_le {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    f a ≤ finSum f := by
  have h1 : finSum (fun i : Fin n => if i = a then f a else 0) = f a := finSum_ite_eq a (f a)
  rw [← h1]
  apply finSum_le_finSum
  intro i
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

/-- Elementary Nat inequality `2 * a * b ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : a * a + (a + d) * (a + d) = 2 * a * (a + d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d a]
      omega
    omega
  | inr h =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (b + d) * (b + d) + b * b = 2 * (b + d) * b + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d b]
      omega
    omega

/-- Elementary Nat inequality `4 * a * b ≤ (a + b) * (a + b)`. -/
theorem four_mul_le_add_sq (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b) := by
  have h := two_mul_le_sq_add_sq a b
  have hexp : (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm b a]
    omega
  have h4 : 4 * a * b = 2 * a * b + 2 * a * b := by
    have : 4 * a = 2 * a + 2 * a := by omega
    rw [this, Nat.add_mul]
  omega

/-- Constructive Cauchy-Schwarz over `Fin n` in `Nat`: `(∑ f)^2 ≤ n * ∑ f^2`. -/
theorem finSum_sq_le {n : Nat} (f : Fin n → Nat) :
    finSum f * finSum f ≤ n * finSum (fun i => f i * f i) := by
  have hpt : ∀ i j : Fin n, 2 * f i * f j ≤ f i * f i + f j * f j :=
    fun i j => two_mul_le_sq_add_sq (f i) (f j)
  have hsum :
      finSum (fun i => finSum (fun j => 2 * f i * f j)) ≤
      finSum (fun i => finSum (fun j => f i * f i + f j * f j)) :=
    finSum_le_finSum (fun i => finSum_le_finSum (fun j => hpt i j))
  have hlhs :
      finSum (fun i => finSum (fun j => 2 * f i * f j)) = 2 * (finSum f * finSum f) := by
    have h1 : finSum (fun i => finSum (fun j => 2 * f i * f j)) =
              finSum (fun i => 2 * f i * finSum f) := by
      apply finSum_congr; intro i
      exact finSum_mul_left (2 * f i) f
    rw [h1, finSum_mul_right, finSum_mul_left, Nat.mul_assoc]
  have hrhs :
      finSum (fun i => finSum (fun j => f i * f i + f j * f j)) =
      2 * (n * finSum (fun i => f i * f i)) := by
    have h1 : finSum (fun i => finSum (fun j => f i * f i + f j * f j)) =
              finSum (fun i => n * (f i * f i) + finSum (fun j => f j * f j)) := by
      apply finSum_congr; intro i
      rw [finSum_add, finSum_const]
    rw [h1, finSum_add, finSum_mul_left, finSum_const]
    omega
  rw [hlhs, hrhs] at hsum
  omega

/-! ### 2. Constructive Finite Sums over `Fin n` in `Int` -/

def finSumZ : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumZ (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSumZ_zero (n : Nat) : finSumZ (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumZ, ih]

theorem finSumZ_const (n : Nat) (c : Int) : finSumZ (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih =>
    simp only [finSumZ, ih, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]

theorem finSumZ_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumZ f = finSumZ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [finSumZ, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumZ_add {n : Nat} (f g : Fin n → Int) :
    finSumZ (fun i => f i + g i) = finSumZ f + finSumZ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumZ, ih]
    omega

theorem finSumZ_sub {n : Nat} (f g : Fin n → Int) :
    finSumZ (fun i => f i - g i) = finSumZ f - finSumZ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumZ, ih]
    omega

theorem finSumZ_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumZ (fun i => c * f i) = c * finSumZ f := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih =>
    simp only [finSumZ, ih, Int.mul_add]

theorem finSumZ_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumZ (fun i => f i * c) = finSumZ f * c := by
  induction n with
  | zero => simp [finSumZ]
  | succ n ih =>
    simp only [finSumZ, ih, Int.add_mul]

theorem finSumZ_le_finSumZ {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumZ f ≤ finSumZ g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSumZ]
    exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSumZ_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumZ f := by
  rw [← finSumZ_zero n]
  exact finSumZ_le_finSumZ h

theorem finSumZ_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumZ (fun i => finSumZ (fun j => f i j)) =
      finSumZ (fun j => finSumZ (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [finSumZ, finSumZ_zero]
  | succ m ih =>
    simp only [finSumZ, ih, ← finSumZ_add]

theorem finSumZ_ofNat_eq {n : Nat} (f : Fin n → Nat) :
    finSumZ (fun i => (f i : Int)) = (finSum f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumZ, finSum, ih, Int.natCast_add]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-! ### 3. Constructive Finite Sums over `List` in `Int` -/

def listSumZ {α : Type u} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSumZ xs f

theorem listSumZ_nil {α : Type u} (f : α → Int) : listSumZ [] f = 0 := rfl

theorem listSumZ_cons {α : Type u} (x : α) (xs : List α) (f : α → Int) :
    listSumZ (x :: xs) f = f x + listSumZ xs f := rfl

theorem listSumZ_append {α : Type u} (xs ys : List α) (f : α → Int) :
    listSumZ (xs ++ ys) f = listSumZ xs f + listSumZ ys f := by
  induction xs with
  | nil => simp [listSumZ]
  | cons x xs ih =>
    simp only [List.cons_append, listSumZ, ih]
    omega

theorem listSumZ_map {α : Type u} {β : Type v} (xs : List α) (g : α → β) (f : β → Int) :
    listSumZ (xs.map g) f = listSumZ xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.map, listSumZ, ih]

theorem listSumZ_congr {α : Type u} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : listSumZ xs f = listSumZ xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumZ]
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun y hy => h y (List.Mem.tail x hy))
    rw [hx, hxs]

theorem listSumZ_zero {α : Type u} (xs : List α) : listSumZ xs (fun _ => (0 : Int)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listSumZ, ih]

theorem listSumZ_const {α : Type u} (xs : List α) (c : Int) :
    listSumZ xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [listSumZ]
  | cons _ xs ih =>
    simp only [listSumZ, List.length_cons, ih, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]
    omega

theorem listSumZ_add {α : Type u} (xs : List α) (f g : α → Int) :
    listSumZ xs (fun x => f x + g x) = listSumZ xs f + listSumZ xs g := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [listSumZ, ih]
    omega

theorem listSumZ_sub {α : Type u} (xs : List α) (f g : α → Int) :
    listSumZ xs (fun x => f x - g x) = listSumZ xs f - listSumZ xs g := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [listSumZ, ih]
    omega

theorem listSumZ_mul_left {α : Type u} (xs : List α) (c : Int) (f : α → Int) :
    listSumZ xs (fun x => c * f x) = c * listSumZ xs f := by
  induction xs with
  | nil => simp [listSumZ]
  | cons _ xs ih =>
    simp only [listSumZ, ih, Int.mul_add]

theorem listSumZ_le_listSumZ {α : Type u} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSumZ xs f ≤ listSumZ xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [listSumZ]
    exact Int.add_le_add (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem listSumZ_nonneg {α : Type u} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listSumZ xs f := by
  rw [← listSumZ_zero xs]
  exact listSumZ_le_listSumZ h

theorem listSumZ_comm {α : Type u} {β : Type v} (xs : List α) (ys : List β) (f : α → β → Int) :
    listSumZ xs (fun x => listSumZ ys (fun y => f x y)) =
      listSumZ ys (fun y => listSumZ xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [listSumZ, listSumZ_zero]
  | cons x xs ih =>
    simp only [listSumZ, ih, ← listSumZ_add]

/-! ### 4. Finite Simple Graphs, Cliques, Degrees, Edges, and Triangles -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

namespace SimpleGraph

def compl {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := if u = v then false else !G.adj u v
  loopless v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', G.symm u v]

def induced {n k : Nat} (G : SimpleGraph n) (ι : Fin k → Fin n) : SimpleGraph k where
  adj i j := G.adj (ι i) (ι j)
  loopless i := G.loopless (ι i)
  symm i j := G.symm (ι i) (ι j)

def IsClique {n : Nat} (G : SimpleGraph n) (k : Nat) (f : Fin k → Fin n) : Prop :=
  ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true

def CliqueFree {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ¬ ∃ f : Fin k → Fin n, G.IsClique k f

def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  G.CliqueFree 3

theorem triangleFree_iff {n : Nat} (G : SimpleGraph n) :
    G.TriangleFree ↔
      ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false := by
  constructor
  · intro htf u v w huv hvw
    cases huw : G.adj u w
    · rfl
    · exfalso
      apply htf
      let f : Fin 3 → Fin n
        | ⟨0, _⟩ => u
        | ⟨1, _⟩ => v
        | ⟨2, _⟩ => w
      refine ⟨f, ?_⟩
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact huv
      | ⟨0, _⟩, ⟨2, _⟩ => exact huw
      | ⟨1, _⟩, ⟨0, _⟩ => rw [G.symm]; exact huv
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact hvw
      | ⟨2, _⟩, ⟨0, _⟩ => rw [G.symm]; exact huw
      | ⟨2, _⟩, ⟨1, _⟩ => rw [G.symm]; exact hvw
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
  · intro h ⟨f, hf⟩
    have h01 : G.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) = true :=
      hf ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    have h12 : G.adj (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) = true :=
      hf ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
    have h02 : G.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) = true :=
      hf ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    have hfalse := h (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) h01 h12
    rw [h02] at hfalse
    cases hfalse

theorem cliqueFree_induced {n k m : Nat} (G : SimpleGraph n) (ι : Fin m → Fin n)
    (hcf : G.CliqueFree k) : (G.induced ι).CliqueFree k := by
  intro ⟨f, hf⟩
  apply hcf
  refine ⟨fun i => ι (f i), ?_⟩
  intro i j hij
  exact hf i j hij

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  finSum (fun u => if G.adj v u then 1 else 0)

def twoE {n : Nat} (G : SimpleGraph n) : Nat :=
  finSum (fun v => G.deg v)

def numEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  finSum (fun u => finSum (fun v => if u.val < v.val && G.adj u v then 1 else 0))

theorem deg_add_deg_compl {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    G.deg v + G.compl.deg v = n - 1 := by
  have h1 : G.deg v + G.compl.deg v + 1 = n := by
    have hpt : ∀ u : Fin n,
        (if G.adj v u then 1 else 0) + (if G.compl.adj v u then 1 else 0) +
        (if u = v then 1 else 0) = 1 := by
      intro u
      by_cases huv : u = v
      · subst huv
        simp [SimpleGraph.compl, G.loopless]
      · have hvu : v ≠ u := fun h => huv h.symm
        simp only [SimpleGraph.compl, hvu, huv, ↓reduceIte]
        cases G.adj v u <;> rfl
    have hsum : finSum (fun u : Fin n =>
        (if G.adj v u then 1 else 0) + (if G.compl.adj v u then 1 else 0) +
        (if u = v then 1 else 0)) = finSum (fun _ : Fin n => 1) :=
      finSum_congr hpt
    rw [finSum_add, finSum_add, finSum_const, finSum_ite_eq v 1] at hsum
    simpa [deg] using hsum
  have hn : 1 ≤ n := by have := v.isLt; omega
  omega

theorem deg_le {n : Nat} (G : SimpleGraph n) (v : Fin n) : G.deg v ≤ n - 1 := by
  have h := G.deg_add_deg_compl v
  omega

theorem deg_compl {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    G.compl.deg v = n - 1 - G.deg v := by
  have h := G.deg_add_deg_compl v
  omega

/-- Exact Handshaking Lemma: `2 * numEdges G = twoE G`. -/
theorem two_mul_numEdges {n : Nat} (G : SimpleGraph n) :
    2 * G.numEdges = G.twoE := by
  have hsplit : ∀ u v : Fin n,
      (if G.adj u v then 1 else 0) =
      (if u.val < v.val && G.adj u v then 1 else 0) +
      (if v.val < u.val && G.adj u v then 1 else 0) := by
    intro u v
    cases hadj : G.adj u v
    · simp
    · have hne : u.val ≠ v.val := by
        intro heq
        have hu : u = v := Fin.ext heq
        subst hu
        rw [G.loopless] at hadj
        cases hadj
      by_cases hlt : u.val < v.val
      · have hgt : ¬(v.val < u.val) := by omega
        simp [hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [hlt, hgt]
  have hsum : G.twoE =
      finSum (fun u => finSum (fun v => if u.val < v.val && G.adj u v then 1 else 0)) +
      finSum (fun u => finSum (fun v => if v.val < u.val && G.adj u v then 1 else 0)) := by
    unfold twoE deg
    have h0 := finSum_congr (fun u => finSum_congr (fun v => hsplit u v))
    rw [h0]
    have h1 := finSum_congr (fun u => finSum_add
      (fun v => if u.val < v.val && G.adj u v then 1 else 0)
      (fun v => if v.val < u.val && G.adj u v then 1 else 0))
    rw [h1, finSum_add]
  have hswap :
      finSum (fun u => finSum (fun v => if v.val < u.val && G.adj u v then 1 else 0)) =
      G.numEdges := by
    rw [finSum_comm]
    unfold numEdges
    apply finSum_congr; intro v
    apply finSum_congr; intro u
    rw [G.symm u v]
  rw [hswap] at hsum
  unfold numEdges at *
  omega

/-! ### 5. Ordered and Unordered Triangle Counting -/

def orderedTriangles {n : Nat} (G : SimpleGraph n) : Nat :=
  finSum (fun u => finSum (fun v => finSum (fun w =>
    if G.adj u v && G.adj v w && G.adj u w then 1 else 0)))

def numTriangles {n : Nat} (G : SimpleGraph n) : Nat :=
  finSum (fun u => finSum (fun v => finSum (fun w =>
    if u.val < v.val && v.val < w.val && G.adj u v && G.adj v w && G.adj u w then 1 else 0)))

def numMonoTriangles {n : Nat} (G : SimpleGraph n) : Nat :=
  G.numTriangles + G.compl.numTriangles

/-- Exact 6-fold symmetry of triangle counting: `6 * numTriangles G = orderedTriangles G`. -/
theorem six_mul_numTriangles {n : Nat} (G : SimpleGraph n) :
    6 * G.numTriangles = G.orderedTriangles := by
  let tri (u v w : Fin n) : Bool := G.adj u v && G.adj v w && G.adj u w
  let s1 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if u.val < v.val && v.val < w.val && tri u v w then 1 else 0)))
  let s2 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if u.val < w.val && w.val < v.val && tri u v w then 1 else 0)))
  let s3 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if v.val < u.val && u.val < w.val && tri u v w then 1 else 0)))
  let s4 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if v.val < w.val && w.val < u.val && tri u v w then 1 else 0)))
  let s5 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if w.val < u.val && u.val < v.val && tri u v w then 1 else 0)))
  let s6 := finSum (fun u => finSum (fun v => finSum (fun w =>
    if w.val < v.val && v.val < u.val && tri u v w then 1 else 0)))
  have htri_symm : ∀ u v w : Fin n,
      tri u w v = tri u v w ∧ tri v u w = tri u v w ∧
      tri v w u = tri u v w ∧ tri w u v = tri u v w ∧ tri w v u = tri u v w := by
    intro u v w
    simp only [tri, G.symm v u, G.symm w v, G.symm w u]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      cases G.adj u v <;> cases G.adj v w <;> cases G.adj u w <;> rfl
  have hs1 : s1 = G.numTriangles := by
    unfold s1 numTriangles tri
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    apply finSum_congr; intro w
    simp [Bool.and_assoc]
  have hs2 : s2 = s1 := by
    unfold s2 s1
    apply finSum_congr; intro u
    rw [finSum_comm]
    apply finSum_congr; intro v
    apply finSum_congr; intro w
    rw [(htri_symm u v w).1]
  have hs3 : s3 = s1 := by
    unfold s3 s1
    rw [finSum_comm]
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    apply finSum_congr; intro w
    rw [(htri_symm u v w).2.1]
  have hs4 : s4 = s1 := by
    unfold s4 s1
    rw [finSum_comm]
    apply finSum_congr; intro v
    rw [finSum_comm]
    apply finSum_congr; intro w
    apply finSum_congr; intro u
    have h := (htri_symm v w u).2.2.2.1
    rw [h]
  have hs5 : s5 = s1 := by
    unfold s5 s1
    have h1 : finSum (fun u => finSum (fun v => finSum (fun w =>
        if w.val < u.val && u.val < v.val && tri u v w then 1 else 0))) =
      finSum (fun u => finSum (fun w => finSum (fun v =>
        if w.val < u.val && u.val < v.val && tri u v w then 1 else 0))) := by
      apply finSum_congr; intro u; exact finSum_comm _
    rw [h1, finSum_comm]
    apply finSum_congr; intro w
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    rw [(htri_symm w u v).2.2.1]
  have hs6 : s6 = s1 := by
    unfold s6 s1
    have h1 : finSum (fun u => finSum (fun v => finSum (fun w =>
        if w.val < v.val && v.val < u.val && tri u v w then 1 else 0))) =
      finSum (fun u => finSum (fun w => finSum (fun v =>
        if w.val < v.val && v.val < u.val && tri u v w then 1 else 0))) := by
      apply finSum_congr; intro u; exact finSum_comm _
    rw [h1, finSum_comm]
    apply finSum_congr; intro w
    rw [finSum_comm]
    apply finSum_congr; intro v
    apply finSum_congr; intro u
    rw [(htri_symm w v u).2.2.2.2]
  have hpt : ∀ u v w : Fin n,
      (if tri u v w then 1 else 0) =
      (if u.val < v.val && v.val < w.val && tri u v w then 1 else 0) +
      (if u.val < w.val && w.val < v.val && tri u v w then 1 else 0) +
      (if v.val < u.val && u.val < w.val && tri u v w then 1 else 0) +
      (if v.val < w.val && w.val < u.val && tri u v w then 1 else 0) +
      (if w.val < u.val && u.val < v.val && tri u v w then 1 else 0) +
      (if w.val < v.val && v.val < u.val && tri u v w then 1 else 0) := by
    intro u v w
    cases htr : tri u v w
    · simp
    · have hparts : (G.adj u v = true ∧ G.adj v w = true) ∧ G.adj u w = true := by
        simpa [tri, Bool.and_eq_true] using htr
      have huv : G.adj u v = true := hparts.1.1
      have hvw : G.adj v w = true := hparts.1.2
      have huw : G.adj u w = true := hparts.2
      have hne_uv : u.val ≠ v.val := fun h => by
        have := Fin.ext h; subst this; rw [G.loopless] at huv; cases huv
      have hne_vw : v.val ≠ w.val := fun h => by
        have := Fin.ext h; subst this; rw [G.loopless] at hvw; cases hvw
      have hne_uw : u.val ≠ w.val := fun h => by
        have := Fin.ext h; subst this; rw [G.loopless] at huw; cases huw
      have hord : ∀ (a b c : Nat), a ≠ b → b ≠ c → a ≠ c →
          (if decide (a < b) && decide (b < c) then 1 else 0) +
          (if decide (a < c) && decide (c < b) then 1 else 0) +
          (if decide (b < a) && decide (a < c) then 1 else 0) +
          (if decide (b < c) && decide (c < a) then 1 else 0) +
          (if decide (c < a) && decide (a < b) then 1 else 0) +
          (if decide (c < b) && decide (b < a) then 1 else 0) = 1 := by
        intro a b c hab hbc hac
        rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases Nat.lt_or_gt_of_ne hbc with h2 | h2 <;>
        rcases Nat.lt_or_gt_of_ne hac with h3 | h3
        · have n1 : ¬(c < b) := by omega
          have n2 : ¬(b < a) := by omega
          have n3 : ¬(c < a) := by omega
          simp [h1, h2, h3, n1, n2, n3]
        · omega
        · have n1 : ¬(b < c) := by omega
          have n2 : ¬(b < a) := by omega
          have n3 : ¬(c < a) := by omega
          simp [h1, h2, h3, n1, n2, n3]
        · have n1 : ¬(b < c) := by omega
          have n2 : ¬(a < c) := by omega
          have n3 : ¬(b < a) := by omega
          simp [h1, h2, h3, n1, n2, n3]
        · have n1 : ¬(a < b) := by omega
          have n2 : ¬(c < b) := by omega
          have n3 : ¬(c < a) := by omega
          simp [h1, h2, h3, n1, n2, n3]
        · have n1 : ¬(a < b) := by omega
          have n2 : ¬(a < c) := by omega
          have n3 : ¬(c < b) := by omega
          simp [h1, h2, h3, n1, n2, n3]
        · omega
        · have n1 : ¬(a < b) := by omega
          have n2 : ¬(b < c) := by omega
          have n3 : ¬(a < c) := by omega
          simp [h1, h2, h3, n1, n2, n3]
      simpa [Bool.and_true] using (hord u.val v.val w.val hne_uv hne_vw hne_uw).symm
  have htot : G.orderedTriangles = s1 + s2 + s3 + s4 + s5 + s6 := by
    unfold orderedTriangles
    have h0 : finSum (fun u => finSum (fun v => finSum (fun w =>
        if G.adj u v && G.adj v w && G.adj u w then 1 else 0))) =
      finSum (fun u => finSum (fun v => finSum (fun w =>
        (if u.val < v.val && v.val < w.val && tri u v w then 1 else 0) +
        (if u.val < w.val && w.val < v.val && tri u v w then 1 else 0) +
        (if v.val < u.val && u.val < w.val && tri u v w then 1 else 0) +
        (if v.val < w.val && w.val < u.val && tri u v w then 1 else 0) +
        (if w.val < u.val && u.val < v.val && tri u v w then 1 else 0) +
        (if w.val < v.val && v.val < u.val && tri u v w then 1 else 0)))) :=
      finSum_congr (fun u => finSum_congr (fun v => finSum_congr (fun w => hpt u v w)))
    rw [h0]
    simp only [finSum_add]
    rfl
  rw [htot, hs2, hs3, hs4, hs5, hs6, hs1]
  omega

theorem numTriangles_eq_zero_of_triangleFree {n : Nat} (G : SimpleGraph n)
    (htf : G.TriangleFree) : G.numTriangles = 0 := by
  have hord : G.orderedTriangles = 0 := by
    unfold orderedTriangles
    apply finSum_eq_zero_of_all_zero; intro u
    apply finSum_eq_zero_of_all_zero; intro v
    apply finSum_eq_zero_of_all_zero; intro w
    have hiff := (G.triangleFree_iff).mp htf u v w
    cases huv : G.adj u v
    · simp
    · cases hvw : G.adj v w
      · simp
      · have huw := hiff huv hvw
        simp [huw]
  have h6 := G.six_mul_numTriangles
  omega

end SimpleGraph

/-! ### 6. Pascal Binomial Coefficients and Distinct-Tuple Counts -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : choose n (n + 1) = 0 := by
      clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        simp only [choose]
        have h1 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' =>
              simp only [choose]
              rw [iha (b' + 1) (by omega), iha b' (by omega)]
        exact h1 (m + 1) (m + 2) (by omega)
    simp [choose, hgt, ih]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_zero]

theorem two_mul_choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_one, Nat.mul_add]
    rw [ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      exact h

theorem six_mul_choose_three (n : Nat) : 6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, Nat.mul_add]
    rw [ih]
    have h2 := two_mul_choose_two n
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hstep : 6 * choose (k + 2) 2 = 3 * ((k + 2) * (k + 1)) := by
        have h2' : 2 * choose (k + 2) 2 = (k + 2) * (k + 1) := h2
        omega
      change (k + 2) * (k + 1) * k + 6 * choose (k + 2) 2 = (k + 3) * (k + 2) * (k + 1)
      rw [hstep]
      have h1 : (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) =
                (k + 2) * (k + 1) * (k + 3) := by
        rw [Nat.mul_comm 3 ((k + 2) * (k + 1)), ← Nat.mul_add]
      rw [h1, Nat.mul_comm ((k + 2) * (k + 1)) (k + 3), Nat.mul_assoc]

/-- Count of ordered distinct triples `(u, v, w)` in `Fin n` is `n * (n - 1) * (n - 2)`. -/
theorem ordered_distinct_triples_count (n : Nat) :
    finSum (fun u : Fin n => finSum (fun v : Fin n => finSum (fun w : Fin n =>
      if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0))) = n * (n - 1) * (n - 2) := by
  have hinner : ∀ u v : Fin n,
      finSum (fun w : Fin n => if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0) =
      if u = v then 0 else n - 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      apply finSum_eq_zero_of_all_zero; intro w
      simp
    · simp only [huv, ↓reduceIte]
      have hpt : ∀ w : Fin n,
          (if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0) +
          (if w = u then 1 else 0) + (if w = v then 1 else 0) = 1 := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          have hvu : w ≠ v := huv
          simp [hvu]
        · by_cases hwv : w = v
          · subst hwv
            simp [hwu]
          · have h1 : v ≠ w := fun h => hwv h.symm
            have h2 : u ≠ w := fun h => hwu h.symm
            simp [huv, hwu, hwv, h1, h2]
      have hsum : finSum (fun w : Fin n =>
          (if u ≠ v ∧ v ≠ w ∧ u ≠ w then 1 else 0) +
          (if w = u then 1 else 0) + (if w = v then 1 else 0)) = n := by
        rw [finSum_congr hpt, finSum_const]
        omega
      rw [finSum_add, finSum_add, finSum_ite_eq u 1, finSum_ite_eq v 1] at hsum
      have hge2 : 2 ≤ n := by
        have hlt1 := u.isLt
        have hlt2 := v.isLt
        have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        omega
      omega
  have hmid : ∀ u : Fin n,
      finSum (fun v : Fin n => if u = v then 0 else n - 2) = (n - 1) * (n - 2) := by
    intro u
    have hpt : ∀ v : Fin n,
        (if u = v then 0 else n - 2) + (if v = u then n - 2 else 0) = n - 2 := by
      intro v
      by_cases hvu : v = u
      · subst hvu; simp
      · have huv : u ≠ v := fun h => hvu h.symm
        simp [huv, hvu]
    have hsum : finSum (fun v : Fin n =>
        (if u = v then 0 else n - 2) + (if v = u then n - 2 else 0)) = n * (n - 2) := by
      rw [finSum_congr hpt, finSum_const]
    rw [finSum_add, finSum_ite_eq u (n - 2)] at hsum
    have hn1 : 1 ≤ n := by have := u.isLt; omega
    have hmul : (n - 1) * (n - 2) + (n - 2) = n * (n - 2) := by
      have hsub : (n - 1) + 1 = n := by omega
      calc (n - 1) * (n - 2) + (n - 2)
          = (n - 1) * (n - 2) + 1 * (n - 2) := by rw [Nat.one_mul]
        _ = ((n - 1) + 1) * (n - 2) := by rw [← Nat.add_mul]
        _ = n * (n - 2) := by rw [hsub]
    omega
  rw [finSum_congr (fun u => finSum_congr (fun v => hinner u v))]
  rw [finSum_congr hmid, finSum_const]
  rw [Nat.mul_assoc]

end TuranFlag
