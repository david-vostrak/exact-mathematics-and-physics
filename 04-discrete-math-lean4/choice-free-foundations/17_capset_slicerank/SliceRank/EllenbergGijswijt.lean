-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import SliceRank.ZMod3
import SliceRank.FinSum
import SliceRank.LinearAlgebraF3
import SliceRank.TaoSliceRank

namespace SliceRank

/-- Constructive list sum in `F3`. -/
def listSum {α : Type} : List α → (α → F3) → F3
  | [], _ => F3.z0
  | x :: xs, f => f x + listSum xs f

theorem listSum_ext {α : Type} :
    ∀ (xs : List α) {f g : α → F3},
      (∀ x, x ∈ xs → f x = g x) → listSum xs f = listSum xs g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [listSum]
    rw [h x (List.Mem.head _), listSum_ext xs (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_zero {α : Type} :
    ∀ (xs : List α), listSum xs (fun _ => F3.z0) = F3.z0
  | [] => rfl
  | _ :: xs => by simp only [listSum, F3.zero_add]; exact listSum_zero xs

theorem listSum_add {α : Type} :
    ∀ (xs : List α) (f g : α → F3),
      listSum xs (fun x => f x + g x) = listSum xs f + listSum xs g
  | [], _, _ => rfl
  | x :: xs, f, g => by
    simp only [listSum]
    rw [listSum_add xs f g]
    rw [F3.add_assoc, ← F3.add_assoc (g x), F3.add_comm (g x), F3.add_assoc (listSum xs f), ← F3.add_assoc]

theorem listSum_mul_left {α : Type} :
    ∀ (xs : List α) (c : F3) (f : α → F3),
      listSum xs (fun x => c * f x) = c * listSum xs f
  | [], c, _ => (F3.mul_zero c).symm
  | x :: xs, c, f => by
    simp only [listSum]
    rw [listSum_mul_left xs c f, ← F3.left_distrib]

theorem listSum_mul_right {α : Type} :
    ∀ (xs : List α) (f : α → F3) (c : F3),
      listSum xs (fun x => f x * c) = listSum xs f * c
  | [], _, c => (F3.zero_mul c).symm
  | x :: xs, f, c => by
    simp only [listSum]
    rw [listSum_mul_right xs f c, ← F3.right_distrib]

theorem listSum_append {α : Type} :
    ∀ (xs ys : List α) (f : α → F3),
      listSum (xs ++ ys) f = listSum xs f + listSum ys f
  | [], ys, f => by simp only [List.nil_append, listSum, F3.zero_add]
  | x :: xs, ys, f => by
    simp only [List.cons_append, listSum]
    rw [listSum_append xs ys f, F3.add_assoc]

theorem listSum_flatMap {α β : Type} :
    ∀ (xs : List α) (g : α → List β) (f : β → F3),
      listSum (xs.flatMap g) f = listSum xs (fun x => listSum (g x) f)
  | [], _, _ => rfl
  | x :: xs, g, f => by
    simp only [List.flatMap_cons, listSum]
    rw [listSum_append, listSum_flatMap xs g f]

theorem listSum_comm {α β : Type} :
    ∀ (xs : List α) (ys : List β) (f : α → β → F3),
      listSum xs (fun x => listSum ys (fun y => f x y)) =
      listSum ys (fun y => listSum xs (fun x => f x y))
  | [], ys, _ => by simp only [listSum]; exact (listSum_zero ys).symm
  | x :: xs, ys, f => by
    simp only [listSum]
    rw [listSum_comm xs ys f, ← listSum_add ys (fun y => f x y)]

theorem listSum_eq_finSum {α : Type} :
    ∀ (xs : List α) (f : α → F3),
      listSum xs f = finSum (fun i : Fin xs.length => f xs[i])
  | [], _ => rfl
  | x :: xs, f => by
    simp only [listSum, List.length_cons, finSum]
    rw [listSum_eq_finSum xs f]
    rfl

/-- Duplicate-free list predicate (`Init`-only). -/
inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup.filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NoDup xs → NoDup (xs.filter p)
  | [], .nil => .nil
  | x :: xs, .cons hnot hnd => by
    simp only [List.filter_cons]
    cases hp : p x
    · exact hnd.filter p
    · apply NoDup.cons
      · intro hmem
        exact hnot (List.mem_filter.mp hmem).1
      · exact hnd.filter p

theorem listSum_indicator_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α} (_hnd : NoDup xs) (a : α) (val : F3),
      a ∈ xs →
      listSum xs (fun e => if a = e then val else F3.z0) = val
  | [], _, _, _, hmem => by cases hmem
  | x :: xs, .cons hnot hnd, a, val, hmem => by
    simp only [listSum]
    by_cases hax : a = x
    · subst hax
      rw [ite_of_true rfl]
      have hrest : listSum xs (fun e => if a = e then val else F3.z0) = F3.z0 := by
        rw [listSum_ext xs (g := fun _ => F3.z0)]
        · exact listSum_zero xs
        · intro e he
          have hne : a ≠ e := fun h => hnot (h ▸ he)
          rw [ite_of_false hne]
      rw [hrest, F3.add_zero]
    · rw [ite_of_false hax, F3.zero_add]
      cases hmem with
      | head => exact False.elim (hax rfl)
      | tail _ htail => exact listSum_indicator_nodup hnd a val htail

theorem listSum_group_by {α β : Type} [DecidableEq α]
    (keys : List α) (hnd : NoDup keys)
    (items : List β) (keyOf : β → α) (f : α → F3) (g : β → F3)
    (hcover : ∀ b, b ∈ items → keyOf b ∈ keys) :
    listSum keys (fun e => f e * listSum items (fun b => if keyOf b = e then g b else F3.z0)) =
    listSum items (fun b => f (keyOf b) * g b) := by
  calc
    listSum keys (fun e => f e * listSum items (fun b => if keyOf b = e then g b else F3.z0))
        = listSum keys (fun e => listSum items (fun b => f e * (if keyOf b = e then g b else F3.z0))) := by
          apply listSum_ext; intro e _
          rw [listSum_mul_left]
    _ = listSum items (fun b => listSum keys (fun e => f e * (if keyOf b = e then g b else F3.z0))) := by
          rw [listSum_comm]
    _ = listSum items (fun b => f (keyOf b) * g b) := by
          apply listSum_ext; intro b hb
          have h1 :
              listSum keys (fun e => f e * (if keyOf b = e then g b else F3.z0)) =
              listSum keys (fun e => if keyOf b = e then f (keyOf b) * g b else F3.z0) := by
            apply listSum_ext; intro e _
            by_cases h : keyOf b = e
            · subst h; rw [ite_of_true rfl, ite_of_true rfl]
            · rw [ite_of_false h, ite_of_false h, F3.mul_zero]
          rw [h1]
          exact listSum_indicator_nodup hnd (keyOf b) (f (keyOf b) * g b) (hcover b hb)

/-- Exponent vector in `{0, 1, 2}^n`. -/
inductive TriExp : Nat → Type
  | nil : TriExp 0
  | cons {n : Nat} : Fin 3 → TriExp n → TriExp (n + 1)
  deriving DecidableEq

namespace TriExp

def deg : {n : Nat} → TriExp n → Nat
  | 0, .nil => 0
  | _ + 1, .cons e rest => e.val + deg rest

def eval : {n : Nat} → TriExp n → (Fin n → F3) → F3
  | 0, .nil, _ => F3.z1
  | n + 1, .cons e rest, x =>
      F3.pow (x ⟨0, Nat.zero_lt_succ n⟩) e.val * eval rest (fun i : Fin n => x i.succ)

end TriExp

/-- Exhaustive duplicate-free list of all `3^n` exponent vectors in `{0, 1, 2}^n`. -/
def allTriExps : (n : Nat) → List (TriExp n)
  | 0 => [TriExp.nil]
  | n + 1 =>
      (allTriExps n).map (TriExp.cons ⟨0, by omega⟩) ++
      (allTriExps n).map (TriExp.cons ⟨1, by omega⟩) ++
      (allTriExps n).map (TriExp.cons ⟨2, by omega⟩)

theorem mem_allTriExps : ∀ {n : Nat} (e : TriExp n), e ∈ allTriExps n
  | 0, .nil => List.Mem.head _
  | n + 1, .cons ⟨0, _⟩ r => by
    simp only [allTriExps, List.mem_append, List.mem_map]
    left; left; exact ⟨r, mem_allTriExps r, rfl⟩
  | n + 1, .cons ⟨1, _⟩ r => by
    simp only [allTriExps, List.mem_append, List.mem_map]
    left; right; exact ⟨r, mem_allTriExps r, rfl⟩
  | n + 1, .cons ⟨2, _⟩ r => by
    simp only [allTriExps, List.mem_append, List.mem_map]
    right; exact ⟨r, mem_allTriExps r, rfl⟩
  | _ + 1, .cons ⟨k + 3, hk⟩ _ => by omega

theorem noDup_append {α : Type} :
    ∀ {xs ys : List α},
      NoDup xs → NoDup ys → (∀ x, x ∈ xs → x ∉ ys) → NoDup (xs ++ ys)
  | [], _, _, hy, _ => hy
  | x :: xs, ys, .cons hnot hnd, hy, hdisj => by
    simp only [List.cons_append]
    apply NoDup.cons
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnot h1
      · exact hdisj x (List.Mem.head _) h2
    · exact noDup_append hnd hy (fun z hz => hdisj z (List.Mem.tail _ hz))

theorem noDup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, NoDup xs → NoDup (xs.map f)
  | [], .nil => .nil
  | x :: xs, .cons hnot hnd => by
    simp only [List.map_cons]
    apply NoDup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hnot (hinj y x hfy ▸ hy)
    · exact noDup_map_inj f hinj hnd

theorem noDup_allTriExps : ∀ (n : Nat), NoDup (allTriExps n)
  | 0 => NoDup.cons (by intro h; cases h) NoDup.nil
  | n + 1 => by
    have ih := noDup_allTriExps n
    have h0 := noDup_map_inj (TriExp.cons ⟨0, by omega⟩) (fun _ _ h => by cases h; rfl) ih
    have h1 := noDup_map_inj (TriExp.cons ⟨1, by omega⟩) (fun _ _ h => by cases h; rfl) ih
    have h2 := noDup_map_inj (TriExp.cons ⟨2, by omega⟩) (fun _ _ h => by cases h; rfl) ih
    simp only [allTriExps]
    apply noDup_append
    · apply noDup_append h0 h1
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
      cases h
    · exact h2
    · intro x hx12 hx2
      rcases List.mem_map.mp hx2 with ⟨_, _, rfl⟩
      rcases List.mem_append.mp hx12 with hx0 | hx1
      · rcases List.mem_map.mp hx0 with ⟨_, _, h⟩; cases h
      · rcases List.mem_map.mp hx1 with ⟨_, _, h⟩; cases h

/-- Exponent vectors in `{0, 1, 2}^n` of total degree at most `d`. -/
def boundedTriExps (n d : Nat) : List (TriExp n) :=
  (allTriExps n).filter (fun e => decide (e.deg ≤ d))

/-- Exact constructive trinomial count `M(n, d) = #{e ∈ {0,1,2}^n : deg(e) ≤ d}`. -/
def monoCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, d =>
    match d with
    | 0 => monoCount n 0
    | 1 => monoCount n 1 + monoCount n 0
    | d' + 2 => monoCount n (d' + 2) + monoCount n (d' + 1) + monoCount n d'

theorem filter_map_length {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (xs : List α), (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [filter_map_length f p xs]

theorem decide_iff_eq {p q : Prop} [dp : Decidable p] [dq : Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue _ => rfl
    | isFalse hnq => exact False.elim (hnq (h.mp hp))
  | isFalse hnp =>
    cases dq with
    | isTrue hq => exact False.elim (hnp (h.mpr hq))
    | isFalse _ => rfl

theorem decide_false_of_not {p : Prop} [dp : Decidable p] (h : ¬ p) :
    decide p = false := by
  cases dp with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

theorem filter_false_nil {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x]
    exact filter_false_nil p xs h

theorem length_boundedTriExps (n : Nat) :
    ∀ (d : Nat), (boundedTriExps n d).length = monoCount n d := by
  induction n with
  | zero =>
    intro d
    rfl
  | succ n ih =>
    intro d
    cases d with
    | zero =>
      unfold boundedTriExps allTriExps monoCount
      rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
      rw [filter_map_length, filter_map_length, filter_map_length]
      rw [List.length_map, List.length_map, List.length_map]
      have h0 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨0, by omega⟩ r).deg ≤ 0)) =
          boundedTriExps n 0 := by
        unfold boundedTriExps
        congr 1; funext r
        exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
      have h1 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨1, by omega⟩ r).deg ≤ 0)) = [] := by
        apply filter_false_nil
        intro r
        exact decide_false_of_not (fun h => by simp only [TriExp.deg] at h; omega)
      have h2 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨2, by omega⟩ r).deg ≤ 0)) = [] := by
        apply filter_false_nil
        intro r
        exact decide_false_of_not (fun h => by simp only [TriExp.deg] at h; omega)
      rw [h0, h1, h2, ih 0, List.length_nil, Nat.add_zero]
    | succ d' =>
      cases d' with
      | zero =>
        unfold boundedTriExps allTriExps monoCount
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
        rw [filter_map_length, filter_map_length, filter_map_length]
        rw [List.length_map, List.length_map, List.length_map]
        have h0 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨0, by omega⟩ r).deg ≤ 1)) =
            boundedTriExps n 1 := by
          unfold boundedTriExps
          congr 1; funext r
          exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
        have h1 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨1, by omega⟩ r).deg ≤ 1)) =
            boundedTriExps n 0 := by
          unfold boundedTriExps
          congr 1; funext r
          exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
        have h2 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨2, by omega⟩ r).deg ≤ 1)) = [] := by
          apply filter_false_nil
          intro r
          exact decide_false_of_not (fun h => by simp only [TriExp.deg] at h; omega)
        rw [h0, h1, h2, ih 1, ih 0, List.length_nil, Nat.add_zero]
      | succ d'' =>
        unfold boundedTriExps allTriExps monoCount
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
        rw [filter_map_length, filter_map_length, filter_map_length]
        rw [List.length_map, List.length_map, List.length_map]
        have h0 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨0, by omega⟩ r).deg ≤ d'' + 2)) =
            boundedTriExps n (d'' + 2) := by
          unfold boundedTriExps
          congr 1; funext r
          exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
        have h1 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨1, by omega⟩ r).deg ≤ d'' + 2)) =
            boundedTriExps n (d'' + 1) := by
          unfold boundedTriExps
          congr 1; funext r
          exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
        have h2 : (allTriExps n).filter (fun r => decide ((TriExp.cons ⟨2, by omega⟩ r).deg ≤ d'' + 2)) =
            boundedTriExps n d'' := by
          unfold boundedTriExps
          congr 1; funext r
          exact decide_iff_eq ⟨fun h => by simp only [TriExp.deg] at h; omega, fun h => by simp only [TriExp.deg]; omega⟩
        rw [h0, h1, h2, ih (d'' + 2), ih (d'' + 1), ih d'']

/-- The Ellenberg–Gijswijt–Tao upper bound constant `egBound n = 3 * M(n, ⌊2n/3⌋)`. -/
def egBound (n : Nat) : Nat := 3 * monoCount n (2 * n / 3)

/-- Formal expansion terms of `P_n(x, y, z) = ∏_{l < n} (1 - (x_l + y_l + z_l)^2)` in `F_3`. -/
abbrev PolyTerm (n : Nat) := F3 × TriExp n × TriExp n × TriExp n

def stepExpand {n : Nat} (t : PolyTerm n) : List (PolyTerm (n + 1)) :=
  let (c, α, β, γ) := t
  [ (c * F3.z1, TriExp.cons ⟨0, by omega⟩ α, TriExp.cons ⟨0, by omega⟩ β, TriExp.cons ⟨0, by omega⟩ γ),
    (c * F3.z2, TriExp.cons ⟨2, by omega⟩ α, TriExp.cons ⟨0, by omega⟩ β, TriExp.cons ⟨0, by omega⟩ γ),
    (c * F3.z2, TriExp.cons ⟨0, by omega⟩ α, TriExp.cons ⟨2, by omega⟩ β, TriExp.cons ⟨0, by omega⟩ γ),
    (c * F3.z2, TriExp.cons ⟨0, by omega⟩ α, TriExp.cons ⟨0, by omega⟩ β, TriExp.cons ⟨2, by omega⟩ γ),
    (c * F3.z1, TriExp.cons ⟨1, by omega⟩ α, TriExp.cons ⟨1, by omega⟩ β, TriExp.cons ⟨0, by omega⟩ γ),
    (c * F3.z1, TriExp.cons ⟨1, by omega⟩ α, TriExp.cons ⟨0, by omega⟩ β, TriExp.cons ⟨1, by omega⟩ γ),
    (c * F3.z1, TriExp.cons ⟨0, by omega⟩ α, TriExp.cons ⟨1, by omega⟩ β, TriExp.cons ⟨1, by omega⟩ γ) ]

def allTerms : (n : Nat) → List (PolyTerm n)
  | 0 => [(F3.z1, TriExp.nil, TriExp.nil, TriExp.nil)]
  | n + 1 => (allTerms n).flatMap stepExpand

theorem allTerms_deg_le :
    ∀ {n : Nat} {t : PolyTerm n},
      t ∈ allTerms n → t.2.1.deg + t.2.2.1.deg + t.2.2.2.deg ≤ 2 * n
  | 0, t, ht => by
    simp only [allTerms, List.mem_singleton] at ht
    subst ht
    simp [TriExp.deg]
  | n + 1, t, ht => by
    simp only [allTerms, List.mem_flatMap] at ht
    rcases ht with ⟨s, hs, hstep⟩
    have ih := allTerms_deg_le hs
    rcases s with ⟨c, α, β, γ⟩
    simp only [stepExpand, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [TriExp.deg] at ih ⊢; omega

/-- The Ellenberg–Gijswijt–Tao polynomial `P_n(x, y, z) = ∏_{l < n} (1 - (x_l + y_l + z_l)^2)`. -/
def egPoly (n : Nat) (x y z : Fin n → F3) : F3 :=
  finProd (fun l : Fin n => F3.z1 - (x l + y l + z l) * (x l + y l + z l))

def evalTerm {n : Nat} (x y z : Fin n → F3) (t : PolyTerm n) : F3 :=
  t.1 * t.2.1.eval x * t.2.2.1.eval y * t.2.2.2.eval z

theorem egPoly_eq_listSum_allTerms :
    ∀ (n : Nat) (x y z : Fin n → F3),
      egPoly n x y z = listSum (allTerms n) (evalTerm x y z)
  | 0, x, y, z => by
    simp [egPoly, finProd, allTerms, listSum, evalTerm, TriExp.eval, F3.mul_one, F3.add_zero]
  | n + 1, x, y, z => by
    let x0 := x ⟨0, Nat.zero_lt_succ n⟩
    let y0 := y ⟨0, Nat.zero_lt_succ n⟩
    let w0 := z ⟨0, Nat.zero_lt_succ n⟩
    let xr : Fin n → F3 := fun i => x i.succ
    let yr : Fin n → F3 := fun i => y i.succ
    let zr : Fin n → F3 := fun i => z i.succ
    change (F3.z1 - (x0 + y0 + w0) * (x0 + y0 + w0)) * egPoly n xr yr zr = _
    rw [egPoly_eq_listSum_allTerms n xr yr zr]
    simp only [allTerms]
    rw [listSum_flatMap, ← listSum_mul_left]
    apply listSum_ext
    intro t _
    rcases t with ⟨c, α, β, γ⟩
    have hcoeff : ∀ (k : F3) (e1 e2 e3 : Fin 3),
        evalTerm x y z (c * k, TriExp.cons e1 α, TriExp.cons e2 β, TriExp.cons e3 γ) =
        (k * F3.pow x0 e1.val * F3.pow y0 e2.val * F3.pow w0 e3.val) *
        evalTerm xr yr zr (c, α, β, γ) := by
      intro k e1 e2 e3
      simp only [evalTerm, TriExp.eval, x0, y0, w0, xr, yr, zr]
      have hrearr : ∀ a0 a1 b1 b2 c1 c2 d1 d2 : F3,
          a0 * a1 * (b1 * b2) * (c1 * c2) * (d1 * d2) =
          a1 * b1 * c1 * d1 * (a0 * b2 * c2 * d2) := by
        intro a0 a1 b1 b2 c1 c2 d1 d2
        have swap4 : ∀ p q r s : F3, p * q * (r * s) = p * r * (q * s) := by
          intro p q r s
          rw [F3.mul_assoc p q, ← F3.mul_assoc q r, F3.mul_comm q r, F3.mul_assoc r q, ← F3.mul_assoc]
        calc
          a0 * a1 * (b1 * b2) * (c1 * c2) * (d1 * d2)
              = (a1 * a0) * (b1 * b2) * (c1 * c2) * (d1 * d2) := by rw [F3.mul_comm a0 a1]
          _ = (a1 * b1) * (a0 * b2) * (c1 * c2) * (d1 * d2) := by rw [swap4 a1 a0 b1 b2]
          _ = (a1 * b1 * c1) * (a0 * b2 * c2) * (d1 * d2) := by rw [swap4 (a1 * b1) (a0 * b2) c1 c2]
          _ = (a1 * b1 * c1 * d1) * (a0 * b2 * c2 * d2) := by rw [swap4 (a1 * b1 * c1) (a0 * b2 * c2) d1 d2]
      exact hrearr _ _ _ _ _ _ _ _
    simp only [stepExpand, listSum, F3.add_zero]
    rw [hcoeff, hcoeff, hcoeff, hcoeff, hcoeff, hcoeff, hcoeff]
    rw [← F3.right_distrib, ← F3.right_distrib, ← F3.right_distrib,
        ← F3.right_distrib, ← F3.right_distrib, ← F3.right_distrib]
    rw [F3.one_sub_sum_sq_expand x0 y0 w0]
    -- Associate the 7-term sum identically
    rw [F3.add_assoc, F3.add_assoc, F3.add_assoc, F3.add_assoc, F3.add_assoc]

/-- Partition a list sum into three disjoint predicates covering all elements. -/
theorem listSum_partition3 {α : Type} (p1 p2 : α → Bool) :
    ∀ (xs : List α) (f : α → F3),
      listSum xs f =
        listSum (xs.filter p1) f +
        listSum (xs.filter (fun x => !p1 x && p2 x)) f +
        listSum (xs.filter (fun x => !p1 x && !p2 x)) f
  | [], _ => rfl
  | x :: xs, f => by
    have ih := listSum_partition3 p1 p2 xs f
    cases h1 : p1 x <;> cases h2 : p2 x
    · simp only [List.filter_cons, h1, h2, Bool.not_false, Bool.true_and,
                 Bool.false_eq_true, ite_false, ite_true, listSum]
      rw [ih, F3.add_comm (f x), F3.add_assoc, F3.add_comm _ (f x)]
    · simp only [List.filter_cons, h1, h2, Bool.not_false, Bool.not_true, Bool.true_and,
                 Bool.and_false, Bool.false_eq_true, ite_false, ite_true, listSum]
      rw [ih, F3.add_comm (f x), F3.add_assoc, F3.add_comm _ (f x), ← F3.add_assoc,
          F3.add_assoc (listSum (xs.filter p1) f), F3.add_comm _ (f x)]
    · simp only [List.filter_cons, h1, h2, Bool.not_true, Bool.false_and,
                 Bool.false_eq_true, ite_false, ite_true, listSum]
      rw [ih, ← F3.add_assoc, ← F3.add_assoc]
    · simp only [List.filter_cons, h1, h2, Bool.not_true, Bool.false_and,
                 Bool.false_eq_true, ite_false, ite_true, listSum]
      rw [ih, ← F3.add_assoc, ← F3.add_assoc]

/-- Formal definition of a cap set `A : Fin m → (Fin n → F3)` in `F_3^n`:
    distinct points with no 3-term arithmetic progression (`A i + A j + A k = 0 → i = j = k`). -/
def IsCapSet (n m : Nat) (A : Fin m → Fin n → F3) : Prop :=
  (∀ i j : Fin m, A i = A j → i = j) ∧
  (∀ i j k : Fin m, (∀ l : Fin n, A i l + A j l + A k l = F3.z0) → i = j ∧ j = k)

/-- Equivalence with the distinct-triple cap-set formulation:
    no 3 pairwise distinct points sum to 0 in `F_3^n`. -/
theorem isCapSet_of_no_distinct_line {n m : Nat} {A : Fin m → Fin n → F3}
    (hinj : ∀ i j : Fin m, A i = A j → i = j)
    (hnoline : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      ¬ (∀ l : Fin n, A i l + A j l + A k l = F3.z0)) :
    IsCapSet n m A := by
  refine ⟨hinj, ?_⟩
  intro i j k hsum
  have htwo_eq : ∀ a b : F3, a + a + b = F3.z0 → a = b := by
    intro a b h; cases a <;> cases b <;> cases h <;> rfl
  by_cases hij : i = j
  · subst hij
    have heq : A i = A k := funext (fun l => htwo_eq (A i l) (A k l) (hsum l))
    exact ⟨rfl, hinj i k heq⟩
  · by_cases hik : i = k
    · subst hik
      have heq : A i = A j := funext (fun l => htwo_eq (A i l) (A j l) (by
        have hl := hsum l
        rw [F3.add_assoc, F3.add_comm (A j l), ← F3.add_assoc] at hl
        exact hl))
      exact False.elim (hij (hinj i j heq))
    · by_cases hjk : j = k
      · subst hjk
        have heq : A j = A i := funext (fun l => htwo_eq (A j l) (A i l) (by
          have hl := hsum l
          rw [F3.add_comm (A i l), F3.add_assoc, F3.add_comm (A i l), ← F3.add_assoc] at hl
          exact hl))
        exact False.elim (hij (hinj j i heq).symm)
      · exact False.elim (hnoline i j k hij hik hjk hsum)

/-- On any cap set `A`, the polynomial `egPoly n (A i) (A j) (A k)` equals `diagTensor m i j k`. -/
theorem egPoly_on_capSet {n m : Nat} {A : Fin m → Fin n → F3}
    (hcap : IsCapSet n m A) (i j k : Fin m) :
    egPoly n (A i) (A j) (A k) = diagTensor m i j k := by
  unfold egPoly diagTensor
  by_cases hdiag : i = j ∧ j = k
  · rcases hdiag with ⟨rfl, rfl⟩
    rw [ite_of_true ⟨rfl, rfl⟩]
    apply finProd_one
    intro l
    rw [F3.add_three_self]
    rfl
  · rw [ite_of_false hdiag]
    -- Since ¬ (i = j ∧ j = k), `A i + A j + A k ≠ 0`, so some coordinate is nonzero!
    have hnotzero : ¬ (∀ l : Fin n, A i l + A j l + A k l = F3.z0) :=
      fun hall => hdiag (hcap.2 i j k hall)
    -- Constructively find the nonzero coordinate using `findNonzero`!
    let s : Fin n → F3 := fun l => A i l + A j l + A k l
    cases hfind : findNonzero s with
    | none =>
      exact False.elim (hnotzero (findNonzero_none hfind))
    | some l =>
      have hl : s l ≠ F3.z0 := findNonzero_some hfind
      apply finProd_eq_zero_of_exists
      exact ⟨l, F3.one_sub_sq_ne_zero hl⟩

/-- **THE ELLENBERG–GIJSWIJT–TAO CAP SET THEOREM (100% Choice-Free, Init-Only Lean 4):**
    For EVERY dimension `n : Nat` and EVERY cap set `A` of size `m` in `F_3^n`,
    `m ≤ 3 * M(n, ⌊2n/3⌋)`. -/
theorem ellenberg_gijswijt_cap_bound {n m : Nat} (A : Fin m → Fin n → F3)
    (hcap : IsCapSet n m A) :
    m ≤ egBound n := by
  let D : Nat := 2 * n / 3
  let E : List (TriExp n) := boundedTriExps n D
  have hndE : NoDup E := (noDup_allTriExps n).filter _
  have hlenE : E.length = monoCount n D := length_boundedTriExps n D
  let p1 : PolyTerm n → Bool := fun t => decide (t.2.1.deg ≤ D)
  let p2 : PolyTerm n → Bool := fun t => decide (t.2.2.1.deg ≤ D)
  let T1 := (allTerms n).filter p1
  let T2 := (allTerms n).filter (fun t => !p1 t && p2 t)
  let T3 := (allTerms n).filter (fun t => !p1 t && !p2 t)
  -- Define the three slice-rank families indexed by `Fin E.length`!
  let f : Fin E.length → Fin m → F3 := fun idx i => E[idx].eval (A i)
  let g : Fin E.length → Fin m → Fin m → F3 := fun idx j k =>
    listSum T1 (fun t => if t.2.1 = E[idx] then t.1 * t.2.2.1.eval (A j) * t.2.2.2.eval (A k) else F3.z0)
  let u : Fin E.length → Fin m → F3 := fun idx j => E[idx].eval (A j)
  let v : Fin E.length → Fin m → Fin m → F3 := fun idx i k =>
    listSum T2 (fun t => if t.2.2.1 = E[idx] then t.1 * t.2.1.eval (A i) * t.2.2.2.eval (A k) else F3.z0)
  let p : Fin E.length → Fin m → F3 := fun idx k => E[idx].eval (A k)
  let q : Fin E.length → Fin m → Fin m → F3 := fun idx i j =>
    listSum T3 (fun t => if t.2.2.2 = E[idx] then t.1 * t.2.1.eval (A i) * t.2.2.1.eval (A j) else F3.z0)
  -- Prove that `diagTensor m i j k` equals this slice-rank decomposition!
  have hdecomp : ∀ i j k : Fin m,
      diagTensor m i j k =
        finSum (fun idx : Fin E.length => f idx i * g idx j k) +
        finSum (fun idx : Fin E.length => u idx j * v idx i k) +
        finSum (fun idx : Fin E.length => p idx k * q idx i j) := by
    intro i j k
    rw [← egPoly_on_capSet hcap i j k, egPoly_eq_listSum_allTerms]
    rw [listSum_partition3 p1 p2 (allTerms n) (evalTerm (A i) (A j) (A k))]
    -- Match each of the 3 parts using `listSum_group_by` and `listSum_eq_finSum`!
    have hPart1 :
        listSum T1 (evalTerm (A i) (A j) (A k)) =
        finSum (fun idx : Fin E.length => f idx i * g idx j k) := by
      rw [← listSum_eq_finSum E (fun e => e.eval (A i) *
        listSum T1 (fun t => if t.2.1 = e then t.1 * t.2.2.1.eval (A j) * t.2.2.2.eval (A k) else F3.z0))]
      rw [listSum_group_by E hndE T1 (fun t => t.2.1) (fun e => e.eval (A i))
        (fun t => t.1 * t.2.2.1.eval (A j) * t.2.2.2.eval (A k))]
      · apply listSum_ext; intro t _
        simp only [evalTerm]
        generalize t.1 = a; generalize t.2.1.eval (A i) = b
        generalize t.2.2.1.eval (A j) = c; generalize t.2.2.2.eval (A k) = d
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
      · intro t ht
        have hp1 : p1 t = true := (List.mem_filter.mp ht).2
        have hdeg : t.2.1.deg ≤ D := of_decide_eq_true hp1
        exact List.mem_filter.mpr ⟨mem_allTriExps t.2.1, decide_eq_true hdeg⟩
    have hPart2 :
        listSum T2 (evalTerm (A i) (A j) (A k)) =
        finSum (fun idx : Fin E.length => u idx j * v idx i k) := by
      rw [← listSum_eq_finSum E (fun e => e.eval (A j) *
        listSum T2 (fun t => if t.2.2.1 = e then t.1 * t.2.1.eval (A i) * t.2.2.2.eval (A k) else F3.z0))]
      rw [listSum_group_by E hndE T2 (fun t => t.2.2.1) (fun e => e.eval (A j))
        (fun t => t.1 * t.2.1.eval (A i) * t.2.2.2.eval (A k))]
      · apply listSum_ext; intro t _
        simp only [evalTerm]
        generalize t.1 = a; generalize t.2.1.eval (A i) = b
        generalize t.2.2.1.eval (A j) = c; generalize t.2.2.2.eval (A k) = d
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
      · intro t ht
        have hp : (!p1 t && p2 t) = true := (List.mem_filter.mp ht).2
        have hp2 : p2 t = true := (Bool.and_eq_true _ _).mp hp |>.2
        have hdeg : t.2.2.1.deg ≤ D := of_decide_eq_true hp2
        exact List.mem_filter.mpr ⟨mem_allTriExps t.2.2.1, decide_eq_true hdeg⟩
    have hPart3 :
        listSum T3 (evalTerm (A i) (A j) (A k)) =
        finSum (fun idx : Fin E.length => p idx k * q idx i j) := by
      rw [← listSum_eq_finSum E (fun e => e.eval (A k) *
        listSum T3 (fun t => if t.2.2.2 = e then t.1 * t.2.1.eval (A i) * t.2.2.1.eval (A j) else F3.z0))]
      rw [listSum_group_by E hndE T3 (fun t => t.2.2.2) (fun e => e.eval (A k))
        (fun t => t.1 * t.2.1.eval (A i) * t.2.2.1.eval (A j))]
      · apply listSum_ext; intro t _
        simp only [evalTerm]
        generalize t.1 = a; generalize t.2.1.eval (A i) = b
        generalize t.2.2.1.eval (A j) = c; generalize t.2.2.2.eval (A k) = d
        cases a <;> cases b <;> cases c <;> cases d <;> rfl
      · intro t ht
        have hmem := (List.mem_filter.mp ht).1
        have hp : (!p1 t && !p2 t) = true := (List.mem_filter.mp ht).2
        have h1f : p1 t = false := Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hp).1
        have h2f : p2 t = false := Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hp).2
        have hd1 : ¬ (t.2.1.deg ≤ D) := of_decide_eq_false h1f
        have hd2 : ¬ (t.2.2.1.deg ≤ D) := of_decide_eq_false h2f
        have hsum : t.2.1.deg + t.2.2.1.deg + t.2.2.2.deg ≤ 2 * n := allTerms_deg_le hmem
        -- Pigeonhole principle: since deg α > ⌊2n/3⌋ and deg β > ⌊2n/3⌋, deg γ ≤ ⌊2n/3⌋!
        have hdeg3 : t.2.2.2.deg ≤ D := by omega
        exact List.mem_filter.mpr ⟨mem_allTriExps t.2.2.2, decide_eq_true hdeg3⟩
    rw [hPart1, hPart2, hPart3]
  -- Apply Tao's Slice-Rank Lemma!
  have hbound := tao_slice_rank_diag_bound m E.length E.length E.length f g u v p q hdecomp
  unfold egBound
  dsimp only [D] at hlenE
  omega

/-- Concrete kernel-verified Ellenberg–Gijswijt–Tao upper bounds `3 * M(n, ⌊2n/3⌋)` for `n = 1..12`. -/
theorem egBound_n1 : egBound 1 = 3 := rfl
theorem egBound_n2 : egBound 2 = 9 := rfl
theorem egBound_n3 : egBound 3 = 30 := rfl
theorem egBound_n4 : egBound 4 = 45 := rfl
theorem egBound_n5 : egBound 5 = 153 := rfl
theorem egBound_n6 : egBound 6 = 504 := rfl
theorem egBound_n7 : egBound 7 = 822 := rfl
theorem egBound_n8 : egBound 8 = 2781 := rfl
theorem egBound_n9 : egBound 9 = 9183 := rfl
theorem egBound_n10 : egBound 10 = 15579 := rfl
theorem egBound_n11 : egBound 11 = 52407 := rfl
theorem egBound_n12 : egBound 12 = 173160 := rfl

end SliceRank
