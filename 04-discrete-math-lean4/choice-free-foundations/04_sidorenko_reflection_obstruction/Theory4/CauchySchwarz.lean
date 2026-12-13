-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Theory4/CauchySchwarz.lean
  Constructive finite-sum Cauchy-Schwarz over Int/Nat and the exact finite-graph
  Homomorphism Cauchy-Schwarz Soundness Theorem for reflection cuts:
    hom(H_1, G)^2 <= hom(H[S], G) * hom(H, G).
  100% Choice-Free Lean 4 (zero Mathlib, zero Classical.choice, zero sorry).
-/
import Theory4.Basic

namespace Theory4

/-- Sum of a list of integers. -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

/-- Sum of squares of a list of integers. -/
def listSumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSqInt xs

/-- Sum of squared differences `(y - x)^2` over `x ∈ xs`. -/
def listSumDiffSq (y : Int) : List Int → Int
  | [] => 0
  | x :: xs => (y - x) * (y - x) + listSumDiffSq y xs

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem listSumDiffSq_nonneg (y : Int) (xs : List Int) : 0 ≤ listSumDiffSq y xs := by
  induction xs with
  | nil => simp [listSumDiffSq]
  | cons x rest ih =>
    unfold listSumDiffSq
    have hsq : 0 ≤ (y - x) * (y - x) := int_sq_nonneg (y - x)
    omega

theorem listSumDiffSq_eq (y : Int) (xs : List Int) :
    listSumDiffSq y xs = (xs.length : Int) * (y * y) - 2 * y * listSumInt xs + listSumSqInt xs := by
  induction xs with
  | nil => simp [listSumDiffSq, listSumInt, listSumSqInt]
  | cons x rest ih =>
    simp only [listSumDiffSq, listSumInt, listSumSqInt, List.length_cons, Int.natCast_succ]
    rw [ih]
    have h1 : (y - x) * (y - x) = y * y - 2 * y * x + x * x := by
      have a : (y - x) * (y - x) = y * (y - x) - x * (y - x) := Int.sub_mul y x (y - x)
      have b : y * (y - x) = y * y - y * x := Int.mul_sub y y x
      have c : x * (y - x) = x * y - x * x := Int.mul_sub x y x
      have d : x * y = y * x := Int.mul_comm x y
      have e : 2 * y * x = y * x + y * x := by
        have e1 : (2 : Int) * y = y + y := by omega
        rw [e1, Int.add_mul]
      omega
    have h2 : ((rest.length : Int) + 1) * (y * y) = (rest.length : Int) * (y * y) + y * y := by
      rw [Int.add_mul, Int.one_mul]
    have h3 : 2 * y * (x + listSumInt rest) = 2 * y * x + 2 * y * listSumInt rest := by
      rw [Int.mul_add]
    omega

/-- Constructive Finite-Sum Cauchy-Schwarz Inequality over `Int`:
    `(∑ xs)^2 ≤ xs.length * (∑ x^2)`. -/
theorem int_cauchy_schwarz (xs : List Int) :
    listSumInt xs * listSumInt xs ≤ (xs.length : Int) * listSumSqInt xs := by
  induction xs with
  | nil => simp [listSumInt, listSumSqInt]
  | cons y rest ih =>
    simp only [listSumInt, listSumSqInt, List.length_cons, Int.natCast_succ]
    have hdiff := listSumDiffSq_nonneg y rest
    rw [listSumDiffSq_eq] at hdiff
    have h1 : (y + listSumInt rest) * (y + listSumInt rest) =
        y * y + 2 * y * listSumInt rest + listSumInt rest * listSumInt rest := by
      have a := Int.add_mul y (listSumInt rest) (y + listSumInt rest)
      have b := Int.mul_add y y (listSumInt rest)
      have c := Int.mul_add (listSumInt rest) y (listSumInt rest)
      have d := Int.mul_comm (listSumInt rest) y
      have e : 2 * y * listSumInt rest = y * listSumInt rest + y * listSumInt rest := by
        have e1 : (2 : Int) * y = y + y := by omega
        rw [e1, Int.add_mul]
      omega
    have h2 : ((rest.length : Int) + 1) * (y * y + listSumSqInt rest) =
        (rest.length : Int) * (y * y) + (rest.length : Int) * listSumSqInt rest +
        y * y + listSumSqInt rest := by
      have a := Int.add_mul (rest.length : Int) 1 (y * y + listSumSqInt rest)
      have b := Int.mul_add (rest.length : Int) (y * y) (listSumSqInt rest)
      have c := Int.one_mul (y * y + listSumSqInt rest)
      omega
    omega

/-- Natural-number list sums for homomorphism counting. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

def listSumSqNat : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + listSumSqNat xs

theorem listSumInt_map_ofNat (xs : List Nat) :
    listSumInt (xs.map Int.ofNat) = Int.ofNat (listSumNat xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, listSumInt, listSumNat, ih]
    rfl

theorem listSumSqInt_map_ofNat (xs : List Nat) :
    listSumSqInt (xs.map Int.ofNat) = Int.ofNat (listSumSqNat xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, listSumSqInt, listSumSqNat, ih]
    rfl

theorem nat_cauchy_schwarz (xs : List Nat) :
    listSumNat xs * listSumNat xs ≤ xs.length * listSumSqNat xs := by
  have h := int_cauchy_schwarz (xs.map Int.ofNat)
  rw [listSumInt_map_ofNat, listSumSqInt_map_ofNat, List.length_map] at h
  have h1 : Int.ofNat (listSumNat xs * listSumNat xs) ≤
      Int.ofNat (xs.length * listSumSqNat xs) := h
  exact Int.ofNat_le.mp h1

/-! ### Exact Homomorphism Counting for Finite Graphs -/

/-- All length-`k` tuples over `Fin m`. -/
def allTuples (k m : Nat) : List (List (Fin m)) :=
  match k with
  | 0 => [[]]
  | k' + 1 => (List.finRange m).flatMap (fun c => (allTuples k' m).map (fun t => c :: t))

theorem mem_allTuples {k m : Nat} (t : List (Fin m)) :
    t ∈ allTuples k m ↔ t.length = k := by
  induction k generalizing t with
  | zero =>
    cases t with
    | nil => exact ⟨fun _ => rfl, fun _ => List.mem_cons_self ..⟩
    | cons _ _ =>
      constructor
      · intro h; cases h with | tail _ ht => cases ht
      · intro h; exact Nat.noConfusion h
  | succ k' ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨c, _, t', ht', rfl⟩
      exact congrArg Nat.succ ((ih t').mp ht')
    · intro hlen
      cases t with
      | nil => exact Nat.noConfusion hlen
      | cons c t' =>
        have hlen' : t'.length = k' := Nat.succ.inj hlen
        exact ⟨c, List.mem_finRange c, t', (ih t').mpr hlen', rfl⟩

theorem nodup_allTuples (k m : Nat) : (allTuples k m).Nodup := by
  induction k with
  | zero => simp [allTuples]
  | succ k' ih =>
    simp only [allTuples]
    have hrec : ∀ (cs : List (Fin m)), cs.Nodup →
        (cs.flatMap (fun c => (allTuples k' m).map (fun t => c :: t))).Nodup := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c rest ihc =>
        rw [List.nodup_cons] at hcs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, ihc hcs.2, ?_⟩
        · have hmap : ∀ (ts : List (List (Fin m))), ts.Nodup → (ts.map (fun t => c :: t)).Nodup := by
            intro ts hts
            induction ts with
            | nil => simp
            | cons a b ihb =>
              simp only [List.map_cons]
              rw [List.nodup_cons] at hts ⊢
              refine ⟨?_, ihb hts.2⟩
              intro hm
              rw [List.mem_map] at hm
              obtain ⟨x, hx, heq⟩ := hm
              injection heq with _ hxt
              exact hts.1 (hxt ▸ hx)
          exact hmap _ ih
        · intro x hx y hy heq
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          obtain ⟨t1, _, rfl⟩ := hx
          obtain ⟨c2, hc2, hy2⟩ := hy
          rw [List.mem_map] at hy2
          obtain ⟨t2, _, rfl⟩ := hy2
          injection heq with hce _
          exact hcs.1 (hce ▸ hc2)
    exact hrec (List.finRange m) (List.nodup_finRange m)

/-- Lookup index of `x` in a list (returns `0` if absent). -/
def idxOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: t => if x = a then 0 else 1 + idxOf x t

theorem idxOf_lt_length {α : Type} [DecidableEq α] {x : α} {l : List α} (h : x ∈ l) :
    idxOf x l < l.length := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [idxOf, List.length_cons]
    split
    · omega
    · rename_i hne
      cases h with
      | head => exact absurd rfl hne
      | tail _ ht => have := ih ht; omega

theorem idxOf_getElem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Nat) (hi : i < l.length) : idxOf l[i] l = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [idxOf]
    | succ i' =>
      simp only [List.getElem_cons_succ, idxOf]
      have hne : t[i']'(by simp at hi; omega) ≠ a := by
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem _)
      simp only [hne, ite_false]
      rw [ih hnd.2 i' (by simp at hi; omega)]
      omega

/-- Evaluate a tuple `t` representing an assignment on `verts : List (Fin n)`. -/
def evalTuple {n m : Nat} (d0 : Fin m) (verts : List (Fin n)) (t : List (Fin m))
    (v : Fin n) : Fin m :=
  t.getD (idxOf v verts) d0

private theorem getD_eq_getElem_lt {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by simp at hi; omega)

theorem evalTuple_map_eq {n m : Nat} (d0 : Fin m) (verts : List (Fin n))
    (hnd : verts.Nodup) (f : Fin n → Fin m) {v : Fin n} (hv : v ∈ verts) :
    evalTuple d0 verts (verts.map f) v = f v := by
  unfold evalTuple
  have hi : idxOf v verts < verts.length := idxOf_lt_length hv
  have hi_map : idxOf v verts < (verts.map f).length := by simpa using hi
  rw [getD_eq_getElem_lt _ _ _ hi_map]
  simp only [List.getElem_map]
  have hget : verts[idxOf v verts]'hi = v := by
    induction verts with
    | nil => cases hv
    | cons a t ih =>
      simp only [idxOf]
      split
      · rename_i heq; simp [heq]
      · rename_i hne
        cases hv with
        | head => exact absurd rfl hne
        | tail _ ht =>
          rw [List.nodup_cons] at hnd
          have h1 := ih hnd.2 ht (idxOf_lt_length ht) (by simpa using idxOf_lt_length ht)
          have hidx : 1 + idxOf v t = idxOf v t + 1 := Nat.add_comm 1 _
          simp only [hidx, List.getElem_cons_succ]
          exact h1
  rw [hget]

theorem map_evalTuple_eq {n m : Nat} (d0 : Fin m) (verts : List (Fin n))
    (hnd : verts.Nodup) (t : List (Fin m)) (hlen : t.length = verts.length) :
    verts.map (evalTuple d0 verts t) = t := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_map, evalTuple]
    have hi_v : i < verts.length := by simpa using h1
    rw [idxOf_getElem hnd i hi_v]
    rw [getD_eq_getElem_lt _ _ _ h2]

/-- Check whether `f : Fin n → Fin m` is a homomorphism on the induced subgraph `H[P]`. -/
def isHomOn {n m : Nat} (H : FinGraph n) (G : FinGraph m) (P : Fin n → Bool)
    (f : Fin n → Fin m) : Bool :=
  (List.finRange n).all (fun u =>
    if P u then
      (List.finRange n).all (fun v =>
        if P v && H.adj u v then G.adj (f u) (f v) else true)
    else true)

theorem isHomOn_iff {n m : Nat} (H : FinGraph n) (G : FinGraph m) (P : Fin n → Bool)
    (f : Fin n → Fin m) :
    isHomOn H G P f = true ↔
      ∀ u v : Fin n, P u = true → P v = true → H.adj u v = true → G.adj (f u) (f v) = true := by
  unfold isHomOn
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v hPu hPv hadj
    have hu := h u
    simp only [hPu, ite_true, List.all_eq_true, List.mem_finRange, true_implies] at hu
    have hv := hu v
    simp only [hPv, hadj, Bool.and_self, ite_true] at hv
    exact hv
  · intro h u
    cases hPu : P u
    · simp
    · simp only [ite_true, List.all_eq_true, List.mem_finRange, true_implies]
      intro v
      cases hPv : P v
      · simp
      · cases hadj : H.adj u v
        · simp
        · simp [h u v hPu hPv hadj]

/-- Exact homomorphism count from induced subgraph `H[P]` to `G`. -/
def homCountOn {n m : Nat} (H : FinGraph n) (G : FinGraph m) (P : Fin n → Bool) : Nat :=
  let verts := (List.finRange n).filter P
  match m, G with
  | 0, _ => if verts.isEmpty then 1 else 0
  | m' + 1, G =>
    let d0 : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
    ((allTuples verts.length (m' + 1)).filter
      (fun t => isHomOn H G P (evalTuple d0 verts t))).length

/-- Exact total homomorphism count `hom(H, G)`. -/
def homCount {n m : Nat} (H : FinGraph n) (G : FinGraph m) : Nat :=
  homCountOn H G (fun _ => true)

/-- Auxiliary: constructive bijective counting lemma between two Nodup lists. -/
private theorem length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (toB : α → β) (toA : β → α)
    (hmemB : ∀ a, a ∈ l1 → toB a ∈ l2)
    (hmemA : ∀ b, b ∈ l2 → toA b ∈ l1)
    (hleft : ∀ a, a ∈ l1 → toA (toB a) = a)
    (hright : ∀ b, b ∈ l2 → toB (toA b) = b) :
    l1.length = l2.length := by
  have hle : ∀ {γ δ : Type} [DecidableEq δ] (xs : List γ) (ys : List δ), xs.Nodup →
      (f : γ → δ) → (g : δ → γ) →
      (∀ x, x ∈ xs → f x ∈ ys) → (∀ x, x ∈ xs → g (f x) = x) →
      xs.length ≤ ys.length := by
    intro γ δ _ xs ys hnd f g hm hg
    have hmap_nd : (xs.map f).Nodup := by
      have aux : ∀ (l : List γ), l.Nodup → (∀ x, x ∈ l → g (f x) = x) → (l.map f).Nodup := by
        intro l hl hgl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons]
          rw [List.nodup_cons] at hl ⊢
          refine ⟨?_, ih hl.2 (fun x hx => hgl x (List.mem_cons_of_mem a hx))⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨b, hb, hfb⟩ := hmem
          have hga := hgl a (List.mem_cons_self ..)
          have hgb := hgl b (List.mem_cons_of_mem a hb)
          have : b = a := by rw [← hgb, hfb, hga]
          exact hl.1 (this ▸ hb)
      exact aux xs hnd hg
    have hlen_m : (xs.map f).length = xs.length := List.length_map ..
    rw [← hlen_m]
    apply nodup_sublist_length_le _ _ hmap_nd
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hm x hx
  exact Nat.le_antisymm (hle l1 l2 hnd1 toB toA hmemB hleft) (hle l2 l1 hnd2 toA toB hmemA hright)

private theorem length_flatMap_eq_listSumNat {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = listSumNat (xs.map (fun x => (f x).length)) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, listSumNat, ih]

private theorem nodup_flatMap_pair {α β : Type} (xs : List α) (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x, (f x).Nodup) :
    (xs.flatMap (fun x => (f x).map (fun y => (x, y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hxs
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hxs.2, ?_⟩
    · have hmap : ∀ (ys : List β), ys.Nodup → (ys.map (fun y => (a, y))).Nodup := by
        intro ys hys
        induction ys with
        | nil => simp
        | cons y r ihr =>
          simp only [List.map_cons]
          rw [List.nodup_cons] at hys ⊢
          refine ⟨?_, ihr hys.2⟩
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨z, hz, heq⟩ := hm
          injection heq with _ hyz
          exact hys.1 (hyz ▸ hz)
      exact hmap _ (hf a)
    · intro p hp q hq heq
      rw [List.mem_map] at hp
      rw [List.mem_flatMap] at hq
      obtain ⟨y1, _, rfl⟩ := hp
      obtain ⟨b, hb, hq2⟩ := hq
      rw [List.mem_map] at hq2
      obtain ⟨y2, _, rfl⟩ := hq2
      injection heq with hab _
      exact hxs.1 (hab ▸ hb)

private theorem nodup_product_pair {α : Type} (xs : List α) (hxs : xs.Nodup) :
    (xs.flatMap (fun x => xs.map (fun y => (x, y)))).Nodup :=
  nodup_flatMap_pair xs (fun _ => xs) hxs (fun _ => hxs)

private theorem length_product_pair {α : Type} (xs : List α) :
    (xs.flatMap (fun x => xs.map (fun y => (x, y)))).length = xs.length * xs.length := by
  have aux : ∀ (l1 l2 : List α), (l1.flatMap (fun x => l2.map (fun y => (x, y)))).length =
      l1.length * l2.length := by
    intro l1 l2
    induction l1 with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.succ_mul, Nat.add_comm]
  exact aux xs xs

/-- **Finite-Graph Cauchy-Schwarz Reflection-Cut Soundness Theorem:**
    For ANY finite simple graphs `H` (on `Fin n`) and `G` (on `Fin m`) and ANY
    Cauchy-Schwarz reflection cut `rc = (tau, L)` of `H` with fixed-point set
    `S = Fix(tau)` and half-graph `H_1 = H[S ∪ L]`,
      `hom(H_1, G)^2 ≤ hom(H[S], G) * hom(H, G)`. -/
theorem reflection_cut_hom_cauchy_schwarz {n m : Nat} (H : FinGraph n) (G : FinGraph m)
    (rc : FinReflectionCut H) :
    let P_S  : Fin n → Bool := fun v => rc.tau.toFun v == v
    let P_H1 : Fin n → Bool := fun v => P_S v || rc.inL v
    homCountOn H G P_H1 * homCountOn H G P_H1 ≤ homCountOn H G P_S * homCount H G := by
  intro P_S P_H1
  cases m with
  | zero =>
    -- When G is empty (m = 0), since tau ≠ id there exists a vertex in L, so H_1 is nonempty
    obtain ⟨u, hu⟩ := rc.tau_ne_id
    have hexL : ∃ w : Fin n, rc.inL w = true := by
      cases rc.cover_nonfix u hu with
      | inl h => exact ⟨u, h⟩
      | inr h => exact ⟨rc.tau.toFun u, h⟩
    obtain ⟨w, hw⟩ := hexL
    have hw_mem : w ∈ (List.finRange n).filter P_H1 := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange w, by simp [P_H1, hw]⟩
    have hne_empty : ((List.finRange n).filter P_H1).isEmpty = false := by
      cases h : ((List.finRange n).filter P_H1) with
      | nil => rw [h] at hw_mem; cases hw_mem
      | cons _ _ => rfl
    simp only [homCountOn, hne_empty, Bool.false_eq_true, ite_false, Nat.zero_mul]
    exact Nat.zero_le _
  | succ m' =>
    let d0 : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
    let vertsS  := (List.finRange n).filter P_S
    let vertsL  := (List.finRange n).filter rc.inL
    let vertsH1 := (List.finRange n).filter P_H1
    let vertsAll := (List.finRange n).filter (fun _ => true)
    have hndS   : vertsS.Nodup   := nodup_filter _ (List.nodup_finRange n)
    have hndL   : vertsL.Nodup   := nodup_filter _ (List.nodup_finRange n)
    have hndH1  : vertsH1.Nodup  := nodup_filter _ (List.nodup_finRange n)
    have hndAll : vertsAll.Nodup := nodup_filter _ (List.nodup_finRange n)
    -- Helper partition properties for P_S, rc.inL, and rc.inL ∘ tau
    have hS_iff : ∀ v : Fin n, P_S v = true ↔ rc.tau.toFun v = v := by
      intro v; simp [P_S]
    have hSL_disj : ∀ v : Fin n, P_S v = true → rc.inL v = false := by
      intro v hSv
      cases hL : rc.inL v
      · rfl
      · exact False.elim (rc.disj_fix v hL ((hS_iff v).mp hSv))
    have hR_inL : ∀ v : Fin n, P_S v = false → rc.inL v = false → rc.inL (rc.tau.toFun v) = true := by
      intro v hSf hLf
      have hnf : rc.tau.toFun v ≠ v := by
        intro heq
        have := (hS_iff v).mpr heq
        rw [hSf] at this
        exact Bool.noConfusion this
      cases rc.cover_nonfix v hnf with
      | inl h => rw [hLf] at h; exact Bool.noConfusion h
      | inr h => exact h
    -- Merged evaluation functions
    let mergeSL (aS aL : List (Fin (m' + 1))) (v : Fin n) : Fin (m' + 1) :=
      if P_S v then evalTuple d0 vertsS aS v else evalTuple d0 vertsL aL v
    let mergeFull (aS aL aR : List (Fin (m' + 1))) (v : Fin n) : Fin (m' + 1) :=
      if P_S v then evalTuple d0 vertsS aS v
      else if rc.inL v then evalTuple d0 vertsL aL v
      else evalTuple d0 vertsL aR (rc.tau.toFun v)
    -- Homomorphism lists
    let homS := (allTuples vertsS.length (m' + 1)).filter
      (fun aS => isHomOn H G P_S (evalTuple d0 vertsS aS))
    let extL (aS : List (Fin (m' + 1))) := (allTuples vertsL.length (m' + 1)).filter
      (fun aL => isHomOn H G P_H1 (mergeSL aS aL))
    let homH1 := (allTuples vertsH1.length (m' + 1)).filter
      (fun t => isHomOn H G P_H1 (evalTuple d0 vertsH1 t))
    let homAll := (allTuples vertsAll.length (m' + 1)).filter
      (fun t => isHomOn H G (fun _ => true) (evalTuple d0 vertsAll t))
    have hnd_homS   : homS.Nodup   := nodup_filter _ (nodup_allTuples _ _)
    have hnd_extL   : ∀ aS, (extL aS).Nodup := fun _ => nodup_filter _ (nodup_allTuples _ _)
    have hnd_homH1  : homH1.Nodup  := nodup_filter _ (nodup_allTuples _ _)
    have hnd_homAll : homAll.Nodup := nodup_filter _ (nodup_allTuples _ _)
    -- Key equivalence: mergeFull is a full hom iff aS ∈ homS, aL ∈ extL aS, aR ∈ extL aS!
    have hfull_iff : ∀ aS aL aR,
        isHomOn H G (fun _ => true) (mergeFull aS aL aR) = true ↔
        (isHomOn H G P_S (evalTuple d0 vertsS aS) = true ∧
         isHomOn H G P_H1 (mergeSL aS aL) = true ∧
         isHomOn H G P_H1 (mergeSL aS aR) = true) := by
      intro aS aL aR
      simp only [isHomOn_iff]
      constructor
      · intro hfull
        refine ⟨?_, ?_, ?_⟩
        · intro u v hSu hSv hadj
          have := hfull u v trivial trivial hadj
          simpa [mergeFull, hSu, hSv] using this
        · intro u v h1u h1v hadj
          have := hfull u v trivial trivial hadj
          have eq_u : mergeFull aS aL aR u = mergeSL aS aL u := by
            simp only [mergeFull, mergeSL]
            cases hSu : P_S u
            · simp only [P_H1, hSu, Bool.false_or] at h1u
              simp [h1u]
            · simp
          have eq_v : mergeFull aS aL aR v = mergeSL aS aL v := by
            simp only [mergeFull, mergeSL]
            cases hSv : P_S v
            · simp only [P_H1, hSv, Bool.false_or] at h1v
              simp [h1v]
            · simp
          rw [← eq_u, ← eq_v]; exact this
        · intro u v h1u h1v hadj
          -- Map (u, v) via tau!
          have hadj_t : H.adj (rc.tau.toFun u) (rc.tau.toFun v) = true := rc.tau.map_adj hadj
          have := hfull (rc.tau.toFun u) (rc.tau.toFun v) trivial trivial hadj_t
          have eq_u : mergeFull aS aL aR (rc.tau.toFun u) = mergeSL aS aR u := by
            simp only [mergeFull, mergeSL]
            cases hSu : P_S u
            · simp only [P_H1, hSu, Bool.false_or] at h1u
              have hStu : P_S (rc.tau.toFun u) = false := by
                cases h : P_S (rc.tau.toFun u)
                · rfl
                · have hfix := (hS_iff _).mp h
                  rw [rc.tau_invol u] at hfix
                  exact False.elim (rc.disj_fix u h1u hfix.symm)
              have hLtu : rc.inL (rc.tau.toFun u) = false := rc.disj_swap u h1u
              simp [hStu, hLtu, rc.tau_invol u]
            · have hfix := (hS_iff u).mp hSu
              simp [hfix, hSu]
          have eq_v : mergeFull aS aL aR (rc.tau.toFun v) = mergeSL aS aR v := by
            simp only [mergeFull, mergeSL]
            cases hSv : P_S v
            · simp only [P_H1, hSv, Bool.false_or] at h1v
              have hStv : P_S (rc.tau.toFun v) = false := by
                cases h : P_S (rc.tau.toFun v)
                · rfl
                · have hfix := (hS_iff _).mp h
                  rw [rc.tau_invol v] at hfix
                  exact False.elim (rc.disj_fix v h1v hfix.symm)
              have hLtv : rc.inL (rc.tau.toFun v) = false := rc.disj_swap v h1v
              simp [hStv, hLtv, rc.tau_invol v]
            · have hfix := (hS_iff v).mp hSv
              simp [hfix, hSv]
          rw [← eq_u, ← eq_v]; exact this
      · rintro ⟨_, hL, hR⟩ u v _ _ hadj
        cases hSu : P_S u <;> cases hSv : P_S v
        · -- u ∉ S, v ∉ S
          cases hLu : rc.inL u <;> cases hLv : rc.inL v
          · -- u ∈ R, v ∈ R -> pull back by tau into L x L!
            have hLtu := hR_inL u hSu hLu
            have hLtv := hR_inL v hSv hLv
            have hadj_t : H.adj (rc.tau.toFun u) (rc.tau.toFun v) = true := rc.tau.map_adj hadj
            have h1u : P_H1 (rc.tau.toFun u) = true := by simp [P_H1, hLtu]
            have h1v : P_H1 (rc.tau.toFun v) = true := by simp [P_H1, hLtv]
            have hres := hR (rc.tau.toFun u) (rc.tau.toFun v) h1u h1v hadj_t
            have hStu : P_S (rc.tau.toFun u) = false := by
              cases h : P_S (rc.tau.toFun u)
              · rfl
              · exact False.elim (rc.disj_fix _ hLtu ((hS_iff _).mp h))
            have hStv : P_S (rc.tau.toFun v) = false := by
              cases h : P_S (rc.tau.toFun v)
              · rfl
              · exact False.elim (rc.disj_fix _ hLtv ((hS_iff _).mp h))
            simpa [mergeFull, mergeSL, hSu, hSv, hLu, hLv, hStu, hStv] using hres
          · -- u ∈ R, v ∈ L -> CROSS EDGE, IMPOSSIBLE!
            have hLtu := hR_inL u hSu hLu
            have hno := rc.no_cross_edge v u hLv hLtu
            rw [H.symm] at hno
            rw [hno] at hadj
            exact Bool.noConfusion hadj
          · -- u ∈ L, v ∈ R -> CROSS EDGE, IMPOSSIBLE!
            have hLtv := hR_inL v hSv hLv
            have hno := rc.no_cross_edge u v hLu hLtv
            rw [hno] at hadj
            exact Bool.noConfusion hadj
          · -- u ∈ L, v ∈ L
            have h1u : P_H1 u = true := by simp [P_H1, hLu]
            have h1v : P_H1 v = true := by simp [P_H1, hLv]
            have hres := hL u v h1u h1v hadj
            simpa [mergeFull, mergeSL, hSu, hSv, hLu, hLv] using hres
        · -- u ∉ S, v ∈ S
          cases hLu : rc.inL u
          · -- u ∈ R, v ∈ S -> pull back by tau!
            have hLtu := hR_inL u hSu hLu
            have hfix_v := (hS_iff v).mp hSv
            have hadj_t : H.adj (rc.tau.toFun u) v = true := by
              have := rc.tau.map_adj hadj
              change H.adj (rc.tau.toFun u) (rc.tau.toFun v) = true at this
              rw [hfix_v] at this; exact this
            have h1u : P_H1 (rc.tau.toFun u) = true := by simp [P_H1, hLtu]
            have h1v : P_H1 v = true := by simp [P_H1, hSv]
            have hres := hR (rc.tau.toFun u) v h1u h1v hadj_t
            have hStu : P_S (rc.tau.toFun u) = false := by
              cases h : P_S (rc.tau.toFun u)
              · rfl
              · exact False.elim (rc.disj_fix _ hLtu ((hS_iff _).mp h))
            simpa [mergeFull, mergeSL, hSu, hSv, hLu, hStu] using hres
          · -- u ∈ L, v ∈ S
            have h1u : P_H1 u = true := by simp [P_H1, hLu]
            have h1v : P_H1 v = true := by simp [P_H1, hSv]
            have hres := hL u v h1u h1v hadj
            simpa [mergeFull, mergeSL, hSu, hSv, hLu] using hres
        · -- u ∈ S, v ∉ S
          cases hLv : rc.inL v
          · -- u ∈ S, v ∈ R -> pull back by tau!
            have hLtv := hR_inL v hSv hLv
            have hfix_u := (hS_iff u).mp hSu
            have hadj_t : H.adj u (rc.tau.toFun v) = true := by
              have := rc.tau.map_adj hadj
              change H.adj (rc.tau.toFun u) (rc.tau.toFun v) = true at this
              rw [hfix_u] at this; exact this
            have h1u : P_H1 u = true := by simp [P_H1, hSu]
            have h1v : P_H1 (rc.tau.toFun v) = true := by simp [P_H1, hLtv]
            have hres := hR u (rc.tau.toFun v) h1u h1v hadj_t
            have hStv : P_S (rc.tau.toFun v) = false := by
              cases h : P_S (rc.tau.toFun v)
              · rfl
              · exact False.elim (rc.disj_fix _ hLtv ((hS_iff _).mp h))
            simpa [mergeFull, mergeSL, hSu, hSv, hLv, hStv] using hres
          · -- u ∈ S, v ∈ L
            have h1u : P_H1 u = true := by simp [P_H1, hSu]
            have h1v : P_H1 v = true := by simp [P_H1, hLv]
            have hres := hL u v h1u h1v hadj
            simpa [mergeFull, mergeSL, hSu, hSv, hLv] using hres
        · -- u ∈ S, v ∈ S
          have h1u : P_H1 u = true := by simp [P_H1, hSu]
          have h1v : P_H1 v = true := by simp [P_H1, hSv]
          have hres := hL u v h1u h1v hadj
          simpa [mergeFull, mergeSL, hSu, hSv] using hres
    -- Bijection 1: homH1 <-> pairH1 := homS.flatMap (fun aS => (extL aS).map (fun aL => (aS, aL)))
    let pairH1 := homS.flatMap (fun aS => (extL aS).map (fun aL => (aS, aL)))
    have hnd_pairH1 : pairH1.Nodup := nodup_flatMap_pair homS extL hnd_homS hnd_extL
    have hbij1 : homH1.length = pairH1.length := by
      apply length_eq_of_bij homH1 pairH1 hnd_homH1 hnd_pairH1
        (fun t => (vertsS.map (evalTuple d0 vertsH1 t), vertsL.map (evalTuple d0 vertsH1 t)))
        (fun p => vertsH1.map (mergeSL p.1 p.2))
      · intro t ht
        rw [List.mem_filter] at ht
        obtain ⟨ht_all, ht_hom⟩ := ht
        rw [List.mem_flatMap]
        refine ⟨vertsS.map (evalTuple d0 vertsH1 t), ?_, ?_⟩
        · rw [List.mem_filter]
          refine ⟨(mem_allTuples _).mpr (by simp), ?_⟩
          rw [isHomOn_iff] at ht_hom ⊢
          intro u v hSu hSv hadj
          have huS : u ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange u, hSu⟩
          have hvS : v ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange v, hSv⟩
          rw [evalTuple_map_eq d0 vertsS hndS _ huS, evalTuple_map_eq d0 vertsS hndS _ hvS]
          exact ht_hom u v (by simp [P_H1, hSu]) (by simp [P_H1, hSv]) hadj
        · rw [List.mem_map]
          refine ⟨vertsL.map (evalTuple d0 vertsH1 t), ?_, rfl⟩
          rw [List.mem_filter]
          refine ⟨(mem_allTuples _).mpr (by simp), ?_⟩
          rw [isHomOn_iff] at ht_hom ⊢
          intro u v h1u h1v hadj
          have heq : ∀ x, P_H1 x = true →
              mergeSL (vertsS.map (evalTuple d0 vertsH1 t))
                (vertsL.map (evalTuple d0 vertsH1 t)) x = evalTuple d0 vertsH1 t x := by
            intro x h1x
            simp only [mergeSL]
            cases hSx : P_S x
            · simp only [P_H1, hSx, Bool.false_or] at h1x
              have hxL : x ∈ vertsL := List.mem_filter.mpr ⟨List.mem_finRange x, h1x⟩
              simpa using evalTuple_map_eq d0 vertsL hndL (evalTuple d0 vertsH1 t) hxL
            · have hxS : x ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange x, hSx⟩
              simpa using evalTuple_map_eq d0 vertsS hndS (evalTuple d0 vertsH1 t) hxS
          rw [heq u h1u, heq v h1v]
          exact ht_hom u v h1u h1v hadj
      · intro p hp
        rcases p with ⟨aS, aL⟩
        rw [List.mem_flatMap] at hp
        obtain ⟨aS', _, hp2⟩ := hp
        rw [List.mem_map] at hp2
        obtain ⟨aL', haL', heq⟩ := hp2
        injection heq with h1 h2; subst h1; subst h2
        rw [List.mem_filter] at haL' ⊢
        refine ⟨(mem_allTuples _).mpr (by simp), ?_⟩
        rw [isHomOn_iff] at haL' ⊢
        intro u v h1u h1v hadj
        have hu1 : u ∈ vertsH1 := List.mem_filter.mpr ⟨List.mem_finRange u, h1u⟩
        have hv1 : v ∈ vertsH1 := List.mem_filter.mpr ⟨List.mem_finRange v, h1v⟩
        rw [evalTuple_map_eq d0 vertsH1 hndH1 _ hu1, evalTuple_map_eq d0 vertsH1 hndH1 _ hv1]
        exact haL'.2 u v h1u h1v hadj
      · intro t ht
        rw [List.mem_filter] at ht
        have hlen : t.length = vertsH1.length := (mem_allTuples t).mp ht.1
        have hmap_eq : vertsH1.map (mergeSL (vertsS.map (evalTuple d0 vertsH1 t))
            (vertsL.map (evalTuple d0 vertsH1 t))) = vertsH1.map (evalTuple d0 vertsH1 t) := by
          apply List.map_congr_left
          intro x hx
          have h1x : P_H1 x = true := (List.mem_filter.mp hx).2
          simp only [mergeSL]
          cases hSx : P_S x
          · simp only [P_H1, hSx, Bool.false_or] at h1x
            have hxL : x ∈ vertsL := List.mem_filter.mpr ⟨List.mem_finRange x, h1x⟩
            simpa using evalTuple_map_eq d0 vertsL hndL (evalTuple d0 vertsH1 t) hxL
          · have hxS : x ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange x, hSx⟩
            simpa using evalTuple_map_eq d0 vertsS hndS (evalTuple d0 vertsH1 t) hxS
        rw [hmap_eq]
        exact map_evalTuple_eq d0 vertsH1 hndH1 t hlen
      · intro p hp
        rcases p with ⟨aS, aL⟩
        rw [List.mem_flatMap] at hp
        obtain ⟨aS', haS', hp2⟩ := hp
        rw [List.mem_map] at hp2
        obtain ⟨aL', haL', heq⟩ := hp2
        injection heq with h1 h2; subst h1; subst h2
        rw [List.mem_filter] at haS' haL'
        have hlenS : aS'.length = vertsS.length := (mem_allTuples aS').mp haS'.1
        have hlenL : aL'.length = vertsL.length := (mem_allTuples aL').mp haL'.1
        have h1_eq : vertsS.map (evalTuple d0 vertsH1 (vertsH1.map (mergeSL aS' aL'))) = aS' := by
          have hm : vertsS.map (evalTuple d0 vertsH1 (vertsH1.map (mergeSL aS' aL'))) =
              vertsS.map (evalTuple d0 vertsS aS') := by
            apply List.map_congr_left
            intro x hx
            have hSx : P_S x = true := (List.mem_filter.mp hx).2
            have hx1 : x ∈ vertsH1 := List.mem_filter.mpr ⟨List.mem_finRange x, by simp [P_H1, hSx]⟩
            rw [evalTuple_map_eq d0 vertsH1 hndH1 _ hx1]
            simp [mergeSL, hSx]
          rw [hm]
          exact map_evalTuple_eq d0 vertsS hndS aS' hlenS
        have h2_eq : vertsL.map (evalTuple d0 vertsH1 (vertsH1.map (mergeSL aS' aL'))) = aL' := by
          have hm : vertsL.map (evalTuple d0 vertsH1 (vertsH1.map (mergeSL aS' aL'))) =
              vertsL.map (evalTuple d0 vertsL aL') := by
            apply List.map_congr_left
            intro x hx
            have hLx : rc.inL x = true := (List.mem_filter.mp hx).2
            have hx1 : x ∈ vertsH1 := List.mem_filter.mpr ⟨List.mem_finRange x, by simp [P_H1, hLx]⟩
            have hSx : P_S x = false := by
              cases h : P_S x
              · rfl
              · exact False.elim (rc.disj_fix x hLx ((hS_iff x).mp h))
            rw [evalTuple_map_eq d0 vertsH1 hndH1 _ hx1]
            simp [mergeSL, hSx]
          rw [hm]
          exact map_evalTuple_eq d0 vertsL hndL aL' hlenL
        exact Prod.ext h1_eq h2_eq
    -- Bijection 2: homAll <-> tripleAll := homS.flatMap (fun aS => (extL aS × extL aS).map (aS, ·))
    let tripleAll := homS.flatMap (fun aS =>
      ((extL aS).flatMap (fun aL => (extL aS).map (fun aR => (aL, aR)))).map (fun lr => (aS, lr)))
    have hnd_tripleAll : tripleAll.Nodup :=
      nodup_flatMap_pair homS (fun aS => (extL aS).flatMap (fun aL => (extL aS).map (fun aR => (aL, aR))))
        hnd_homS (fun aS => nodup_product_pair (extL aS) (hnd_extL aS))
    have hbij2 : homAll.length = tripleAll.length := by
      apply length_eq_of_bij homAll tripleAll hnd_homAll hnd_tripleAll
        (fun t => (vertsS.map (evalTuple d0 vertsAll t),
                   (vertsL.map (evalTuple d0 vertsAll t),
                    vertsL.map (fun v => evalTuple d0 vertsAll t (rc.tau.toFun v)))))
        (fun tr => vertsAll.map (mergeFull tr.1 tr.2.1 tr.2.2))
      · intro t ht
        rw [List.mem_filter] at ht
        obtain ⟨_, ht_hom⟩ := ht
        let aS := vertsS.map (evalTuple d0 vertsAll t)
        let aL := vertsL.map (evalTuple d0 vertsAll t)
        let aR := vertsL.map (fun v => evalTuple d0 vertsAll t (rc.tau.toFun v))
        have heq_mf : ∀ x : Fin n, mergeFull aS aL aR x = evalTuple d0 vertsAll t x := by
          intro x
          simp only [mergeFull, aS, aL, aR]
          cases hSx : P_S x
          · cases hLx : rc.inL x
            · have hLtx := hR_inL x hSx hLx
              have htxL : rc.tau.toFun x ∈ vertsL :=
                List.mem_filter.mpr ⟨List.mem_finRange _, hLtx⟩
              have h1 := evalTuple_map_eq d0 vertsL hndL
                (fun v => evalTuple d0 vertsAll t (rc.tau.toFun v)) htxL
              simp [h1, rc.tau_invol x]
            · have hxL : x ∈ vertsL := List.mem_filter.mpr ⟨List.mem_finRange x, hLx⟩
              simpa using evalTuple_map_eq d0 vertsL hndL (evalTuple d0 vertsAll t) hxL
          · have hxS : x ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange x, hSx⟩
            simpa using evalTuple_map_eq d0 vertsS hndS (evalTuple d0 vertsAll t) hxS
        have hmf_hom : isHomOn H G (fun _ => true) (mergeFull aS aL aR) = true := by
          rw [isHomOn_iff] at ht_hom ⊢
          intro u v hu hv hadj
          rw [heq_mf u, heq_mf v]
          exact ht_hom u v hu hv hadj
        have ⟨hSa, hLa, hRa⟩ := (hfull_iff aS aL aR).mp hmf_hom
        rw [List.mem_flatMap]
        refine ⟨aS, List.mem_filter.mpr ⟨(mem_allTuples _).mpr (by simp [aS]), hSa⟩, ?_⟩
        rw [List.mem_map]
        refine ⟨(aL, aR), ?_, rfl⟩
        rw [List.mem_flatMap]
        refine ⟨aL, List.mem_filter.mpr ⟨(mem_allTuples _).mpr (by simp [aL]), hLa⟩, ?_⟩
        rw [List.mem_map]
        exact ⟨aR, List.mem_filter.mpr ⟨(mem_allTuples _).mpr (by simp [aR]), hRa⟩, rfl⟩
      · intro tr htr
        rcases tr with ⟨aS, aL, aR⟩
        rw [List.mem_flatMap] at htr
        obtain ⟨aS', haS', htr2⟩ := htr
        rw [List.mem_map] at htr2
        obtain ⟨lr, hlr, heq1⟩ := htr2
        injection heq1 with h1 h2; subst h1
        rw [List.mem_flatMap] at hlr
        obtain ⟨aL', haL', hlr2⟩ := hlr
        rw [List.mem_map] at hlr2
        obtain ⟨aR', haR', heq2⟩ := hlr2
        subst heq2
        injection h2 with h2a h2b; subst h2a; subst h2b
        rw [List.mem_filter] at haS' haL' haR' ⊢
        refine ⟨(mem_allTuples _).mpr (by simp), ?_⟩
        have hmf := (hfull_iff aS' aL' aR').mpr ⟨haS'.2, haL'.2, haR'.2⟩
        rw [isHomOn_iff] at hmf ⊢
        intro u v hu hv hadj
        have huA : u ∈ vertsAll := List.mem_filter.mpr ⟨List.mem_finRange u, rfl⟩
        have hvA : v ∈ vertsAll := List.mem_filter.mpr ⟨List.mem_finRange v, rfl⟩
        rw [evalTuple_map_eq d0 vertsAll hndAll _ huA, evalTuple_map_eq d0 vertsAll hndAll _ hvA]
        exact hmf u v hu hv hadj
      · intro t ht
        rw [List.mem_filter] at ht
        have hlen : t.length = vertsAll.length := (mem_allTuples t).mp ht.1
        have hmap_eq : vertsAll.map (mergeFull (vertsS.map (evalTuple d0 vertsAll t))
            (vertsL.map (evalTuple d0 vertsAll t))
            (vertsL.map (fun v => evalTuple d0 vertsAll t (rc.tau.toFun v)))) =
            vertsAll.map (evalTuple d0 vertsAll t) := by
          apply List.map_congr_left
          intro x _
          simp only [mergeFull]
          cases hSx : P_S x
          · cases hLx : rc.inL x
            · have hLtx := hR_inL x hSx hLx
              have htxL : rc.tau.toFun x ∈ vertsL :=
                List.mem_filter.mpr ⟨List.mem_finRange _, hLtx⟩
              have h1 := evalTuple_map_eq d0 vertsL hndL
                (fun v => evalTuple d0 vertsAll t (rc.tau.toFun v)) htxL
              simp [h1, rc.tau_invol x]
            · have hxL : x ∈ vertsL := List.mem_filter.mpr ⟨List.mem_finRange x, hLx⟩
              simpa using evalTuple_map_eq d0 vertsL hndL (evalTuple d0 vertsAll t) hxL
          · have hxS : x ∈ vertsS := List.mem_filter.mpr ⟨List.mem_finRange x, hSx⟩
            simpa using evalTuple_map_eq d0 vertsS hndS (evalTuple d0 vertsAll t) hxS
        rw [hmap_eq]
        exact map_evalTuple_eq d0 vertsAll hndAll t hlen
      · intro tr htr
        rcases tr with ⟨aS, aL, aR⟩
        rw [List.mem_flatMap] at htr
        obtain ⟨aS', haS', htr2⟩ := htr
        rw [List.mem_map] at htr2
        obtain ⟨lr, hlr, heq1⟩ := htr2
        injection heq1 with h1 h2; subst h1
        rw [List.mem_flatMap] at hlr
        obtain ⟨aL', haL', hlr2⟩ := hlr
        rw [List.mem_map] at hlr2
        obtain ⟨aR', haR', heq2⟩ := hlr2
        subst heq2
        injection h2 with h2a h2b; subst h2a; subst h2b
        rw [List.mem_filter] at haS' haL' haR'
        have hlenS : aS'.length = vertsS.length := (mem_allTuples aS').mp haS'.1
        have hlenL : aL'.length = vertsL.length := (mem_allTuples aL').mp haL'.1
        have hlenR : aR'.length = vertsL.length := (mem_allTuples aR').mp haR'.1
        have h1_eq : vertsS.map (evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR'))) = aS' := by
          have hm : vertsS.map (evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR'))) =
              vertsS.map (evalTuple d0 vertsS aS') := by
            apply List.map_congr_left
            intro x hx
            have hSx : P_S x = true := (List.mem_filter.mp hx).2
            have hxA : x ∈ vertsAll := List.mem_filter.mpr ⟨List.mem_finRange x, rfl⟩
            rw [evalTuple_map_eq d0 vertsAll hndAll _ hxA]
            simp [mergeFull, hSx]
          rw [hm]; exact map_evalTuple_eq d0 vertsS hndS aS' hlenS
        have h2_eq : vertsL.map (evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR'))) = aL' := by
          have hm : vertsL.map (evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR'))) =
              vertsL.map (evalTuple d0 vertsL aL') := by
            apply List.map_congr_left
            intro x hx
            have hLx : rc.inL x = true := (List.mem_filter.mp hx).2
            have hSx : P_S x = false := by
              cases h : P_S x
              · rfl
              · exact False.elim (rc.disj_fix x hLx ((hS_iff x).mp h))
            have hxA : x ∈ vertsAll := List.mem_filter.mpr ⟨List.mem_finRange x, rfl⟩
            rw [evalTuple_map_eq d0 vertsAll hndAll _ hxA]
            simp [mergeFull, hSx, hLx]
          rw [hm]; exact map_evalTuple_eq d0 vertsL hndL aL' hlenL
        have h3_eq : vertsL.map (fun v => evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR')) (rc.tau.toFun v)) = aR' := by
          have hm : vertsL.map (fun v => evalTuple d0 vertsAll (vertsAll.map (mergeFull aS' aL' aR')) (rc.tau.toFun v)) =
              vertsL.map (evalTuple d0 vertsL aR') := by
            apply List.map_congr_left
            intro x hx
            have hLx : rc.inL x = true := (List.mem_filter.mp hx).2
            have hStx : P_S (rc.tau.toFun x) = false := by
              cases h : P_S (rc.tau.toFun x)
              · rfl
              · have hfix := (hS_iff _).mp h
                rw [rc.tau_invol x] at hfix
                exact False.elim (rc.disj_fix x hLx hfix.symm)
            have hLtx : rc.inL (rc.tau.toFun x) = false := rc.disj_swap x hLx
            have htxA : rc.tau.toFun x ∈ vertsAll := List.mem_filter.mpr ⟨List.mem_finRange _, rfl⟩
            rw [evalTuple_map_eq d0 vertsAll hndAll _ htxA]
            simp [mergeFull, hStx, hLtx, rc.tau_invol x]
          rw [hm]; exact map_evalTuple_eq d0 vertsL hndL aR' hlenR
        exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
    -- Now compute the exact sums and apply nat_cauchy_schwarz!
    let counts := homS.map (fun aS => (extL aS).length)
    have hH1_sum : homH1.length = listSumNat counts := by
      rw [hbij1]
      dsimp only [pairH1]
      rw [length_flatMap_eq_listSumNat]
      simp [counts]
    have hAll_sum : homAll.length = listSumSqNat counts := by
      rw [hbij2]
      dsimp only [tripleAll]
      rw [length_flatMap_eq_listSumNat]
      have haux : ∀ (l : List (List (Fin (m' + 1)))),
          listSumNat (l.map (fun aS => (((extL aS).flatMap (fun aL => (extL aS).map (fun aR => (aL, aR)))).map (fun lr => (aS, lr))).length)) =
          listSumSqNat (l.map (fun aS => (extL aS).length)) := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, listSumNat, listSumSqNat]
          rw [ih, List.length_map, length_product_pair]
      exact haux homS
    have hcs := nat_cauchy_schwarz counts
    have hlen_c : counts.length = homS.length := List.length_map ..
    rw [← hH1_sum, ← hAll_sum, hlen_c] at hcs
    exact hcs

end Theory4
