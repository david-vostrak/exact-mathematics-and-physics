/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
SPDX-License-Identifier: Apache-2.0
-/

import UniversalMatroid.Core

/-!
# Pillar 2: Universal Rado–Edmonds Greedy Characterization Theorem

Proves BOTH directions of the Rado–Edmonds Theorem for ALL finite ground sets `Fin n`
and ALL integer weight functions `w : Fin n → Int`, choice-free and `Init`-only:
1. **Forward (`greedy_optimal_of_matroid`):** For every `M : FinMatroid n` and every `w : Fin n → Int`,
   the deterministic greedy algorithm produces a basis of exact maximum weight over all bases
   (and for nonnegative weights / positive-filtered greedy, over all independent sets).
2. **Converse (`matroid_of_greedy_optimal`):** For every `F : HereditaryFamily n` that violates `(I3)`,
   constructively reduces any augmentation counterexample to one with `|I \ J| = 1` and exhibits
   an explicit `{0, 2, 3}`-valued weight function `w` on which greedy is strictly suboptimal.
3. **Exact IFF (`rado_edmonds_greedy_iff_matroid` & `rado_edmonds_greedy_indep_iff_matroid`).**

Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`.
-/

namespace UniversalMatroid

open FinSubset

/-! ## 1. Deterministic Descending Sort by Integer Weights -/

/-- Insert `x` into a descending-sorted list `l` (preserving nonincreasing `w`). -/
def insertDesc {n : Nat} (w : Fin n → Int) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if w y ≤ w x then x :: y :: ys else y :: insertDesc w x ys

/-- Insertion sort in nonincreasing order of `w`. -/
def sortDesc {n : Nat} (w : Fin n → Int) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertDesc w x (sortDesc w xs)

/-- Canonical ground-set ordering sorted in nonincreasing order of `w`. -/
def sortedOrder {n : Nat} (w : Fin n → Int) : List (Fin n) :=
  sortDesc w (finList n)

/-- Predicate stating that `l` is sorted in nonincreasing order of `w`. -/
def IsSortedDesc {n : Nat} (w : Fin n → Int) : List (Fin n) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, w y ≤ w x) ∧ IsSortedDesc w xs

theorem insertDesc_perm {n : Nat} (w : Fin n → Int) (x : Fin n) (l : List (Fin n)) :
    (insertDesc w x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · exact List.Perm.refl _
    · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)

theorem sortDesc_perm {n : Nat} (w : Fin n → Int) (l : List (Fin n)) :
    (sortDesc w l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact List.Perm.trans (insertDesc_perm w x (sortDesc w xs)) (List.Perm.cons x ih)

theorem sortedOrder_perm {n : Nat} (w : Fin n → Int) :
    (sortedOrder w).Perm (finList n) :=
  sortDesc_perm w (finList n)

theorem sortedOrder_nodup {n : Nat} (w : Fin n → Int) : (sortedOrder w).Nodup :=
  (sortedOrder_perm w).nodup_iff.mpr (finList_nodup n)

theorem mem_sortedOrder {n : Nat} (w : Fin n → Int) (e : Fin n) : e ∈ sortedOrder w :=
  (sortedOrder_perm w).mem_iff.mpr (mem_finList e)

theorem insertDesc_sorted {n : Nat} (w : Fin n → Int) (x : Fin n) :
    ∀ {l : List (Fin n)}, IsSortedDesc w l → IsSortedDesc w (insertDesc w x l)
  | [], _ => And.intro (fun _ h => nomatch h) trivial
  | y :: ys, ⟨hy_ge, hys⟩ => by
    simp only [insertDesc]
    split
    · next hle =>
      refine ⟨?_, hy_ge, hys⟩
      intro z hz
      cases hz with
      | head => exact hle
      | tail _ hz' => exact Int.le_trans (hy_ge z hz') hle
    · next hnot =>
      have hgt : w x ≤ w y := by omega
      refine ⟨?_, insertDesc_sorted w x hys⟩
      intro z hz
      have hz' := (insertDesc_perm w x ys).mem_iff.mp hz
      cases hz' with
      | head => exact hgt
      | tail _ hzy => exact hy_ge z hzy

theorem sortDesc_sorted {n : Nat} (w : Fin n → Int) (l : List (Fin n)) :
    IsSortedDesc w (sortDesc w l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertDesc_sorted w x ih

theorem sortedOrder_sorted {n : Nat} (w : Fin n → Int) : IsSortedDesc w (sortedOrder w) :=
  sortDesc_sorted w (finList n)

theorem isSortedDesc_filter {n : Nat} (w : Fin n → Int) (p : Fin n → Bool) :
    ∀ {l : List (Fin n)}, IsSortedDesc w l → IsSortedDesc w (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.filter_cons]
    cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact isSortedDesc_filter w p hxs
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, isSortedDesc_filter w p hxs⟩
      intro y hy
      exact hx y (List.mem_filter.mp hy).1

theorem isSortedDesc_getElem_le {n : Nat} (w : Fin n → Int) :
    ∀ {l : List (Fin n)}, IsSortedDesc w l →
      ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≤ j → w l[j] ≤ w l[i]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, ⟨ha, hxs⟩, 0, 0, _, _, _ => Int.le_refl _
  | a :: xs, ⟨ha, hxs⟩, 0, j + 1, _, hj, _ => by
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    exact ha (xs[j]'hj') (List.getElem_mem hj')
  | a :: xs, _, i + 1, 0, _, _, hij => absurd hij (Nat.not_succ_le_zero _)
  | a :: xs, ⟨_, hxs⟩, i + 1, j + 1, hi, hj, hij =>
    isSortedDesc_getElem_le w hxs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (Nat.le_of_succ_le_succ hij)

theorem isSortedDesc_append_gt {n : Nat} (w : Fin n → Int) :
    ∀ {l₁ l₂ : List (Fin n)}, IsSortedDesc w (l₁ ++ l₂) →
      ∀ x ∈ l₁, ∀ y ∈ l₂, w y ≤ w x
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: xs, l₂, ⟨ha, hxs⟩, x, hx, y, hy => by
    cases hx with
    | head => exact ha y (List.mem_append_right xs hy)
    | tail _ hx' => exact isSortedDesc_append_gt w hxs x hx' y hy

/-! ## 2. Subset-From-List Helper & Deterministic Greedy Algorithm -/

/-- Convert a list of elements of `Fin n` to a `FinSubset n`. -/
def ofList {n : Nat} (l : List (Fin n)) : FinSubset n :=
  ⟨fun x => l.elem x⟩

theorem mem_ofList_iff {n : Nat} (l : List (Fin n)) (x : Fin n) :
    (ofList l).mem x = true ↔ x ∈ l := by
  simp [ofList]

theorem card_ofList_of_nodup {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    card (ofList l) = l.length := by
  induction l with
  | nil =>
    have he : ofList ([] : List (Fin n)) = empty := by ext x; simp [ofList]
    rw [he, card_empty]; rfl
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have hins : ofList (a :: xs) = insert a (ofList xs) := by
      ext x
      by_cases hx : x = a
      · subst hx; simp [ofList]
      · simp [ofList, hx]
    have hnot : (ofList xs).mem a = false := by
      cases h : (ofList xs).mem a with
      | false => rfl
      | true => exact absurd ((mem_ofList_iff xs a).mp h) hnd.1
    rw [hins, card_insert_of_not_mem hnot, ih hnd.2, List.length_cons]

theorem filter_length_eq_card {n : Nat} {l : List (Fin n)} (hnd : l.Nodup)
    (hcov : ∀ x : Fin n, x ∈ l) (A : FinSubset n) :
    (l.filter A.mem).length = card A := by
  have hperm : (l.filter A.mem).Perm ((finList n).filter A.mem) := by
    apply perm_of_nodup_mem_iff (hnd.filter A.mem) ((finList_nodup n).filter A.mem)
    intro x
    simp only [List.mem_filter, hcov x, mem_finList x, true_and]
  rw [hperm.length_eq]
  unfold card
  rw [List.countP_eq_length_filter]

/-- Core greedy loop over an ordered list `l`. -/
def greedyStep {n : Nat} (indep : FinSubset n → Bool) (acc : FinSubset n) :
    List (Fin n) → FinSubset n
  | [] => acc
  | e :: rest =>
    let acc' := if indep (insert e acc) then insert e acc else acc
    greedyStep indep acc' rest

/-- Deterministic greedy algorithm returning a maximal independent set (basis) for weights `w`. -/
def greedyBasis {n : Nat} (F : HereditaryFamily n) (w : Fin n → Int) : FinSubset n :=
  greedyStep F.indep empty (sortedOrder w)

/-- Deterministic greedy algorithm over strictly positive-weight elements (optimal over ALL
independent sets for arbitrary signed weights `w : Fin n → Int`). -/
def greedyPos {n : Nat} (F : HereditaryFamily n) (w : Fin n → Int) : FinSubset n :=
  greedyStep F.indep empty ((sortedOrder w).filter (fun e => decide (0 < w e)))

theorem subset_greedyStep {n : Nat} (indep : FinSubset n → Bool) (acc : FinSubset n)
    (l : List (Fin n)) : Subset acc (greedyStep indep acc l) := by
  induction l generalizing acc with
  | nil => exact subset_refl acc
  | cons e rest ih =>
    simp only [greedyStep]
    split
    · exact subset_trans (subset_insert e acc) (ih (insert e acc))
    · exact ih acc

theorem greedyStep_indep {n : Nat} (indep : FinSubset n → Bool) (acc : FinSubset n)
    (l : List (Fin n)) (hacc : indep acc = true) :
    indep (greedyStep indep acc l) = true := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons e rest ih =>
    simp only [greedyStep]
    split
    · next hins => exact ih (insert e acc) hins
    · exact ih acc hacc

theorem greedyStep_append {n : Nat} (indep : FinSubset n → Bool) (acc : FinSubset n)
    (l₁ l₂ : List (Fin n)) :
    greedyStep indep acc (l₁ ++ l₂) = greedyStep indep (greedyStep indep acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, greedyStep]
    exact ih _

theorem greedyStep_mem_only_acc_or_list {n : Nat} (indep : FinSubset n → Bool)
    (acc : FinSubset n) (l : List (Fin n)) (x : Fin n)
    (hx : (greedyStep indep acc l).mem x = true) :
    acc.mem x = true ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl hx
  | cons e rest ih =>
    simp only [greedyStep] at hx
    cases ih _ hx with
    | inr hrest => exact Or.inr (List.Mem.tail _ hrest)
    | inl hacc' =>
      split at hacc'
      · rcases (mem_insert_iff e acc x).mp hacc' with rfl | hacc
        · exact Or.inr (List.Mem.head _)
        · exact Or.inl hacc
      · exact Or.inl hacc'

/-- If `e` appears in `l` and is NOT accepted into `greedyStep F.indep acc l`, then inserting `e`
into the final set is dependent (in fact already dependent at the prefix before `e`). -/
theorem greedyStep_not_mem_imp_dep {n : Nat} (F : HereditaryFamily n) (acc : FinSubset n)
    (l₁ l₂ : List (Fin n)) (e : Fin n)
    (hnot : (greedyStep F.indep acc (l₁ ++ e :: l₂)).mem e = false) :
    F.indep (insert e (greedyStep F.indep acc l₁)) = false := by
  rw [greedyStep_append] at hnot
  simp only [greedyStep] at hnot
  cases hins : F.indep (insert e (greedyStep F.indep acc l₁)) with
  | false => rfl
  | true =>
    rw [hins] at hnot
    simp only [↓reduceIte] at hnot
    have hmem : (greedyStep F.indep (insert e (greedyStep F.indep acc l₁)) l₂).mem e = true :=
      subset_greedyStep F.indep _ l₂ e (mem_insert_self e _)
    rw [hmem] at hnot
    exact absurd hnot (by decide)

theorem greedyBasis_indep {n : Nat} (F : HereditaryFamily n) (w : Fin n → Int) :
    F.indep (greedyBasis F w) = true :=
  greedyStep_indep F.indep empty (sortedOrder w) F.indep_empty

theorem greedyBasis_isBasis {n : Nat} (F : HereditaryFamily n) (w : Fin n → Int) :
    IsBasis F (greedyBasis F w) := by
  rw [isBasis_iff_no_insert]
  refine ⟨greedyBasis_indep F w, ?_⟩
  intro e he
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (mem_sortedOrder w e)
  unfold greedyBasis at he ⊢
  rw [hsplit] at he ⊢
  have hdep_pre := greedyStep_not_mem_imp_dep F empty l₁ l₂ e he
  cases hins : F.indep (insert e (greedyStep F.indep empty (l₁ ++ e :: l₂))) with
  | false => rfl
  | true =>
    have hsub : Subset (insert e (greedyStep F.indep empty l₁))
        (insert e (greedyStep F.indep empty (l₁ ++ e :: l₂))) := by
      rw [greedyStep_append]
      intro x hx
      rcases (mem_insert_iff e _ x).mp hx with hxe | hxpre
      · rw [hxe]; exact mem_insert_self e _
      · exact subset_insert e _ x (subset_greedyStep F.indep _ (e :: l₂) x hxpre)
    have ht := F.indep_hereditary _ _ hins hsub
    rw [ht] at hdep_pre
    exact absurd hdep_pre (by decide)

/-! ## 3. Pillar 2A — Forward Direction: Greedy is Optimal for Every Matroid -/

private theorem nodup_getElem_inj {α : Type u} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have hmem : a ∈ xs := by
      have : a = xs[j]'hj' := heq
      rw [this]; exact List.getElem_mem hj'
    exact absurd hmem hnd.1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hmem : a ∈ xs := by
      have : xs[i]'hi' = a := heq
      rw [← this]; exact List.getElem_mem hi'
    exact absurd hmem hnd.1
  | a :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq)

/-- Split a list at an element `x` and locate its index in `l.filter p`. -/
private theorem mem_take_of_prefix {n : Nat} (p : Fin n → Bool)
    (l l₁ l₂ : List (Fin n)) (x y : Fin n) (hsplit : l = l₁ ++ x :: l₂)
    (hnd : l.Nodup) (hpx : p x = true) (hpy : p y = true) (hy : y ∈ l₁)
    (k : Nat) (hk : k < (l.filter p).length)
    (heq : (l.filter p)[k] = x) :
    y ∈ (l.filter p).take k := by
  have hfilt : l.filter p = l₁.filter p ++ x :: l₂.filter p := by
    rw [hsplit]; simp [List.filter_append, hpx]
  have hy_filt : y ∈ l₁.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
  have hnd_f : (l.filter p).Nodup := hnd.filter p
  have hlen_lt : (l₁.filter p).length < (l.filter p).length := by
    rw [hfilt, List.length_append, List.length_cons]; omega
  have hat_len : (l.filter p)[(l₁.filter p).length] = x := by
    simp [hfilt]
  have hk_eq : k = (l₁.filter p).length :=
    nodup_getElem_inj hnd_f hk hlen_lt (heq.trans hat_len.symm)
  rw [hk_eq, hfilt, List.take_left]
  exact hy_filt

/-- If `l` is sorted descending and `w x < w y` with `x, y ∈ l`, then splitting `l = l₁ ++ x :: l₂`
places `y ∈ l₁`. -/
private theorem mem_left_of_weight_gt {n : Nat} (w : Fin n → Int) {l₁ l₂ : List (Fin n)}
    {x y : Fin n} (hsort : IsSortedDesc w (l₁ ++ x :: l₂))
    (hy : y ∈ l₁ ++ x :: l₂) (hgt : w x < w y) : y ∈ l₁ := by
  rw [List.mem_append] at hy
  cases hy with
  | inl hy1 => exact hy1
  | inr hy2 =>
    have hle : w y ≤ w x := by
      cases hy2 with
      | head => exact Int.le_refl _
      | tail _ hy2' =>
        exact isSortedDesc_append_gt w (l₁ := l₁ ++ [x]) (l₂ := l₂)
          (by simpa [List.append_assoc] using hsort) x (by simp) y hy2'
    omega

/-- **Theorem 2A (Rado–Edmonds Forward Direction — All Integer Weights):**
For every finite matroid `M` on `Fin n`, every integer weight function `w : Fin n → Int`,
and every basis `B` of `M`, `weightSum w B ≤ weightSum w (greedyBasis M.toHereditaryFamily w)`. -/
theorem greedy_optimal_of_matroid {n : Nat} (M : FinMatroid n) (w : Fin n → Int)
    (B : FinSubset n) (hB : IsBasis M.toHereditaryFamily B) :
    weightSum w B ≤ weightSum w (greedyBasis M.toHereditaryFamily w) := by
  let G := greedyBasis M.toHereditaryFamily w
  have hG : IsBasis M.toHereditaryFamily G := greedyBasis_isBasis M.toHereditaryFamily w
  let ord := sortedOrder w
  have hord_nd : ord.Nodup := sortedOrder_nodup w
  have hord_cov : ∀ x : Fin n, x ∈ ord := mem_sortedOrder w
  have hord_sort : IsSortedDesc w ord := sortedOrder_sorted w
  let gList := ord.filter G.mem
  let bList := ord.filter B.mem
  have hg_nd : gList.Nodup := hord_nd.filter G.mem
  have hb_nd : bList.Nodup := hord_nd.filter B.mem
  have hg_len : gList.length = card G := filter_length_eq_card hord_nd hord_cov G
  have hb_len : bList.length = card B := filter_length_eq_card hord_nd hord_cov B
  have hcard_eq : card G = card B := basis_equicardinal M hG hB
  have hlen_eq : bList.length = gList.length := by omega
  have hwB : weightSum w B = listWeightSum w bList :=
    weightSum_eq_listWeightSum_of_perm w B hb_nd (fun x => by simp [bList, hord_cov x])
  have hwG : weightSum w G = listWeightSum w gList :=
    weightSum_eq_listWeightSum_of_perm w G hg_nd (fun x => by simp [gList, hord_cov x])
  rw [hwB, hwG]
  apply listWeightSum_le_of_pointwise w bList gList hlen_eq
  intro k hkb hkg
  if hle : w bList[k] ≤ w gList[k] then
    exact hle
  else
    -- Contradiction: augmentation between G_k = take k gList and B_{k+1} = take (k+1) bList!
    have hgt : w gList[k] < w bList[k] := by omega
    let gPre := gList.take k
    let bPre := bList.take (k + 1)
    let Gk := ofList gPre
    let Bk1 := ofList bPre
    have hGk_sub : Subset Gk G := by
      intro x hx
      have hmem : x ∈ gList := List.mem_of_mem_take ((mem_ofList_iff gPre x).mp hx)
      exact (List.mem_filter.mp hmem).2
    have hBk1_sub : Subset Bk1 B := by
      intro x hx
      have hmem : x ∈ bList := List.mem_of_mem_take ((mem_ofList_iff bPre x).mp hx)
      exact (List.mem_filter.mp hmem).2
    have hGk_ind : M.indep Gk = true := M.indep_hereditary _ _ hG.1 hGk_sub
    have hBk1_ind : M.indep Bk1 = true := M.indep_hereditary _ _ hB.1 hBk1_sub
    have hGk_card : card Gk = k := by
      rw [card_ofList_of_nodup hg_nd.take, List.length_take, Nat.min_eq_left (Nat.le_of_lt hkg)]
    have hBk1_card : card Bk1 = k + 1 := by
      rw [card_ofList_of_nodup hb_nd.take, List.length_take, Nat.min_eq_left hkb]
    have hlt_card : card Gk < card Bk1 := by omega
    obtain ⟨e, heBk1, heGk, hins_ind⟩ := M.indep_augment Gk Bk1 hGk_ind hBk1_ind hlt_card
    -- e ∈ bList.take (k + 1) implies w bList[k] ≤ w e, hence w gList[k] < w e!
    have he_bPre : e ∈ bPre := (mem_ofList_iff bPre e).mp heBk1
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem he_bPre
    have hj_le_k : j ≤ k := by
      have : j < (bList.take (k + 1)).length := hj_lt
      rw [List.length_take, Nat.min_eq_left hkb] at this
      omega
    have hj_bList : j < bList.length := Nat.lt_of_le_of_lt hj_le_k hkb
    have he_eq_bj : bList[j] = e := by
      have htake_get : (bList.take (k + 1))[j]'hj_lt = bList[j]'hj_bList := List.getElem_take
      exact htake_get.symm.trans hj_eq
    have hb_sort : IsSortedDesc w bList := isSortedDesc_filter w B.mem hord_sort
    have hwe_ge : w bList[k] ≤ w e := by
      rw [← he_eq_bj]
      exact isSortedDesc_getElem_le w hb_sort hj_bList hkb hj_le_k
    have hwe_gt_gk : w gList[k] < w e := by omega
    -- Split ord at gList[k] and at e: e appears strictly before gList[k] in ord!
    have hgk_mem_ord : gList[k] ∈ ord := (List.mem_filter.mp (List.getElem_mem hkg)).1
    have hgk_G : G.mem gList[k] = true := (List.mem_filter.mp (List.getElem_mem hkg)).2
    obtain ⟨p₁, p₂, hsplit_gk⟩ := List.append_of_mem hgk_mem_ord
    have he_in_p₁ : e ∈ p₁ :=
      mem_left_of_weight_gt w (hsplit_gk ▸ hord_sort) (hsplit_gk ▸ hord_cov e) hwe_gt_gk
    obtain ⟨q₁, q₂, hsplit_e⟩ := List.append_of_mem he_in_p₁
    -- Now ord = q₁ ++ e :: (q₂ ++ gList[k] :: p₂).
    have hord_e : ord = q₁ ++ e :: (q₂ ++ gList[k] :: p₂) := by
      rw [hsplit_gk, hsplit_e, List.append_assoc, List.cons_append]
    -- Every element in greedyStep M.indep empty q₁ is in G and in q₁ ⊆ p₁, hence in Gk!
    have hpre_sub_Gk : Subset (greedyStep M.indep empty q₁) Gk := by
      intro x hx
      have hxG : G.mem x = true := by
        show (greedyStep M.indep empty ord).mem x = true
        rw [hord_e, greedyStep_append]
        exact subset_greedyStep M.indep _ _ x hx
      have hxq₁ : x ∈ q₁ := by
        rcases greedyStep_mem_only_acc_or_list M.indep empty q₁ x hx with hem | hmem
        · simp [mem_empty] at hem
        · exact hmem
      have hxp₁ : x ∈ p₁ := by
        rw [hsplit_e]; exact List.mem_append_left _ hxq₁
      rw [mem_ofList_iff]
      exact mem_take_of_prefix G.mem ord p₁ p₂ gList[k] x hsplit_gk
        hord_nd hgk_G hxG hxp₁ k hkg rfl
    -- So insert e (greedyStep M.indep empty q₁) ⊆ insert e Gk is independent!
    have hpre_e_ind : M.indep (insert e (greedyStep M.indep empty q₁)) = true := by
      apply M.indep_hereditary _ _ hins_ind
      intro x hx
      rcases (mem_insert_iff e _ x).mp hx with hxe | hxpre
      · rw [hxe]; exact mem_insert_self e Gk
      · exact subset_insert e Gk x (hpre_sub_Gk x hxpre)
    -- Therefore greedy accepted e, so e ∈ G and e ∈ p₁, so e ∈ Gk! Contradiction!
    have heG : G.mem e = true := by
      show (greedyStep M.indep empty ord).mem e = true
      rw [hord_e, greedyStep_append]
      simp only [greedyStep, hpre_e_ind, ↓reduceIte]
      exact subset_greedyStep M.indep _ _ e (mem_insert_self e _)
    have he_take := mem_take_of_prefix G.mem ord p₁ p₂ gList[k] e hsplit_gk
      hord_nd hgk_G heG he_in_p₁ k hkg rfl
    have he_Gk_true : Gk.mem e = true := (mem_ofList_iff gPre e).mpr he_take
    rw [he_Gk_true] at heGk
    exact absurd heGk (by decide)

/-- Corollary: for any nonnegative integer weights `w ≥ 0`, `greedyBasis` maximizes weight
over ALL independent sets `I` of `M`. -/
theorem greedy_nonneg_optimal_of_matroid {n : Nat} (M : FinMatroid n) (w : Fin n → Int)
    (hw : ∀ e : Fin n, 0 ≤ w e) (I : FinSubset n) (hI : M.indep I = true) :
    weightSum w I ≤ weightSum w (greedyBasis M.toHereditaryFamily w) := by
  obtain ⟨B, hIB, hB⟩ := exists_basis_superset M.toHereditaryFamily I hI
  exact Int.le_trans (weightSum_mono_of_nonneg hw hIB) (greedy_optimal_of_matroid M w B hB)

/-- Corollary: for ARBITRARY signed integer weights `w : Fin n → Int`, `greedyPos` maximizes
weight over ALL independent sets `I` of `M`. -/
theorem greedy_pos_optimal_of_matroid {n : Nat} (M : FinMatroid n) (w : Fin n → Int)
    (I : FinSubset n) (hI : M.indep I = true) :
    weightSum w I ≤ weightSum w (greedyPos M.toHereditaryFamily w) := by
  -- Define clamped nonnegative weight w'(e) = max(w e, 0).
  let w' : Fin n → Int := fun e => if 0 < w e then w e else 0
  have hw'_nonneg : ∀ e : Fin n, 0 ≤ w' e := by
    intro e; dsimp only [w']; split <;> omega
  -- Prove greedyPos M w has the same w'-weight as greedyBasis M w' by running greedy on M restricted to {e | 0 < w e}!
  let posSet : FinSubset n := ⟨fun e => decide (0 < w e)⟩
  let Mpos : FinMatroid n := {
    indep := fun A => M.indep A && subsetBool A posSet
    indep_empty := by
      rw [Bool.and_eq_true]
      exact ⟨M.indep_empty, (subsetBool_eq_true_iff empty posSet).mpr (empty_subset posSet)⟩
    indep_hereditary := by
      intro A B hB hAB
      rw [Bool.and_eq_true] at hB ⊢
      exact ⟨M.indep_hereditary A B hB.1 hAB,
        (subsetBool_eq_true_iff A posSet).mpr (subset_trans hAB ((subsetBool_eq_true_iff B posSet).mp hB.2))⟩
    indep_augment := by
      intro A B hA hB hlt
      rw [Bool.and_eq_true] at hA hB
      obtain ⟨e, heB, heA, hins⟩ := M.indep_augment A B hA.1 hB.1 hlt
      refine ⟨e, heB, heA, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨hins, (subsetBool_eq_true_iff _ posSet).mpr
        (insert_subset_iff.mpr ⟨(subsetBool_eq_true_iff B posSet).mp hB.2 e heB,
          (subsetBool_eq_true_iff A posSet).mp hA.2⟩)⟩
  }
  -- Show greedyStep M.indep empty ((sortedOrder w).filter posSet.mem) = greedyBasis Mpos w!
  have hgreedy_eq : ∀ (acc : FinSubset n) (l : List (Fin n)),
      Subset acc posSet →
      greedyStep Mpos.indep acc l = greedyStep M.indep acc (l.filter posSet.mem) := by
    intro acc l
    induction l generalizing acc with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hacc
      simp only [greedyStep, List.filter_cons]
      cases he : posSet.mem e with
      | false =>
        have hnot_sub : subsetBool (insert e acc) posSet = false := by
          cases h : subsetBool (insert e acc) posSet with
          | false => rfl
          | true =>
            have h1 := (subsetBool_eq_true_iff _ posSet).mp h e (mem_insert_self e acc)
            rw [he] at h1; exact absurd h1 (by decide)
        have hmpos : Mpos.indep (insert e acc) = false := by
          change (M.indep (insert e acc) && subsetBool (insert e acc) posSet) = false
          rw [hnot_sub]; simp
        simp only [hmpos, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hacc
      | true =>
        have hsub_ins : subsetBool (insert e acc) posSet = true :=
          (subsetBool_eq_true_iff _ posSet).mpr (insert_subset_iff.mpr ⟨he, hacc⟩)
        have hmpos : Mpos.indep (insert e acc) = M.indep (insert e acc) := by
          change (M.indep (insert e acc) && subsetBool (insert e acc) posSet) = M.indep (insert e acc)
          rw [hsub_ins, Bool.and_true]
        simp only [hmpos, ↓reduceIte, greedyStep]
        cases M.indep (insert e acc) with
        | true =>
          simp only [↓reduceIte]
          exact ih (insert e acc) (insert_subset_iff.mpr ⟨he, hacc⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih acc hacc
  have hpos_eq : greedyPos M.toHereditaryFamily w = greedyBasis Mpos.toHereditaryFamily w :=
    (hgreedy_eq empty (sortedOrder w) (empty_subset posSet)).symm
  -- Restrict I to Ipos = I ∩ posSet: Mpos.indep Ipos = true, and weightSum w I ≤ weightSum w Ipos!
  let Ipos := inter I posSet
  have hIpos_ind : Mpos.indep Ipos = true := by
    change (M.indep Ipos && subsetBool Ipos posSet) = true
    rw [Bool.and_eq_true]
    exact ⟨M.indep_hereditary _ _ hI (inter_subset_left I posSet),
      (subsetBool_eq_true_iff _ posSet).mpr (inter_subset_right I posSet)⟩
  have hI_le_Ipos : weightSum w I ≤ weightSum w Ipos := by
    have haux : ∀ (l : List (Fin n)),
        listWeightSum w (l.filter I.mem) ≤ listWeightSum w (l.filter Ipos.mem) := by
      intro l
      induction l with
      | nil => exact Int.le_refl 0
      | cons x xs ih =>
        simp only [List.filter_cons]
        have hmem_ip : Ipos.mem x = (I.mem x && decide (0 < w x)) := rfl
        rw [hmem_ip]
        cases hIx : I.mem x with
        | false => simpa using ih
        | true =>
          by_cases hwx : 0 < w x
          · simp only [hwx, decide_true, Bool.and_true, ↓reduceIte, listWeightSum_cons]
            omega
          · simp only [hwx, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, listWeightSum_cons]
            omega
    exact haux (finList n)
  -- Extend Ipos to a basis B of Mpos; all elements of B \ Ipos have positive weight!
  obtain ⟨B, hIposB, hB⟩ := exists_basis_superset Mpos.toHereditaryFamily Ipos hIpos_ind
  have hB_pos : Subset B posSet :=
    (subsetBool_eq_true_iff B posSet).mp ((Bool.and_eq_true _ _).mp hB.1).2
  have hIpos_le_B : weightSum w Ipos ≤ weightSum w B := by
    have haux : ∀ (l : List (Fin n)),
        listWeightSum w (l.filter Ipos.mem) ≤ listWeightSum w (l.filter B.mem) := by
      intro l
      induction l with
      | nil => exact Int.le_refl 0
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hIp : Ipos.mem x with
        | true =>
          have hBx := hIposB x hIp
          simp only [hBx, ↓reduceIte, listWeightSum_cons]
          omega
        | false =>
          cases hBx : B.mem x with
          | false => simpa using ih
          | true =>
            have hpx : 0 < w x := decide_eq_true_eq.mp (hB_pos x hBx)
            simp only [Bool.false_eq_true, ↓reduceIte, listWeightSum_cons]
            omega
    exact haux (finList n)
  have hB_le_G : weightSum w B ≤ weightSum w (greedyBasis Mpos.toHereditaryFamily w) :=
    greedy_optimal_of_matroid Mpos w B hB
  rw [hpos_eq]
  omega

/-! ## 4. Pillar 2B — Converse Direction: Explicit `{0, 2, 3}` Counterexample & Exact IFF -/

/-- Minimal-difference reduction: any counterexample `(I, J)` to augmentation `(I3)`
constructively reduces to a counterexample `(I', J')` with `card (sdiff I' J') = 1`. -/
private theorem reduce_augment_failure_aux {n : Nat} (F : HereditaryFamily n) :
    ∀ (k : Nat) (I J : FinSubset n),
      card (sdiff I J) ≤ k →
      F.indep I = true → F.indep J = true → card I < card J →
      (∀ e : Fin n, J.mem e = true → I.mem e = false → F.indep (insert e I) = false) →
      ∃ I' J' : FinSubset n,
        F.indep I' = true ∧ F.indep J' = true ∧ card I' < card J' ∧
        card (sdiff I' J') = 1 ∧
        (∀ e : Fin n, J'.mem e = true → I'.mem e = false → F.indep (insert e I') = false)
  | 0, I, J, hk, _, hJ, hlt, hfail => by
    have h0 : card (sdiff I J) = 0 := Nat.eq_zero_of_le_zero hk
    have hsub : Subset I J := by
      intro x hxI
      cases hxJ : J.mem x with
      | true => rfl
      | false =>
        have hm : (sdiff I J).mem x = true := (mem_sdiff_iff I J x).mpr ⟨hxI, hxJ⟩
        rw [(card_eq_zero_iff _).mp h0] at hm
        simp [mem_empty] at hm
    obtain ⟨e, heJ, heI⟩ := exists_mem_sdiff_of_card_lt hlt
    have hins : F.indep (insert e I) = true :=
      F.indep_hereditary _ _ hJ (insert_subset_iff.mpr ⟨heJ, hsub⟩)
    have hbad := hfail e heJ heI
    rw [hins] at hbad
    exact absurd hbad (by decide)
  | k + 1, I, J, hk, hI, hJ, hlt, hfail => by
    if h1 : card (sdiff I J) = 1 then
      exact ⟨I, J, hI, hJ, hlt, h1, hfail⟩
    else if h0 : card (sdiff I J) = 0 then
      exact reduce_augment_failure_aux F 0 I J (Nat.le_of_eq h0) hI hJ hlt hfail
    else
      obtain ⟨x, hx⟩ := exists_mem_of_card_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨hxI, hxJ⟩ := (mem_sdiff_iff I J x).mp hx
      let I' := erase x I
      have hI'_ind : F.indep I' = true := F.indep_hereditary _ _ hI (erase_subset x I)
      have hI'_card : card I' + 1 = card I := card_erase_of_mem hxI
      have hsd_I' : sdiff I' J = erase x (sdiff I J) := by
        ext z; simp only [I', mem_sdiff, mem_erase]
        by_cases hz : z = x <;> simp [hz]
      have hsd_I'_card : card (sdiff I' J) ≤ k := by
        rw [hsd_I']; have := card_erase_of_mem hx; omega
      if hfail' : ∀ y : Fin n, J.mem y = true → I'.mem y = false → F.indep (insert y I') = false then
        exact reduce_augment_failure_aux F k I' J hsd_I'_card hI'_ind hJ (by omega) hfail'
      else
        obtain ⟨y, hy⟩ := exists_of_not_forall_fin hfail'
        have hyJ : J.mem y = true := by
          cases h : J.mem y with
          | true => rfl
          | false => exact absurd (fun h1 => by rw [h] at h1; exact absurd h1 (by decide)) hy
        have hyI' : I'.mem y = false := by
          cases h : I'.mem y with
          | false => rfl
          | true => exact absurd (fun _ h2 => by rw [h] at h2; exact absurd h2 (by decide)) hy
        have hne_yx : y ≠ x := by
          intro h; subst h; rw [hyJ] at hxJ; exact absurd hxJ (by decide)
        have hyI : I.mem y = false := by
          have : I'.mem y = I.mem y := mem_erase_of_ne hne_yx I
          rw [this] at hyI'; exact hyI'
        have hI''_ind : F.indep (insert y I') = true := by
          cases h : F.indep (insert y I') with
          | true => rfl
          | false => exact absurd (fun _ _ => h) hy
        let I'' := insert y I'
        have hI''_card : card I'' = card I := by
          dsimp only [I'']; rw [card_insert_of_not_mem hyI']; exact hI'_card
        have hsd_I'' : sdiff I'' J = erase x (sdiff I J) := by
          ext z; simp only [I'', I', mem_sdiff, mem_insert, mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hxJ, Ne.symm hne_yx]
          · by_cases hzy : z = y
            · subst hzy; simp [hyJ]
            · simp [hzx, hzy]
        have hsd_I''_card : card (sdiff I'' J) ≤ k := by
          rw [hsd_I'']; have := card_erase_of_mem hx; omega
        if hfail'' : ∀ z : Fin n, J.mem z = true → I''.mem z = false → F.indep (insert z I'') = false then
          exact reduce_augment_failure_aux F k I'' J hsd_I''_card hI''_ind hJ (by omega) hfail''
        else
          obtain ⟨z, hz⟩ := exists_of_not_forall_fin hfail''
          have hzJ : J.mem z = true := by
            cases h : J.mem z with
            | true => rfl
            | false => exact absurd (fun h1 => by rw [h] at h1; exact absurd h1 (by decide)) hz
          have hzI'' : I''.mem z = false := by
            cases h : I''.mem z with
            | false => rfl
            | true => exact absurd (fun _ h2 => by rw [h] at h2; exact absurd h2 (by decide)) hz
          have hJ'_ind : F.indep (insert z I'') = true := by
            cases h : F.indep (insert z I'') with
            | true => rfl
            | false => exact absurd (fun _ _ => h) hz
          let J' := insert z I''
          have hJ'_card : card J' = card I + 1 := by
            dsimp only [J']; rw [card_insert_of_not_mem hzI'', hI''_card]
          have hne_zx : z ≠ x := by
            intro h; subst h; rw [hzJ] at hxJ; exact absurd hxJ (by decide)
          have hsd_IJ' : sdiff I J' = singleton x := by
            ext u
            simp only [J', I'', I', mem_sdiff, mem_insert, mem_erase, mem_singleton]
            by_cases hux : u = x
            · subst hux; simp [hxI, Ne.symm hne_zx, Ne.symm hne_yx]
            · by_cases huz : u = z
              · subst huz; simp [hux]
              · by_cases huy : u = y
                · subst huy; simp [hux, huz]
                · cases I.mem u <;> simp [hux, huz, huy]
          refine ⟨I, J', hI, hJ'_ind, by omega, by rw [hsd_IJ', card_singleton], ?_⟩
          intro e heJ' heI
          have heJ : J.mem e = true := by
            simp only [J', I'', I', mem_insert_iff, mem_erase_iff] at heJ'
            rcases heJ' with rfl | rfl | ⟨_, heI'⟩
            · exact hzJ
            · exact hyJ
            · rw [heI'] at heI; exact absurd heI (by decide)
          exact hfail e heJ heI

/-- Helper: split a descending-sorted list into a prefix of elements with `w x = hi` and a suffix
with `w x < hi`. -/
private theorem split_sorted_by_threshold {n : Nat} (w : Fin n → Int) (t : Int) :
    ∀ (l : List (Fin n)), IsSortedDesc w l →
      ∃ l₁ l₂ : List (Fin n), l = l₁ ++ l₂ ∧
        (∀ x ∈ l₁, t ≤ w x) ∧ (∀ x ∈ l₂, w x < t)
  | [], _ => ⟨[], [], rfl, And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)⟩
  | a :: xs, ⟨ha, hxs⟩ => by
    if h : t ≤ w a then
      obtain ⟨l₁, l₂, heq, h1, h2⟩ := split_sorted_by_threshold w t xs hxs
      refine ⟨a :: l₁, l₂, by rw [heq]; rfl, ?_, h2⟩
      intro x hx
      cases hx with
      | head => exact h
      | tail _ hx' => exact h1 x hx'
    else
      refine ⟨[], a :: xs, rfl, And.intro (fun _ hx => nomatch hx) ?_⟩
      intro x hx
      cases hx with
      | head => omega
      | tail _ hx' => have := ha x hx'; omega

/-- Helper: if `F.indep I = true` and `acc ⊆ I` and every element of `l` is in `I`, then greedy
accepts every element of `l`. -/
private theorem greedyStep_accepts_all_of_subset {n : Nat} (F : HereditaryFamily n)
    (I : FinSubset n) (hI : F.indep I = true) :
    ∀ (l : List (Fin n)) (acc : FinSubset n),
      Subset acc I → (∀ x ∈ l, I.mem x = true) →
      greedyStep F.indep acc l = union acc (ofList l)
  | [], acc, _, _ => by ext x; simp [greedyStep, ofList]
  | e :: rest, acc, hacc, hl => by
    have heI : I.mem e = true := hl e (List.Mem.head _)
    have hins_sub : Subset (insert e acc) I := insert_subset_iff.mpr ⟨heI, hacc⟩
    have hins_ind : F.indep (insert e acc) = true := F.indep_hereditary _ _ hI hins_sub
    simp only [greedyStep, hins_ind, ↓reduceIte]
    rw [greedyStep_accepts_all_of_subset F I hI rest (insert e acc) hins_sub
      (fun x hx => hl x (List.Mem.tail _ hx))]
    ext x
    simp only [mem_union, mem_insert, ofList, List.elem_cons]
    by_cases hx : x = e
    · subst hx; simp only [↓reduceIte, fin_beq_self, Bool.true_or, Bool.or_true]
    · simp only [hx, ↓reduceIte, fin_beq_ne hx]

/-- Helper: if every element `e ∈ l` cannot be inserted into `acc`, greedy leaves `acc` unchanged. -/
private theorem greedyStep_rejects_all {n : Nat} (indep : FinSubset n → Bool) (acc : FinSubset n) :
    ∀ (l : List (Fin n)), (∀ e ∈ l, indep (insert e acc) = false) →
      greedyStep indep acc l = acc
  | [], _ => rfl
  | e :: rest, hrej => by
    have he := hrej e (List.Mem.head _)
    simp only [greedyStep, he, Bool.false_eq_true, ↓reduceIte]
    exact greedyStep_rejects_all indep acc rest (fun x hx => hrej x (List.Mem.tail _ hx))

/-- Helper: if every element in `l` has weight `0`, greedy preserves total weight. -/
private theorem weightSum_greedyStep_zero_weights {n : Nat} (indep : FinSubset n → Bool)
    (w : Fin n → Int) :
    ∀ (l : List (Fin n)) (acc : FinSubset n), (∀ e ∈ l, w e = 0) →
      weightSum w (greedyStep indep acc l) = weightSum w acc
  | [], acc, _ => rfl
  | e :: rest, acc, hw0 => by
    have hwe : w e = 0 := hw0 e (List.Mem.head _)
    simp only [greedyStep]
    split
    · rw [weightSum_greedyStep_zero_weights indep w rest (insert e acc)
        (fun x hx => hw0 x (List.Mem.tail _ hx))]
      cases he : acc.mem e with
      | true => rw [insert_eq_of_mem he]
      | false => rw [weightSum_insert_of_not_mem w he, hwe, Int.zero_add]
    · exact weightSum_greedyStep_zero_weights indep w rest acc
        (fun x hx => hw0 x (List.Mem.tail _ hx))

/-- **Explicit `{0, 2, 3}`-Valued Witness Theorem:**
If a nonempty hereditary family `F` violates `(I3)`, there constructively exists an explicit
`{0, 2, 3}`-valued weight function `w : Fin n → Int` and a basis `B` of `F` such that
`weightSum w (greedyBasis F w) < weightSum w B` (and an independent `J` with `weightSum w (greedyBasis F w) < weightSum w J`). -/
theorem exists_023_counterexample_of_not_augment {n : Nat} (F : HereditaryFamily n)
    (I₀ J₀ : FinSubset n) (hI₀ : F.indep I₀ = true) (hJ₀ : F.indep J₀ = true)
    (hlt₀ : card I₀ < card J₀)
    (hfail₀ : ∀ e : Fin n, J₀.mem e = true → I₀.mem e = false → F.indep (insert e I₀) = false) :
    ∃ (w : Fin n → Int),
      (∀ e : Fin n, w e = 0 ∨ w e = 2 ∨ w e = 3) ∧
      ∃ (B : FinSubset n), IsBasis F B ∧ weightSum w (greedyBasis F w) < weightSum w B := by
  obtain ⟨I, J, hI, hJ, hlt, hsd1, hfail⟩ :=
    reduce_augment_failure_aux F (card (sdiff I₀ J₀)) I₀ J₀ (Nat.le_refl _) hI₀ hJ₀ hlt₀ hfail₀
  let w : Fin n → Int := fun e => if I.mem e then 3 else if J.mem e then 2 else 0
  have hw_vals : ∀ e : Fin n, w e = 0 ∨ w e = 2 ∨ w e = 3 := by
    intro e; dsimp only [w]
    cases I.mem e <;> cases J.mem e <;> simp
  have hw_nonneg : ∀ e : Fin n, 0 ≤ w e := by
    intro e; rcases hw_vals e with h | h | h <;> omega
  -- Split sortedOrder w into l3 (weight 3 = I), l2 (weight 2 = J \ I), l0 (weight 0 = outside I ∪ J)!
  obtain ⟨l3, l20, hsplit1, hl3_ge, hl20_lt⟩ :=
    split_sorted_by_threshold w 3 (sortedOrder w) (sortedOrder_sorted w)
  have hl20_sort : IsSortedDesc w l20 := by
    have hsort := sortedOrder_sorted w
    rw [hsplit1] at hsort
    have aux : ∀ (a b : List (Fin n)), IsSortedDesc w (a ++ b) → IsSortedDesc w b := by
      intro a b
      induction a with
      | nil => exact id
      | cons _ xs ih => intro h; exact ih h.2
    exact aux l3 l20 hsort
  obtain ⟨l2, l0, hsplit2, hl2_ge, hl0_lt⟩ :=
    split_sorted_by_threshold w 2 l20 hl20_sort
  -- Characterize l3, l2, l0:
  have hl3_in_I : ∀ e ∈ l3, I.mem e = true := by
    intro e he
    have hge := hl3_ge e he
    dsimp only [w] at hge
    cases h : I.mem e with
    | true => rfl
    | false =>
      rw [h] at hge
      cases h2 : J.mem e <;> simp [h2] at hge <;> omega
  have hI_in_l3 : ∀ e : Fin n, I.mem e = true → e ∈ l3 := by
    intro e heI
    have hmem := mem_sortedOrder w e
    rw [hsplit1, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · have hlt3 := hl20_lt e h2
      have hw3 : w e = 3 := by simp [w, heI]
      omega
  have hl2_in_JI : ∀ e ∈ l2, J.mem e = true ∧ I.mem e = false := by
    intro e he
    have hlt3 := hl20_lt e (by rw [hsplit2]; exact List.mem_append_left l0 he)
    have hge2 := hl2_ge e he
    dsimp only [w] at hlt3 hge2
    cases h1 : I.mem e with
    | true => rw [h1] at hlt3; simp at hlt3
    | false =>
      rw [h1] at hge2
      cases h2 : J.mem e with
      | true => exact ⟨rfl, rfl⟩
      | false => rw [h2] at hge2; simp at hge2
  have hl0_zero : ∀ e ∈ l0, w e = 0 := by
    intro e he
    have hlt2 := hl0_lt e he
    rcases hw_vals e with h | h | h <;> omega
  -- Evaluate greedyBasis F w on l3 ++ l2 ++ l0!
  have hgreedy_l3 : greedyStep F.indep empty l3 = I := by
    rw [greedyStep_accepts_all_of_subset F I hI l3 empty (empty_subset I) hl3_in_I]
    ext x
    simp only [mem_union, mem_empty, Bool.false_or, ofList]
    cases hx : I.mem x with
    | true => simp [hI_in_l3 x hx]
    | false =>
      cases hmem : l3.elem x with
      | false => rfl
      | true =>
        have hxI := hl3_in_I x ((mem_ofList_iff l3 x).mp hmem)
        rw [hxI] at hx; exact absurd hx (by decide)
  have hgreedy_l2 : greedyStep F.indep I l2 = I := by
    apply greedyStep_rejects_all
    intro e he
    obtain ⟨heJ, heI⟩ := hl2_in_JI e he
    exact hfail e heJ heI
  have hwG : weightSum w (greedyBasis F w) = weightSum w I := by
    unfold greedyBasis
    rw [hsplit1, hsplit2, greedyStep_append, hgreedy_l3, greedyStep_append, hgreedy_l2]
    exact weightSum_greedyStep_zero_weights F.indep w l0 I hl0_zero
  -- Compute exact weightSum w I and weightSum w J!
  have hwI : weightSum w I = Int.ofNat (card I) * 3 := by
    have hcongr : ∀ (l : List (Fin n)),
        listWeightSum w (l.filter I.mem) = listWeightSum (fun _ => 3) (l.filter I.mem) := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hIx : I.mem x with
        | false => simpa using ih
        | true =>
          simp only [↓reduceIte, listWeightSum_cons, ih]
          have hwx : w x = 3 := by simp [w, hIx]
          rw [hwx]
    show listWeightSum w ((finList n).filter I.mem) = Int.ofNat (card I) * 3
    rw [hcongr (finList n)]
    exact weightSum_const 3 I
  have hwJ : weightSum w J = Int.ofNat (card (inter I J)) * 3 + Int.ofNat (card (sdiff J I)) * 2 := by
    have hdisj : inter (inter I J) (sdiff J I) = empty := by
      ext x; simp only [mem_inter, mem_sdiff, mem_empty]; cases I.mem x <;> cases J.mem x <;> rfl
    have hunion : union (inter I J) (sdiff J I) = J := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; cases I.mem x <;> cases J.mem x <;> rfl
    have hwJ_split := weightSum_union_disjoint w hdisj
    rw [hunion] at hwJ_split
    rw [hwJ_split]
    have h1 : weightSum w (inter I J) = Int.ofNat (card (inter I J)) * 3 := by
      have hc : ∀ (l : List (Fin n)),
          listWeightSum w (l.filter (inter I J).mem) = listWeightSum (fun _ => 3) (l.filter (inter I J).mem) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases h : (inter I J).mem x with
          | false => simpa using ih
          | true =>
            have hxI : I.mem x = true := ((mem_inter_iff I J x).mp h).1
            simp only [↓reduceIte, listWeightSum_cons, ih]
            have hwx : w x = 3 := by simp [w, hxI]
            rw [hwx]
      show listWeightSum w ((finList n).filter (inter I J).mem) = Int.ofNat (card (inter I J)) * 3
      rw [hc (finList n)]; exact weightSum_const 3 (inter I J)
    have h2 : weightSum w (sdiff J I) = Int.ofNat (card (sdiff J I)) * 2 := by
      have hc : ∀ (l : List (Fin n)),
          listWeightSum w (l.filter (sdiff J I).mem) = listWeightSum (fun _ => 2) (l.filter (sdiff J I).mem) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases h : (sdiff J I).mem x with
          | false => simpa using ih
          | true =>
            obtain ⟨hxJ, hxI⟩ := (mem_sdiff_iff J I x).mp h
            simp only [↓reduceIte, listWeightSum_cons, ih]
            have hwx : w x = 2 := by simp [w, hxI, hxJ]
            rw [hwx]
      show listWeightSum w ((finList n).filter (sdiff J I).mem) = Int.ofNat (card (sdiff J I)) * 2
      rw [hc (finList n)]; exact weightSum_const 2 (sdiff J I)
    rw [h1, h2]
  have hcardI : card (sdiff I J) + card (inter I J) = card I := card_sdiff_add_card_inter I J
  have hcardJ : card (sdiff J I) + card (inter J I) = card J := card_sdiff_add_card_inter J I
  rw [inter_comm J I] at hcardJ
  -- Since card (sdiff I J) = 1 and card I < card J, card (sdiff J I) ≥ 2, so w(J) ≥ w(I) + 1!
  have hsd2 : 2 ≤ card (sdiff J I) := by omega
  have hI_eq : card I = card (inter I J) + 1 := by omega
  have hw_strict : weightSum w (greedyBasis F w) < weightSum w J := by
    rw [hwG, hwI, hwJ, hI_eq]
    have h1 : Int.ofNat (card (inter I J) + 1) = Int.ofNat (card (inter I J)) + 1 := rfl
    have h2 : (2 : Int) ≤ Int.ofNat (card (sdiff J I)) := Int.ofNat_le.mpr hsd2
    rw [h1]
    omega
  obtain ⟨B, hJB, hB⟩ := exists_basis_superset F J hJ
  have hJB_w : weightSum w J ≤ weightSum w B := weightSum_mono_of_nonneg hw_nonneg hJB
  exact ⟨w, hw_vals, B, hB, Int.lt_of_lt_of_le hw_strict hJB_w⟩

/-- **Theorem 2B (Rado–Edmonds Converse Direction):**
If `greedyBasis F w` achieves maximum basis weight for all `{0, 2, 3}`-valued weights `w`,
then `F` satisfies `(I3)` augmentation! -/
theorem matroid_of_greedy_optimal {n : Nat} (F : HereditaryFamily n)
    (hopt : ∀ w : Fin n → Int, (∀ e : Fin n, w e = 0 ∨ w e = 2 ∨ w e = 3) →
      ∀ B : FinSubset n, IsBasis F B → weightSum w B ≤ weightSum w (greedyBasis F w)) :
    ∀ I J : FinSubset n, F.indep I = true → F.indep J = true → card I < card J →
      ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ F.indep (insert e I) = true := by
  intro I J hI hJ hlt
  if hex : ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ F.indep (insert e I) = true then
    exact hex
  else
    have hfail : ∀ e : Fin n, J.mem e = true → I.mem e = false → F.indep (insert e I) = false := by
      intro e heJ heI
      cases h : F.indep (insert e I) with
      | false => rfl
      | true => exact absurd ⟨e, heJ, heI, h⟩ hex
    obtain ⟨w, hw023, B, hB, hstrict⟩ :=
      exists_023_counterexample_of_not_augment F I J hI hJ hlt hfail
    have hle := hopt w hw023 B hB
    omega

/-- Construct a `FinMatroid n` directly from a hereditary family on which greedy is optimal. -/
def finMatroidOfGreedyOptimal {n : Nat} (F : HereditaryFamily n)
    (hopt : ∀ w : Fin n → Int, (∀ e : Fin n, w e = 0 ∨ w e = 2 ∨ w e = 3) →
      ∀ B : FinSubset n, IsBasis F B → weightSum w B ≤ weightSum w (greedyBasis F w)) :
    FinMatroid n :=
  { F with indep_augment := matroid_of_greedy_optimal F hopt }

/-- **THEOREM 2 (Universal Rado–Edmonds Greedy Characterization — Exact IFF):**
A nonempty hereditary family `F` on `Fin n` satisfies the matroid augmentation axiom `(I3)`
IF AND ONLY IF the greedy algorithm outputs a maximum-weight basis for EVERY integer weight
function `w : Fin n → Int`. -/
theorem rado_edmonds_greedy_iff_matroid {n : Nat} (F : HereditaryFamily n) :
    (∀ w : Fin n → Int, ∀ B : FinSubset n, IsBasis F B →
        weightSum w B ≤ weightSum w (greedyBasis F w)) ↔
    (∀ I J : FinSubset n, F.indep I = true → F.indep J = true → card I < card J →
        ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ F.indep (insert e I) = true) := by
  constructor
  · intro hopt
    exact matroid_of_greedy_optimal F (fun w _ B hB => hopt w B hB)
  · intro haug w B hB
    let M : FinMatroid n := { F with indep_augment := haug }
    exact greedy_optimal_of_matroid M w B hB

/-- **Rado–Edmonds Exact IFF (Independent Sets & Nonnegative Weights):**
A nonempty hereditary family `F` on `Fin n` is a matroid IF AND ONLY IF `greedyBasis F w`
achieves maximum weight over ALL independent sets for EVERY nonnegative integer weight function `w`. -/
theorem rado_edmonds_greedy_indep_iff_matroid {n : Nat} (F : HereditaryFamily n) :
    (∀ w : Fin n → Int, (∀ e : Fin n, 0 ≤ w e) → ∀ I : FinSubset n, F.indep I = true →
        weightSum w I ≤ weightSum w (greedyBasis F w)) ↔
    (∀ I J : FinSubset n, F.indep I = true → F.indep J = true → card I < card J →
        ∃ e : Fin n, J.mem e = true ∧ I.mem e = false ∧ F.indep (insert e I) = true) := by
  constructor
  · intro hopt
    apply matroid_of_greedy_optimal F
    intro w hw023 B hB
    have hnn : ∀ e : Fin n, 0 ≤ w e := fun e => by rcases hw023 e with h | h | h <;> omega
    exact hopt w hnn B hB.1
  · intro haug w hnn I hI
    let M : FinMatroid n := { F with indep_augment := haug }
    exact greedy_nonneg_optimal_of_matroid M w hnn I hI

end UniversalMatroid
