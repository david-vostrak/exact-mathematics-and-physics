-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ExtremalSetTheory/PosetLubell.lean
  Pillar 4: Universal Poset Chain-Partition Positivity & Forbidden Subposet Theory
  - Universal Poset Chain-Weighting / Lubell Function Soundness (all weights w, scale D, bound B)
  - Exact Erdős (1945) r-Chain-Free Theorem (both LYM form and exact top-r binomial sum + witness)
  - Weak Butterfly-Free (B-Free) sharp Lubell <= 3 theorem + unique min/max structure + witness
  - Weak Diamond-Free (D_2-Free) sharp Lubell <= 5/2 theorem (2 * lymSum <= 5 * n!) + witness
  100% Choice-free Init-only pure-Nat proofs.
-/

import ExtremalSetTheory.ErdosKoRado

namespace ExtremalSetTheory

/-! ### Section A: Universal Poset Chain-Weighting / Lubell Function Soundness -/

/-- Total weight of family members lying on maximal chain pi. -/
def chainWeightSum (n : Nat) (F : List Nat) (w : Nat → Nat) (π : List Nat) : Nat :=
  listSum (F.filter (fun A => onChain n A π)) w

/-- Weighted LYM sum: sum_{A in F} w(A) * |A|! * (n - |A|)!. -/
def weightedLymSum (n : Nat) (F : List Nat) (w : Nat → Nat) : Nat :=
  listSum F (fun A => w A * (fact (card n A) * fact (n - card n A)))

/-- Weighted double-counting identity over all n! maximal chains. -/
theorem weightedLymSum_eq_chain_sum (n : Nat) (F : List Nat) (w : Nat → Nat) :
    weightedLymSum n F w = listSum (perms (List.range n)) (chainWeightSum n F w) := by
  unfold weightedLymSum chainWeightSum
  calc
    listSum F (fun A => w A * (fact (card n A) * fact (n - card n A)))
        = listSum F (fun A => w A * (perms (List.range n)).countP (onChain n A)) := by
          apply listSum_congr
          intro A _
          rw [count_perms_onChain]
    _ = listSum F (fun A => w A * listSum (perms (List.range n)) (fun π => if onChain n A π then 1 else 0)) := by
          apply listSum_congr
          intro A _
          rw [listSum_indicator]
    _ = listSum F (fun A => listSum (perms (List.range n)) (fun π => if onChain n A π then w A else 0)) := by
          apply listSum_congr
          intro A _
          rw [listSum_mul_left]
          apply listSum_congr
          intro π _
          cases onChain n A π <;> simp
    _ = listSum (perms (List.range n)) (fun π => listSum F (fun A => if onChain n A π then w A else 0)) :=
          listSum_swap F (perms (List.range n)) _
    _ = listSum (perms (List.range n)) (fun π => listSum (F.filter (fun A => onChain n A π)) w) := by
          apply listSum_congr
          intro π _
          exact (listSum_filter_eq_if F (fun A => onChain n A π) w).symm

/-- Universal Poset Chain-Weighting / Lubell Function Soundness:
    If sum_{A in F cap C} w(A) <= B on every maximal chain C of B_n, then
      sum_{A in F} w(A) * |A|! * (n - |A|)! <= B * n!. -/
theorem universal_poset_lubell_soundness (n : Nat) (F : List Nat) (w : Nat → Nat) (B : Nat)
    (hchain : ∀ π ∈ perms (List.range n), chainWeightSum n F w π ≤ B) :
    weightedLymSum n F w ≤ B * fact n := by
  rw [weightedLymSum_eq_chain_sum]
  calc
    listSum (perms (List.range n)) (chainWeightSum n F w)
        ≤ listSum (perms (List.range n)) (fun _ => B) := by
          apply listSum_le_listSum
          intro π hπ
          exact hchain π hπ
    _ = (perms (List.range n)).length * B := listSum_const _ B
    _ = B * fact n := by rw [perms_range_length, Nat.mul_comm]

/-- Fractional (D-scaled) Lubell & Sperner Soundness in pure Nat:
    If every A in F has weight w(A) >= D and every maximal chain has total weight <= B,
    then D * lymSum(F) <= B * n! and D * |F| <= B * C(n, floor(n/2)). -/
theorem universal_poset_lubell_scaled_bound (n : Nat) (F : List Nat) (w : Nat → Nat) (D B : Nat)
    (hw : ∀ A ∈ F, D ≤ w A)
    (hchain : ∀ π ∈ perms (List.range n), chainWeightSum n F w π ≤ B) :
    D * lymSum n F ≤ B * fact n ∧ D * F.length ≤ B * choose n (n / 2) := by
  have hsound := universal_poset_lubell_soundness n F w B hchain
  have hDlym : D * lymSum n F ≤ weightedLymSum n F w := by
    unfold lymSum weightedLymSum
    rw [listSum_mul_left]
    apply listSum_le_listSum
    intro A hA
    exact Nat.mul_le_mul_right _ (hw A hA)
  have h1 : D * lymSum n F ≤ B * fact n := Nat.le_trans hDlym hsound
  have h2 : D * F.length ≤ B * choose n (n / 2) := by
    have hlow : F.length * (fact (n / 2) * fact (n - n / 2)) ≤ lymSum n F := by
      rw [← listSum_const]
      unfold lymSum
      apply listSum_le_listSum
      intro A _
      exact middle_fact_le (card_le_n n A)
    have hmul : (D * F.length) * (fact (n / 2) * fact (n - n / 2)) ≤
                (B * choose n (n / 2)) * (fact (n / 2) * fact (n - n / 2)) := by
      calc
        (D * F.length) * (fact (n / 2) * fact (n - n / 2))
            = D * (F.length * (fact (n / 2) * fact (n - n / 2))) := Nat.mul_assoc _ _ _
        _ ≤ D * lymSum n F := Nat.mul_le_mul_left D hlow
        _ ≤ B * fact n := h1
        _ = B * (choose n (n / 2) * (fact (n / 2) * fact (n - n / 2))) := by
              rw [choose_mul_fact n (n / 2) (Nat.div_le_self n 2)]
        _ = (B * choose n (n / 2)) * (fact (n / 2) * fact (n - n / 2)) := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (fact_pos _) (fact_pos _))
  exact ⟨h1, h2⟩

/-- Unit-weight Lubell soundness: if every maximal chain meets F in <= B sets,
    then lymSum n F <= B * n! and |F| <= B * C(n, floor(n/2)). -/
theorem universal_poset_lubell_unit_bound (n : Nat) (F : List Nat) (B : Nat)
    (hchain : ∀ π ∈ perms (List.range n), F.countP (fun A => onChain n A π) ≤ B) :
    lymSum n F ≤ B * fact n ∧ F.length ≤ B * choose n (n / 2) := by
  have hcw : ∀ π ∈ perms (List.range n), chainWeightSum n F (fun _ => 1) π ≤ B := by
    intro π hπ
    unfold chainWeightSum
    rw [listSum_const, Nat.mul_one, ← List.countP_eq_length_filter]
    exact hchain π hπ
  have ⟨h1, h2⟩ := universal_poset_lubell_scaled_bound n F (fun _ => 1) 1 B
    (fun _ _ => Nat.le_refl 1) hcw
  simp only [Nat.one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Section B: Exact Erdős (1945) r-Chain-Free Theorem & Sharp Witness -/

/-- A strictly increasing chain A_0 subsetneq A_1 subsetneq ... subsetneq A_{m-1} in B_n. -/
def IsStrictChain (n : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => strictSub n a b ∧ IsStrictChain n (b :: t)

/-- A family F is (r + 1)-chain-free if every strictly increasing chain in F has length <= r. -/
def IsChainFree (n r : Nat) (F : List Nat) : Prop :=
  ∀ C : List Nat, (∀ A ∈ C, A ∈ F) → IsStrictChain n C → C.length ≤ r

/-- Constructive insertion sort by subset cardinality. -/
def insertByCard (n : Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if card n x ≤ card n y then x :: y :: ys else y :: insertByCard n x ys

def sortByCard (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => insertByCard n x (sortByCard n xs)

theorem insertByCard_length (n x : Nat) :
    ∀ l : List Nat, (insertByCard n x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertByCard
    split
    · rfl
    · simp [insertByCard_length n x ys]

theorem sortByCard_length (n : Nat) : ∀ l : List Nat, (sortByCard n l).length = l.length
  | [] => rfl
  | x :: xs => by
    simp only [sortByCard, insertByCard_length, sortByCard_length n xs, List.length_cons]

theorem mem_insertByCard {n x y : Nat} :
    ∀ {l : List Nat}, y ∈ insertByCard n x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertByCard]
  | z :: zs => by
    unfold insertByCard
    split
    · simp
    · simp only [List.mem_cons, mem_insertByCard]
      constructor
      · rintro (rfl | rfl | h)
        · right; left; rfl
        · left; rfl
        · right; right; exact h
      · rintro (rfl | rfl | h)
        · right; left; rfl
        · left; rfl
        · right; right; exact h

theorem mem_sortByCard {n y : Nat} : ∀ {l : List Nat}, y ∈ sortByCard n l ↔ y ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    simp only [sortByCard, mem_insertByCard, mem_sortByCard, List.mem_cons]

/-- Strict cardinality ordering of a list. -/
def StrictCardSorted (n : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => card n a < card n b ∧ StrictCardSorted n (b :: t)

theorem insertByCard_strictSorted {n x : Nat} :
    ∀ {l : List Nat}, StrictCardSorted n l → (∀ y ∈ l, card n x ≠ card n y) →
      StrictCardSorted n (insertByCard n x l)
  | [], _, _ => trivial
  | [y], _, hne => by
    unfold insertByCard
    have hxy : card n x ≠ card n y := hne y (List.mem_cons_self ..)
    split
    · rename_i hle
      exact ⟨by omega, trivial⟩
    · rename_i hgt
      exact ⟨by omega, trivial⟩
  | y :: z :: zs, hsort, hne => by
    unfold insertByCard
    have hxy : card n x ≠ card n y := hne y (List.mem_cons_self ..)
    split
    · rename_i hle
      exact ⟨by omega, hsort⟩
    · rename_i hgt
      have ih := insertByCard_strictSorted hsort.2 (fun w hw => hne w (List.mem_cons_of_mem y hw))
      cases hcmp : decide (card n x ≤ card n z)
      · have hxz : ¬ card n x ≤ card n z := of_decide_eq_false hcmp
        have hstep : insertByCard n x (z :: zs) = z :: insertByCard n x zs := by
          simp [insertByCard, hxz]
        rw [hstep]
        exact ⟨hsort.1, by rwa [hstep] at ih⟩
      · have hxz : card n x ≤ card n z := of_decide_eq_true hcmp
        have hstep : insertByCard n x (z :: zs) = x :: z :: zs := by
          simp [insertByCard, hxz]
        rw [hstep]
        exact ⟨by omega, by rwa [hstep] at ih⟩

theorem sortByCard_strictSorted {n : Nat} :
    ∀ {l : List Nat}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → card n a ≠ card n b) →
      StrictCardSorted n (sortByCard n l)
  | [], _, _ => trivial
  | x :: xs, hnd, hdist => by
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have ih := sortByCard_strictSorted hxs_nd
      (fun a ha b hb hab => hdist a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)
    apply insertByCard_strictSorted ih
    intro y hy
    have hyxs : y ∈ xs := mem_sortByCard.mp hy
    have hxy : x ≠ y := fun heq => hx_not (heq ▸ hyxs)
    exact hdist x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hyxs) hxy

theorem strictSorted_onChain_isStrictChain {n : Nat} {π : List Nat} (hπ : π ∈ perms (List.range n)) :
    ∀ {C : List Nat}, StrictCardSorted n C → (∀ A ∈ C, onChain n A π = true) → IsStrictChain n C
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: t, hsort, hon => by
    have ha := hon a (List.mem_cons_self ..)
    have hb := hon b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have hsub : subsetOf n a b := onChain_subset_of_card_le hπ ha hb (Nat.le_of_lt hsort.1)
    have hne : a ≠ b := fun heq => by rw [heq] at hsort; exact Nat.lt_irrefl _ hsort.1
    exact ⟨⟨hsub, hne⟩,
           strictSorted_onChain_isStrictChain hπ hsort.2 (fun x hx => hon x (List.mem_cons_of_mem a hx))⟩

/-- Every maximal chain meets an (r + 1)-chain-free family in at most r sets. -/
theorem chain_free_onChain_count_le {n r : Nat} {F : List Nat} {π : List Nat}
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hcf : IsChainFree n r F)
    (hπ : π ∈ perms (List.range n)) :
    F.countP (fun A => onChain n A π) ≤ r := by
  let L := F.filter (fun A => onChain n A π)
  let C := sortByCard n L
  have hL_nd : L.Nodup := hnd.filter _
  have hL_dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → card n a ≠ card n b := by
    intro a ha b hb hab hceq
    have ⟨haF, haon⟩ := List.mem_filter.mp ha
    have ⟨hbF, hbon⟩ := List.mem_filter.mp hb
    have hsub := onChain_subset_of_card_le hπ haon hbon (Nat.le_of_eq hceq)
    exact hab (eq_of_subsetOf_of_card_eq (hbound a haF) (hbound b hbF) hsub hceq)
  have hC_sorted : StrictCardSorted n C := sortByCard_strictSorted hL_nd hL_dist
  have hC_on : ∀ A ∈ C, onChain n A π = true := by
    intro A hA
    exact (List.mem_filter.mp (mem_sortByCard.mp hA)).2
  have hC_chain : IsStrictChain n C := strictSorted_onChain_isStrictChain hπ hC_sorted hC_on
  have hC_in_F : ∀ A ∈ C, A ∈ F := by
    intro A hA
    exact (List.mem_filter.mp (mem_sortByCard.mp hA)).1
  have hlen := hcf C hC_in_F hC_chain
  rw [List.countP_eq_length_filter]
  change L.length ≤ r
  rwa [← sortByCard_length n L]

/-- Erdős's r-Chain-Free LYM Theorem (1945):
    If F in B_n contains no strictly increasing chain of length r + 1, then
      sum_{A in F} |A|! * (n - |A|)! <= r * n!
    and |F| <= r * C(n, floor(n/2)). -/
theorem erdos_r_chain_free_lym (n r : Nat) (F : List Nat)
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hcf : IsChainFree n r F) :
    lymSum n F ≤ r * fact n :=
  (universal_poset_lubell_unit_bound n F r
    (fun _ hπ => chain_free_onChain_count_le hnd hbound hcf hπ)).1

/-- Sum of the r largest binomial coefficients C(n, k) (the r middle layers). -/
def topRBinomSum (n r : Nat) : Nat :=
  listSum (List.range r) (fun j => choose n ((n + 1 - r) / 2 + j))

theorem listSum_by_card (n : Nat) (F : List Nat) (g : Nat → Nat) :
    listSum F (fun A => g (card n A)) =
    listSum (List.range (n + 1)) (fun k => (F.filter (fun A => card n A == k)).length * g k) := by
  induction F with
  | nil =>
    rw [listSum_nil]
    symm
    have h0 : listSum (List.range (n + 1)) (fun k => (([] : List Nat).filter (fun A => card n A == k)).length * g k) =
              listSum (List.range (n + 1)) (fun _ => 0) := by
      apply listSum_congr
      intro _ _
      exact Nat.zero_mul _
    rw [h0, listSum_const, Nat.mul_zero]
  | cons a t ih =>
    rw [listSum_cons, ih]
    have hsplit : listSum (List.range (n + 1))
        (fun k => ((a :: t).filter (fun A => card n A == k)).length * g k) =
        listSum (List.range (n + 1))
          (fun k => (if card n a == k then g k else 0) +
                    (t.filter (fun A => card n A == k)).length * g k) := by
      apply listSum_congr
      intro k _
      rw [List.filter_cons]
      cases h : (card n a == k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hsplit, listSum_add]
    have hsingle : listSum (List.range (n + 1)) (fun k => if card n a == k then g k else 0) = g (card n a) := by
      have ha : card n a < n + 1 := Nat.lt_succ_of_le (card_le_n n a)
      have hgen : ∀ (m : Nat), card n a < m →
          listSum (List.range m) (fun k => if card n a == k then g k else 0) = g (card n a) := by
        intro m
        induction m with
        | zero => intro h; exact absurd h (Nat.not_lt_zero _)
        | succ m ihm =>
          intro hlt
          rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]
          by_cases heq : card n a = m
          · have hzero : listSum (List.range m) (fun k => if card n a == k then g k else 0) = 0 := by
              have hc : listSum (List.range m) (fun k => if card n a == k then g k else 0) =
                        listSum (List.range m) (fun _ => 0) := by
                apply listSum_congr
                intro k hk
                have hklt : k < m := List.mem_range.mp hk
                have hne : (card n a == k) = false := beq_false_of_ne (by omega)
                rw [hne]; rfl
              rw [hc, listSum_const, Nat.mul_zero]
            rw [hzero, Nat.zero_add, heq]
            have hbeq : (m == m) = true := beq_iff_eq.mpr rfl
            rw [hbeq]; rfl
          · have hne : (card n a == m) = false := beq_false_of_ne heq
            rw [hne]
            change listSum (List.range m) (fun k => if card n a == k then g k else 0) + 0 = g (card n a)
            rw [Nat.add_zero]
            exact ihm (by omega)
      exact hgen (n + 1) ha
    rw [hsingle]

/-- Exact Erdős (1945) r-Chain-Free Theorem:
    For all n : Nat, all 1 <= r <= n + 1, and every (r + 1)-chain-free family F in B_n,
      |F| <= sum_{j = 0}^{r - 1} C(n, floor((n + 1 - r) / 2) + j).
    Pure-Nat LP duality proof directly from erdos_r_chain_free_lym without reals or division. -/
theorem erdos_r_chain_free_exact_bound (n r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (F : List Nat) (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hcf : IsChainFree n r F) :
    F.length ≤ topRBinomSum n r := by
  let lo := (n + 1 - r) / 2
  let M := choose n lo
  let inW : Nat → Bool := fun k => decide (lo ≤ k ∧ k < lo + r)
  let f : Nat → Nat := fun k => (F.filter (fun A => card n A == k)).length
  let inList := (List.range (n + 1)).filter inW
  let outList := (List.range (n + 1)).filter (fun k => !inW k)
  -- Identify inList = (List.range r).map (lo + ·)
  have hinList_eq : inList = (List.range r).map (fun j => lo + j) := by
    have hsplit1 : List.range (n + 1) =
        List.range lo ++ (List.range r).map (fun j => j + lo) ++
        (List.range (n + 1 - (lo + r))).map (fun j => j + (lo + r)) := by
      have p1 : List.range (lo + r) = List.range lo ++ (List.range r).map (fun j => j + lo) :=
        range_add_eq lo r
      have p2 : List.range (n + 1) =
          List.range (lo + r) ++ (List.range (n + 1 - (lo + r))).map (fun j => j + (lo + r)) := by
        have h := range_add_eq (lo + r) (n + 1 - (lo + r))
        have hsum : (lo + r) + (n + 1 - (lo + r)) = n + 1 := by omega
        rwa [hsum] at h
      rw [p2, p1]
    dsimp only [inList]
    rw [hsplit1, List.filter_append, List.filter_append]
    have h1 : (List.range lo).filter inW = [] := by
      apply filter_eq_nil_of_all_false
      intro k hk
      have hklt : k < lo := List.mem_range.mp hk
      dsimp only [inW]; simp [Nat.not_le.mpr hklt]
    have h2 : ((List.range r).map (fun j => j + lo)).filter inW =
              (List.range r).map (fun j => lo + j) := by
      rw [List.filter_eq_self.mpr]
      · apply List.map_congr_left
        intro j _
        exact Nat.add_comm j lo
      · intro k hk
        simp only [List.mem_map, List.mem_range] at hk
        rcases hk with ⟨j, hj, rfl⟩
        dsimp only [inW]; simp [decide_eq_true_eq]; omega
    have h3 : ((List.range (n + 1 - (lo + r))).map (fun j => j + (lo + r))).filter inW = [] := by
      apply filter_eq_nil_of_all_false
      intro k hk
      simp only [List.mem_map, List.mem_range] at hk
      rcases hk with ⟨j, _, rfl⟩
      dsimp only [inW]; simp [decide_eq_false_iff_not]
    rw [h1, h2, h3, List.nil_append, List.append_nil]
  have hinList_len : inList.length = r := by
    rw [hinList_eq, List.length_map, List.length_range]
  have htop_eq : listSum inList (choose n) = topRBinomSum n r := by
    rw [hinList_eq, listSum_map]
    rfl
  -- Layer-wise decomposition of |F| and lymSum n F
  have hlen_split : F.length = listSum inList f + listSum outList f := by
    have h1 := listSum_by_card n F (fun _ => 1)
    simp only [listSum_const, Nat.mul_one] at h1
    rw [h1]
    exact listSum_split_filter (List.range (n + 1)) inW f
  have hlym_split : lymSum n F =
      listSum inList (fun k => f k * (fact k * fact (n - k))) +
      listSum outList (fun k => f k * (fact k * fact (n - k))) := by
    unfold lymSum
    rw [listSum_by_card n F (fun k => fact k * fact (n - k))]
    exact listSum_split_filter (List.range (n + 1)) inW (fun k => f k * (fact k * fact (n - k)))
  have hfk_le : ∀ k, f k ≤ choose n k := fun k => family_layer_card_le_choose hnd hbound
  -- Slack identity on inList: sum_{k in inList} (C(n,k) - f k) * k!(n-k)! + sum_{k in inList} f k * k!(n-k)! = r * n!
  have hslack_lym :
      listSum inList (fun k => (choose n k - f k) * (fact k * fact (n - k))) +
      listSum inList (fun k => f k * (fact k * fact (n - k))) = r * fact n := by
    rw [← listSum_add]
    have hcongr : listSum inList (fun k => (choose n k - f k) * (fact k * fact (n - k)) +
        f k * (fact k * fact (n - k))) = listSum inList (fun _ => fact n) := by
      apply listSum_congr
      intro k hk
      have hkle : k ≤ n := by
        have hklt : k < n + 1 := List.mem_range.mp (List.mem_filter.mp hk).1
        omega
      have hfk := hfk_le k
      rw [← Nat.add_mul, Nat.sub_add_cancel hfk, choose_mul_fact n k hkle]
    rw [hcongr, listSum_const, hinList_len]
  have hlym_bound := erdos_r_chain_free_lym n r F hnd hbound hcf
  have hout_le_slack :
      listSum outList (fun k => f k * (fact k * fact (n - k))) ≤
      listSum inList (fun k => (choose n k - f k) * (fact k * fact (n - k))) := by
    omega
  -- Chain the three pure-Nat inequalities with multiplier M = choose n lo
  have hstep1 : fact n * listSum outList f ≤
      M * listSum outList (fun k => f k * (fact k * fact (n - k))) := by
    rw [listSum_mul_left, listSum_mul_left]
    apply listSum_le_listSum
    intro k hk
    have ⟨hkr, hkn_out⟩ := List.mem_filter.mp hk
    have hkle : k ≤ n := by have := List.mem_range.mp hkr; omega
    have hout_prop : k < lo ∨ lo + r ≤ k := by
      dsimp only [inW] at hkn_out
      have hnot : ¬ (lo ≤ k ∧ k < lo + r) := by
        intro hboth
        have ht : decide (lo ≤ k ∧ k < lo + r) = true := decide_eq_true hboth
        rw [ht] at hkn_out
        exact absurd hkn_out (by decide)
      by_cases hlt : k < lo
      · exact Or.inl hlt
      · refine Or.inr ?_
        by_cases hge : lo + r ≤ k
        · exact hge
        · exact absurd ⟨by omega, by omega⟩ hnot
    have hcle : choose n k ≤ M := choose_le_window_min_outside hr1 hr2 hkle hout_prop
    calc
      fact n * f k = (choose n k * (fact k * fact (n - k))) * f k := by rw [choose_mul_fact n k hkle]
      _ ≤ (M * (fact k * fact (n - k))) * f k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcle)
      _ = M * (f k * (fact k * fact (n - k))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hstep2 : M * listSum outList (fun k => f k * (fact k * fact (n - k))) ≤
      M * listSum inList (fun k => (choose n k - f k) * (fact k * fact (n - k))) :=
    Nat.mul_le_mul_left M hout_le_slack
  have hstep3 : M * listSum inList (fun k => (choose n k - f k) * (fact k * fact (n - k))) ≤
      fact n * listSum inList (fun k => choose n k - f k) := by
    rw [listSum_mul_left, listSum_mul_left]
    apply listSum_le_listSum
    intro k hk
    have ⟨hkr, hkin⟩ := List.mem_filter.mp hk
    have hkle : k ≤ n := by have := List.mem_range.mp hkr; omega
    dsimp only [inW] at hkin
    have ⟨hk1, hk2⟩ := decide_eq_true_eq.mp hkin
    have hcge : M ≤ choose n k := choose_ge_window_min hr1 hr2 hk1 hk2
    calc
      M * ((choose n k - f k) * (fact k * fact (n - k)))
          = (M * (fact k * fact (n - k))) * (choose n k - f k) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (choose n k * (fact k * fact (n - k))) * (choose n k - f k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcge)
      _ = fact n * (choose n k - f k) := by rw [choose_mul_fact n k hkle]
  have hout_le_in : listSum outList f ≤ listSum inList (fun k => choose n k - f k) :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_trans hstep1 hstep2) hstep3) (fact_pos n)
  have hsum_in : listSum inList f + listSum inList (fun k => choose n k - f k) = topRBinomSum n r := by
    rw [← listSum_add, ← htop_eq]
    apply listSum_congr
    intro k _
    exact Nat.add_sub_of_le (hfk_le k)
  omega

/-- Union of the r middle layers of B_n: sharp witness for Erdős's r-chain-free theorem. -/
def middleRLayers (n r : Nat) : List Nat :=
  (List.range (2 ^ n)).filter
    (fun A => decide ((n + 1 - r) / 2 ≤ card n A ∧ card n A < (n + 1 - r) / 2 + r))

theorem strictChain_head_le {n : Nat} :
    ∀ {H : Nat} {us : List Nat},
      (∀ Y ∈ H :: us, Y < 2 ^ n) →
      IsStrictChain n (H :: us) →
      ∀ Y ∈ H :: us, card n H ≤ card n Y
  | _, [], _, _, Y, hY => by
    have hEq : Y = _ := List.mem_singleton.mp hY
    rw [hEq]; exact Nat.le_refl _
  | H, v :: vs, hbu, hcu, Y, hY => by
    rcases List.mem_cons.mp hY with rfl | hYv
    · exact Nat.le_refl _
    · have hlt := card_lt_of_strictSub (hbu H (List.mem_cons_self ..))
        (hbu v (List.mem_cons_of_mem H (List.mem_cons_self ..))) hcu.1
      have hv := strictChain_head_le (fun Z hZ => hbu Z (List.mem_cons_of_mem H hZ)) hcu.2 Y hYv
      omega

theorem strictChain_card_bound {n hi : Nat} :
    ∀ {C : List Nat} {lo : Nat},
      (∀ A ∈ C, A < 2 ^ n) →
      (∀ A ∈ C, lo ≤ card n A ∧ card n A < hi) →
      IsStrictChain n C →
      C.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | [A], lo, _, hrange, _ => by
    have ⟨h1, h2⟩ := hrange A (List.mem_cons_self ..)
    simp only [List.length_singleton]
    omega
  | A :: B :: t, lo, hbound, hrange, hchain => by
    have hA_lt := hbound A (List.mem_cons_self ..)
    have hB_lt := hbound B (List.mem_cons_of_mem A (List.mem_cons_self ..))
    have hcard_lt : card n A < card n B := card_lt_of_strictSub hA_lt hB_lt hchain.1
    have ⟨hA_lo, hA_hi⟩ := hrange A (List.mem_cons_self ..)
    have hrest_range : ∀ X ∈ B :: t, card n A + 1 ≤ card n X ∧ card n X < hi := by
      intro X hX
      have hXhi := (hrange X (List.mem_cons_of_mem A hX)).2
      have hBX := strictChain_head_le (fun Y hY => hbound Y (List.mem_cons_of_mem A hY)) hchain.2 X hX
      exact ⟨by omega, hXhi⟩
    have ih := strictChain_card_bound
      (fun Y hY => hbound Y (List.mem_cons_of_mem A hY)) hrest_range hchain.2
    simp only [List.length_cons] at ih ⊢
    omega

/-- Exact Sharpness Witness for Erdős (1945) r-Chain-Free Theorem:
    middleRLayers n r is Nodup, (r + 1)-chain-free, and has exact cardinality topRBinomSum n r. -/
theorem erdos_r_chain_free_sharp_witness (n r : Nat) (hr : r ≤ n + 1) :
    (middleRLayers n r).Nodup ∧
    (∀ A ∈ middleRLayers n r, A < 2 ^ n) ∧
    IsChainFree n r (middleRLayers n r) ∧
    (middleRLayers n r).length = topRBinomSum n r := by
  have hnd : (middleRLayers n r).Nodup := (nodup_range_cf (2 ^ n)).filter _
  have hbd : ∀ A ∈ middleRLayers n r, A < 2 ^ n :=
    fun _ hA => List.mem_range.mp (List.mem_filter.mp hA).1
  have hcf : IsChainFree n r (middleRLayers n r) := by
    intro C hCF hCch
    have hrange : ∀ A ∈ C, (n + 1 - r) / 2 ≤ card n A ∧ card n A < (n + 1 - r) / 2 + r := by
      intro A hA
      exact decide_eq_true_eq.mp (List.mem_filter.mp (hCF A hA)).2
    have hle := strictChain_card_bound (fun A hA => hbd A (hCF A hA)) hrange hCch
    omega
  have hlen : (middleRLayers n r).length = topRBinomSum n r := by
    have h1 := listSum_by_card n (middleRLayers n r) (fun _ => 1)
    simp only [listSum_const, Nat.mul_one] at h1
    rw [h1]
    let lo := (n + 1 - r) / 2
    have hsplit : List.range (n + 1) =
        List.range lo ++ (List.range r).map (fun j => j + lo) ++
        (List.range (n + 1 - (lo + r))).map (fun j => j + (lo + r)) := by
      have p1 := range_add_eq lo r
      have p2 : List.range (n + 1) =
          List.range (lo + r) ++ (List.range (n + 1 - (lo + r))).map (fun j => j + (lo + r)) := by
        have h := range_add_eq (lo + r) (n + 1 - (lo + r))
        have hsum : (lo + r) + (n + 1 - (lo + r)) = n + 1 := by omega
        rwa [hsum] at h
      rw [p2, p1]
    rw [hsplit, listSum_append, listSum_append, listSum_map, listSum_map]
    have hz1 : listSum (List.range lo) (fun k => ((middleRLayers n r).filter (fun A => card n A == k)).length) = 0 := by
      have hc : listSum (List.range lo) (fun k => ((middleRLayers n r).filter (fun A => card n A == k)).length) =
                listSum (List.range lo) (fun _ => 0) := by
        apply listSum_congr
        intro k hk
        have hklt : k < lo := List.mem_range.mp hk
        have hempty : (middleRLayers n r).filter (fun A => card n A == k) = [] := by
          apply filter_eq_nil_of_all_false
          intro A hA
          have ⟨hlo, _⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hA).2
          exact beq_false_of_ne (by omega)
        rw [hempty]; rfl
      rw [hc, listSum_const, Nat.mul_zero]
    have hz3 : listSum (List.range (n + 1 - (lo + r)))
        (fun j => ((middleRLayers n r).filter (fun A => card n A == j + (lo + r))).length) = 0 := by
      have hc : listSum (List.range (n + 1 - (lo + r)))
          (fun j => ((middleRLayers n r).filter (fun A => card n A == j + (lo + r))).length) =
          listSum (List.range (n + 1 - (lo + r))) (fun _ => 0) := by
        apply listSum_congr
        intro j _
        have hempty : (middleRLayers n r).filter (fun A => card n A == j + (lo + r)) = [] := by
          apply filter_eq_nil_of_all_false
          intro A hA
          have ⟨_, hhi⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hA).2
          exact beq_false_of_ne (by omega)
        rw [hempty]; rfl
      rw [hc, listSum_const, Nat.mul_zero]
    have hmid : listSum (List.range r)
        (fun j => ((middleRLayers n r).filter (fun A => card n A == j + lo)).length) =
        topRBinomSum n r := by
      unfold topRBinomSum
      apply listSum_congr
      intro j hj
      have hjlt : j < r := List.mem_range.mp hj
      have heq : (middleRLayers n r).filter (fun A => card n A == j + lo) = layer n (lo + j) := by
        unfold middleRLayers layer
        rw [List.filter_filter]
        apply List.filter_congr
        intro A _
        by_cases hc : card n A = lo + j
        · have h1 : (card n A == j + lo) = true := beq_iff_eq.mpr (by omega)
          have h2 : (card n A == lo + j) = true := beq_iff_eq.mpr hc
          have h3 : (n + 1 - r) / 2 ≤ card n A ∧ card n A < (n + 1 - r) / 2 + r :=
            ⟨by dsimp only [lo] at hc; omega, by dsimp only [lo] at hc; omega⟩
          simp [h1, h2, h3]
        · have h1 : (card n A == j + lo) = false := beq_false_of_ne (by omega)
          have h2 : (card n A == lo + j) = false := beq_false_of_ne hc
          simp [h1, h2]
      rw [heq, layer_length]
    rw [hz1, hz3, hmid, Nat.zero_add, Nat.add_zero]
  exact ⟨hnd, hbd, hcf, hlen⟩

/-! ### Section C: Weak Butterfly-Free (B-Free) & Weak Diamond-Free (D_2-Free) Theorems -/

/-- Weak Diamond-Free (D_2-Free): no four elements A, B, C, D in F with B != C and A < B, C < D. -/
def IsDiamondFree (n : Nat) (F : List Nat) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
    B ≠ C → strictSub n A B → strictSub n B D → strictSub n A C → strictSub n C D → False

/-- Weak Butterfly-Free (B-Free): no four elements A1, A2, D1, D2 in F with A1 != A2, D1 != D2
    and A1, A2 < D1, D2. -/
def IsButterflyFree (n : Nat) (F : List Nat) : Prop :=
  ∀ A₁ ∈ F, ∀ A₂ ∈ F, ∀ D₁ ∈ F, ∀ D₂ ∈ F,
    A₁ ≠ A₂ → D₁ ≠ D₂ →
    strictSub n A₁ D₁ → strictSub n A₁ D₂ →
    strictSub n A₂ D₁ → strictSub n A₂ D₂ → False

/-- Minimal, non-minimal maximal, and strictly intermediate partition predicates on F. -/
def isMinElem (n : Nat) (F : List Nat) (A : Nat) : Bool :=
  !F.any (fun X => strictSubBool n X A)

def isMaxElem (n : Nat) (F : List Nat) (D : Nat) : Bool :=
  !isMinElem n F D && !F.any (fun Y => strictSubBool n D Y)

def isMidElem (n : Nat) (F : List Nat) (B : Nat) : Bool :=
  !isMinElem n F B && !isMaxElem n F B

theorem isMinElem_iff {n : Nat} {F : List Nat} {A : Nat} :
    isMinElem n F A = true ↔ ∀ X ∈ F, ¬ strictSub n X A := by
  unfold isMinElem
  simp only [Bool.not_eq_true', List.any_eq_false, strictSubBool_eq_true]

theorem isMinElem_false_iff {n : Nat} {F : List Nat} {A : Nat} :
    isMinElem n F A = false ↔ ∃ X ∈ F, strictSub n X A := by
  unfold isMinElem
  simp only [Bool.not_eq_false', List.any_eq_true, strictSubBool_eq_true]

theorem isMaxElem_iff {n : Nat} {F : List Nat} {D : Nat} :
    isMaxElem n F D = true ↔ isMinElem n F D = false ∧ ∀ Y ∈ F, ¬ strictSub n D Y := by
  unfold isMaxElem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, strictSubBool_eq_true]

theorem isMidElem_iff {n : Nat} {F : List Nat} {B : Nat} :
    isMidElem n F B = true ↔ (∃ A ∈ F, strictSub n A B) ∧ (∃ D ∈ F, strictSub n B D) := by
  unfold isMidElem isMaxElem
  cases hmin : isMinElem n F B
  · simp only [Bool.not_false, Bool.true_and, Bool.not_not, List.any_eq_true, strictSubBool_eq_true]
    exact ⟨fun hD => ⟨isMinElem_false_iff.mp hmin, hD⟩, fun ⟨_, hD⟩ => hD⟩
  · simp only [Bool.not_true, Bool.false_and]
    constructor
    · intro h; exact absurd h (by decide)
    · intro ⟨hA, _⟩
      have := isMinElem_false_iff.mpr hA
      rw [hmin] at this
      exact absurd this (by decide)

theorem Fmin_isAntichain (n : Nat) (F : List Nat) :
    IsAntichain n (F.filter (isMinElem n F)) := by
  intro A hA B hB hAB
  have ⟨hAF, _⟩ := List.mem_filter.mp hA
  have ⟨_, hBmin⟩ := List.mem_filter.mp hB
  by_cases heq : A = B
  · exact heq
  · exact absurd ⟨hAB, heq⟩ (isMinElem_iff.mp hBmin A hAF)

theorem Fmax_isAntichain (n : Nat) (F : List Nat) :
    IsAntichain n (F.filter (isMaxElem n F)) := by
  intro A hA B hB hAB
  have ⟨_, hAmax⟩ := List.mem_filter.mp hA
  have ⟨hBF, _⟩ := List.mem_filter.mp hB
  by_cases heq : A = B
  · exact heq
  · exact absurd ⟨hAB, heq⟩ ((isMaxElem_iff.mp hAmax).2 B hBF)

theorem Fmid_isAntichain_of_diamondFree {n : Nat} {F : List Nat}
    (hbound : ∀ A ∈ F, A < 2 ^ n) (hdf : IsDiamondFree n F) :
    IsAntichain n (F.filter (isMidElem n F)) := by
  intro B₁ hB₁ B₂ hB₂ hsub
  have ⟨hB₁F, hB₁mid⟩ := List.mem_filter.mp hB₁
  have ⟨hB₂F, hB₂mid⟩ := List.mem_filter.mp hB₂
  by_cases heq : B₁ = B₂
  · exact heq
  · rcases (isMidElem_iff.mp hB₁mid).1 with ⟨A, hAF, hAB₁⟩
    rcases (isMidElem_iff.mp hB₂mid).2 with ⟨D, hDF, hB₂D⟩
    have hB₁B₂ : strictSub n B₁ B₂ := ⟨hsub, heq⟩
    have hB₁D : strictSub n B₁ D := strictSub_trans (hbound B₁ hB₁F) (hbound B₂ hB₂F) (hbound D hDF) hB₁B₂ hB₂D
    have hAB₂ : strictSub n A B₂ := strictSub_trans (hbound A hAF) (hbound B₁ hB₁F) (hbound B₂ hB₂F) hAB₁ hB₁B₂
    exact absurd (hdf A hAF B₁ hB₁F B₂ hB₂F D hDF heq hAB₁ hB₁D hAB₂ hB₂D) id

/-- Every weak Diamond-free family contains no 4-chain. -/
theorem diamond_free_isChainFree3 {n : Nat} {F : List Nat}
    (hbound : ∀ A ∈ F, A < 2 ^ n) (hdf : IsDiamondFree n F) :
    IsChainFree n 3 F := by
  intro C hCF hch
  match C with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | A :: B :: X :: D :: _ =>
    have hAF := hCF A (List.mem_cons_self ..)
    have hBF := hCF B (by simp)
    have hXF := hCF X (by simp)
    have hDF := hCF D (by simp)
    have hAB := hch.1
    have hBX := hch.2.1
    have hXD := hch.2.2.1
    have hBD := strictSub_trans (hbound B hBF) (hbound X hXF) (hbound D hDF) hBX hXD
    have hAX := strictSub_trans (hbound A hAF) (hbound B hBF) (hbound X hXF) hAB hBX
    exact False.elim (hdf A hAF B hBF X hXF D hDF hBX.2 hAB hBD hAX hXD)

/-- Every weak Butterfly-free family contains no 4-chain. -/
theorem butterfly_free_isChainFree3 {n : Nat} {F : List Nat}
    (hbound : ∀ A ∈ F, A < 2 ^ n) (hbf : IsButterflyFree n F) :
    IsChainFree n 3 F := by
  intro C hCF hch
  match C with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | A :: B :: X :: D :: _ =>
    have hAF := hCF A (List.mem_cons_self ..)
    have hBF := hCF B (by simp)
    have hXF := hCF X (by simp)
    have hDF := hCF D (by simp)
    have hAB := hch.1
    have hBX := hch.2.1
    have hXD := hch.2.2.1
    have hAX := strictSub_trans (hbound A hAF) (hbound B hBF) (hbound X hXF) hAB hBX
    have hAD := strictSub_trans (hbound A hAF) (hbound X hXF) (hbound D hDF) hAX hXD
    have hBD := strictSub_trans (hbound B hBF) (hbound X hXF) (hbound D hDF) hBX hXD
    exact False.elim (hbf A hAF B hBF X hXF D hDF hAB.2 hXD.2 hAX hAD hBX hBD)

/-- Weak Butterfly-Free Lubell & Exact Top-3 Bounds:
    Every weak B-free family F in B_n satisfies lymSum(F) <= 3 * n!
    and |F| <= 3 * C(n, floor(n/2)) (and |F| <= topRBinomSum n 3 for n >= 2). -/
theorem butterfly_free_lubell_le_3 (n : Nat) (F : List Nat)
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hbf : IsButterflyFree n F) :
    lymSum n F ≤ 3 * fact n ∧ F.length ≤ 3 * choose n (n / 2) :=
  universal_poset_lubell_unit_bound n F 3
    (fun _ hπ => chain_free_onChain_count_le hnd hbound (butterfly_free_isChainFree3 hbound hbf) hπ)

theorem butterfly_free_card_le_top3 (n : Nat) (hn : 2 ≤ n) (F : List Nat)
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hbf : IsButterflyFree n F) :
    F.length ≤ topRBinomSum n 3 :=
  erdos_r_chain_free_exact_bound n 3 (by omega) (by omega) F hnd hbound
    (butterfly_free_isChainFree3 hbound hbf)

/-- Structural uniqueness in weak Butterfly-free families:
    Every strictly intermediate element B in F_mid has a unique minimal subset in F
    and a unique maximal superset in F. -/
theorem butterfly_free_mid_unique_min_max {n : Nat} {F : List Nat}
    (hbound : ∀ A ∈ F, A < 2 ^ n) (hbf : IsButterflyFree n F)
    {B : Nat} (hBF : B ∈ F) (hBmid : isMidElem n F B = true) :
    (∀ A₁ ∈ F, ∀ A₂ ∈ F, strictSub n A₁ B → strictSub n A₂ B → A₁ = A₂) ∧
    (∀ D₁ ∈ F, ∀ D₂ ∈ F, strictSub n B D₁ → strictSub n B D₂ → D₁ = D₂) := by
  rcases isMidElem_iff.mp hBmid with ⟨⟨A₀, hA₀F, hA₀B⟩, ⟨D₀, hD₀F, hBD₀⟩⟩
  constructor
  · intro A₁ hA₁F A₂ hA₂F h1 h2
    by_cases heq : A₁ = A₂
    · exact heq
    · have h1D := strictSub_trans (hbound A₁ hA₁F) (hbound B hBF) (hbound D₀ hD₀F) h1 hBD₀
      have h2D := strictSub_trans (hbound A₂ hA₂F) (hbound B hBF) (hbound D₀ hD₀F) h2 hBD₀
      exact False.elim (hbf A₁ hA₁F A₂ hA₂F B hBF D₀ hD₀F heq hBD₀.2 h1 h1D h2 h2D)
  · intro D₁ hD₁F D₂ hD₂F h1 h2
    by_cases heq : D₁ = D₂
    · exact heq
    · have hA1 := strictSub_trans (hbound A₀ hA₀F) (hbound B hBF) (hbound D₁ hD₁F) hA₀B h1
      have hA2 := strictSub_trans (hbound A₀ hA₀F) (hbound B hBF) (hbound D₂ hD₂F) hA₀B h2
      exact False.elim (hbf A₀ hA₀F B hBF D₁ hD₁F D₂ hD₂F hA₀B.2 heq hA1 hA2 h1 h2)

/-- Helper: exact 3-way partition of countP on F into Fmin, Fmax, Fmid. -/
theorem countP_partition_min_max_mid (n : Nat) (F : List Nat) (q : Nat → Bool) :
    F.countP q =
    (F.filter (isMinElem n F)).countP q +
    (F.filter (isMaxElem n F)).countP q +
    (F.filter (isMidElem n F)).countP q := by
  have hgen : ∀ (L : List Nat),
      L.countP q =
      (L.filter (isMinElem n F)).countP q +
      (L.filter (isMaxElem n F)).countP q +
      (L.filter (isMidElem n F)).countP q := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.countP_cons, List.filter_cons]
      cases h1 : isMinElem n F a
      · cases h2 : isMaxElem n F a
        · have h3 : isMidElem n F a = true := by unfold isMidElem; simp [h1, h2]
          simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
          omega
        · have h3 : isMidElem n F a = false := by unfold isMidElem; simp [h1, h2]
          simp only [h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
          omega
      · have h2 : isMaxElem n F a = false := by unfold isMaxElem; simp [h1]
        have h3 : isMidElem n F a = false := by unfold isMidElem; simp [h1]
        simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
        omega
  exact hgen F

/-- Helper: in any finite list F, if there is an element with strictSub X B,
    then there is a minimal element A in F with strictSub A B (by induction on card). -/
theorem exists_min_below {n : Nat} {F : List Nat} (hbound : ∀ X ∈ F, X < 2 ^ n) :
    ∀ (k : Nat) {B : Nat}, B ∈ F → card n B ≤ k → (∃ X ∈ F, strictSub n X B) →
      ∃ A ∈ F, isMinElem n F A = true ∧ strictSub n A B
  | 0, B, hBF, hcard, ⟨X, hXF, hXB⟩ => by
    have hlt := card_lt_of_strictSub (hbound X hXF) (hbound B hBF) hXB
    omega
  | k + 1, B, hBF, hcard, ⟨X, hXF, hXB⟩ => by
    cases hmin : isMinElem n F X
    · have hXlt : card n X ≤ k := by
        have := card_lt_of_strictSub (hbound X hXF) (hbound B hBF) hXB
        omega
      rcases exists_min_below hbound k hXF hXlt (isMinElem_false_iff.mp hmin) with ⟨A, hAF, hAmin, hAX⟩
      exact ⟨A, hAF, hAmin, strictSub_trans (hbound A hAF) (hbound X hXF) (hbound B hBF) hAX hXB⟩
    · exact ⟨X, hXF, hmin, hXB⟩

/-- Helper: in any finite list F, if there is an element with strictSub B Y,
    then there is a maximal element D in F with strictSub B D (by induction on n - card). -/
theorem exists_max_above {n : Nat} {F : List Nat} (hbound : ∀ X ∈ F, X < 2 ^ n) :
    ∀ (d : Nat) {B : Nat}, B ∈ F → n - card n B ≤ d → (∃ Y ∈ F, strictSub n B Y) →
      ∃ D ∈ F, isMaxElem n F D = true ∧ strictSub n B D
  | 0, B, hBF, hd, ⟨Y, hYF, hBY⟩ => by
    have hlt := card_lt_of_strictSub (hbound B hBF) (hbound Y hYF) hBY
    have hYn := card_le_n n Y
    omega
  | d + 1, B, hBF, hd, ⟨Y, hYF, hBY⟩ => by
    have hYnotmin : isMinElem n F Y = false := isMinElem_false_iff.mpr ⟨B, hBF, hBY⟩
    cases hmax : isMaxElem n F Y
    · have hYhas : ∃ Z ∈ F, strictSub n Y Z := by
        unfold isMaxElem at hmax
        rw [hYnotmin] at hmax
        simp only [Bool.not_false, Bool.true_and, Bool.not_eq_false', List.any_eq_true,
                   strictSubBool_eq_true] at hmax
        exact hmax
      have hYd : n - card n Y ≤ d := by
        have hlt := card_lt_of_strictSub (hbound B hBF) (hbound Y hYF) hBY
        omega
      rcases exists_max_above hbound d hYF hYd hYhas with ⟨D, hDF, hDmax, hYD⟩
      exact ⟨D, hDF, hDmax, strictSub_trans (hbound B hBF) (hbound Y hYF) (hbound D hDF) hBY hYD⟩
    · exact ⟨Y, hYF, hmax, hBY⟩

/-- Unique-middle structural lemma for weak Diamond-free families:
    Between any two sets A < D in F, there is at most one set B in F with A < B < D. -/
theorem diamond_free_interval_unique_mid {n : Nat} {F : List Nat}
    (hdf : IsDiamondFree n F) {A D : Nat} (hAF : A ∈ F) (hDF : D ∈ F) :
    ∀ B ∈ F, ∀ C ∈ F,
      strictSub n A B → strictSub n B D → strictSub n A C → strictSub n C D → B = C := by
  intro B hBF C hCF hAB hBD hAC hCD
  by_cases heq : B = C
  · exact heq
  · exact False.elim (hdf A hAF B hBF C hCF D hDF heq hAB hBD hAC hCD)

/-- PILLAR 4 CROWN JEWEL — Weak Diamond-Free (D_2-Free) Sharp 5/2 Lubell Theorem:
    For EVERY n : Nat and EVERY weak Diamond-free family F in B_n,
      2 * sum_{A in F} |A|! * (n - |A|)! <= 5 * n!
    (i.e. Lubell(F) <= 5/2, sharp at n = 2) and 2 * |F| <= 5 * C(n, floor(n/2)).
    Pure-Nat choice-free proof via 3-antichain decomposition and 2-flag / 3-flag chain averaging. -/
theorem diamond_free_lubell_le_five_halves (n : Nat) (F : List Nat)
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hdf : IsDiamondFree n F) :
    2 * lymSum n F ≤ 5 * fact n := by
  let Fmin := F.filter (isMinElem n F)
  let Fmax := F.filter (isMaxElem n F)
  let Fmid := F.filter (isMidElem n F)
  have hmin_nd : Fmin.Nodup := hnd.filter _
  have hmax_nd : Fmax.Nodup := hnd.filter _
  have hmid_nd : Fmid.Nodup := hnd.filter _
  have hmin_anti : IsAntichain n Fmin := Fmin_isAntichain n F
  have hmax_anti : IsAntichain n Fmax := Fmax_isAntichain n F
  have hmid_anti : IsAntichain n Fmid := Fmid_isAntichain_of_diamondFree hbound hdf
  let hit3 : List Nat → Bool := fun π => F.countP (fun A => onChain n A π) == 3
  -- Pointwise chain bound: c(pi) <= 2 + indicator(hit3 pi)
  have hpt : ∀ π ∈ perms (List.range n),
      F.countP (fun A => onChain n A π) ≤ 2 + if hit3 π then 1 else 0 := by
    intro π hπ
    have hsplit : F.countP (fun A => onChain n A π) =
        Fmin.countP (fun A => onChain n A π) +
        Fmax.countP (fun A => onChain n A π) +
        Fmid.countP (fun A => onChain n A π) :=
      countP_partition_min_max_mid n F (fun A => onChain n A π)
    have h1 := antichain_chain_count_le_one hmin_nd hmin_anti hπ
    have h2 := antichain_chain_count_le_one hmax_nd hmax_anti hπ
    have h3 := antichain_chain_count_le_one hmid_nd hmid_anti hπ
    have hle3 : F.countP (fun A => onChain n A π) ≤ 3 := by omega
    cases hh : hit3 π
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hne : F.countP (fun A => onChain n A π) ≠ 3 := by
        intro heq
        have : hit3 π = true := beq_iff_eq.mpr heq
        rw [hh] at this; exact absurd this (by decide)
      omega
    · simp only [↓reduceIte]
      omega
  -- Sum over all n! chains: lymSum <= 2 * n! + count(hit3)
  have hsum1 : lymSum n F ≤ 2 * fact n + (perms (List.range n)).countP hit3 := by
    rw [lymSum_eq_chain_count_sum]
    calc
      listSum (perms (List.range n)) (fun π => F.countP (fun A => onChain n A π))
          ≤ listSum (perms (List.range n)) (fun π => 2 + if hit3 π then 1 else 0) :=
            listSum_le_listSum hpt
      _ = listSum (perms (List.range n)) (fun _ => 2) +
          listSum (perms (List.range n)) (fun π => if hit3 π then 1 else 0) :=
            listSum_add _ _ _
      _ = 2 * fact n + (perms (List.range n)).countP hit3 := by
            rw [listSum_const, perms_range_length, Nat.mul_comm, listSum_indicator]
  -- Bound 2 * count(hit3) <= n! by partitioning hit3 chains by their (A in Fmin, D in Fmax) pair
  let hit3ByAD : Nat → Nat → List Nat → Bool := fun A D π =>
    onChain n A π && onChain n D π &&
    Fmid.any (fun B => strictSubBool n A B && strictSubBool n B D && onChain n B π)
  -- Every hit3 chain pi is witnessed by some A in Fmin and D in Fmax with strictSub A D
  have hhit3_cover : ∀ π ∈ perms (List.range n),
      (if hit3 π then 1 else 0) ≤
      listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
        (fun D => if hit3ByAD A D π then 1 else 0)) := by
    intro π hπ
    cases h3 : hit3 π
    · simp
    · simp only [↓reduceIte]
      have hcnt3 : F.countP (fun A => onChain n A π) = 3 := beq_iff_eq.mp h3
      have hsplit : F.countP (fun A => onChain n A π) =
          Fmin.countP (fun A => onChain n A π) +
          Fmax.countP (fun A => onChain n A π) +
          Fmid.countP (fun A => onChain n A π) :=
        countP_partition_min_max_mid n F (fun A => onChain n A π)
      have hc1 := antichain_chain_count_le_one hmin_nd hmin_anti hπ
      have hc2 := antichain_chain_count_le_one hmax_nd hmax_anti hπ
      have hc3 := antichain_chain_count_le_one hmid_nd hmid_anti hπ
      have hpos1 : 0 < Fmin.countP (fun A => onChain n A π) := by omega
      have hpos2 : 0 < Fmax.countP (fun A => onChain n A π) := by omega
      have hpos3 : 0 < Fmid.countP (fun A => onChain n A π) := by omega
      rcases List.countP_pos_iff.mp hpos1 with ⟨A, hAmin, hAon⟩
      rcases List.countP_pos_iff.mp hpos2 with ⟨D, hDmax, hDon⟩
      rcases List.countP_pos_iff.mp hpos3 with ⟨B, hBmid, hBon⟩
      have ⟨hAF, hAisMin⟩ := List.mem_filter.mp hAmin
      have ⟨hDF, hDisMax⟩ := List.mem_filter.mp hDmax
      have ⟨hBF, hBisMid⟩ := List.mem_filter.mp hBmid
      -- Show A < B < D since all three lie on chain pi
      have hAB_ne : A ≠ B := by
        intro heq; subst heq
        have : isMidElem n F A = false := by unfold isMidElem; simp [hAisMin]
        rw [this] at hBisMid; exact absurd hBisMid (by decide)
      have hBD_ne : B ≠ D := by
        intro heq; subst heq
        have : isMidElem n F B = false := by unfold isMidElem; simp [hDisMax]
        rw [this] at hBisMid; exact absurd hBisMid (by decide)
      have hAB : strictSub n A B := by
        rcases onChain_comparable hπ hAon hBon with h1 | h2
        · exact ⟨h1, hAB_ne⟩
        · exact absurd ⟨h2, hAB_ne.symm⟩ (isMinElem_iff.mp hAisMin B hBF)
      have hBD : strictSub n B D := by
        rcases onChain_comparable hπ hBon hDon with h1 | h2
        · exact ⟨h1, hBD_ne⟩
        · exact absurd ⟨h2, hBD_ne.symm⟩ ((isMaxElem_iff.mp hDisMax).2 B hBF)
      have hAD : strictSub n A D := strictSub_trans (hbound A hAF) (hbound B hBF) (hbound D hDF) hAB hBD
      have hD_in : D ∈ Fmax.filter (fun X => strictSubBool n A X) :=
        List.mem_filter.mpr ⟨hDmax, (strictSubBool_eq_true n A D).mpr hAD⟩
      have hhitAD : hit3ByAD A D π = true := by
        dsimp only [hit3ByAD]
        rw [hAon, hDon, Bool.true_and, Bool.true_and]
        exact List.any_eq_true.mpr ⟨B, hBmid, by
          rw [(strictSubBool_eq_true n A B).mpr hAB, (strictSubBool_eq_true n B D).mpr hBD, hBon]; rfl⟩
      -- A listSum of non-negative terms containing a term >= 1 is >= 1
      have hmem_le : ∀ {α : Type} (L : List α) (g : α → Nat) (x : α), x ∈ L → g x ≤ listSum L g := by
        intro α L g x hx
        induction L with
        | nil => cases hx
        | cons u us ih =>
          simp only [listSum_cons]
          rcases List.mem_cons.mp hx with rfl | hxu
          · exact Nat.le_add_right _ _
          · exact Nat.le_trans (ih hxu) (Nat.le_add_left _ _)
      have hinner : 1 ≤ listSum (Fmax.filter (fun X => strictSubBool n A X))
          (fun X => if hit3ByAD A X π then 1 else 0) := by
        have := hmem_le (Fmax.filter (fun X => strictSubBool n A X))
          (fun X => if hit3ByAD A X π then 1 else 0) D hD_in
        simpa [hhitAD] using this
      exact Nat.le_trans hinner
        (hmem_le Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
          (fun D => if hit3ByAD A D π then 1 else 0)) A hAmin)
  -- For each fixed pair (A in Fmin, D in Fmax) with A < D:
  -- 2 * count(hit3ByAD A D) <= count(flag2 A D)
  have hpair_half : ∀ A ∈ Fmin, ∀ D ∈ Fmax.filter (fun X => strictSubBool n A X),
      2 * (perms (List.range n)).countP (hit3ByAD A D) ≤
      (perms (List.range n)).countP (fun π => onChain n A π && onChain n D π) := by
    intro A hAmin D hDfilt
    have hAF : A ∈ F := (List.mem_filter.mp hAmin).1
    have ⟨hDmax, hADb⟩ := List.mem_filter.mp hDfilt
    have hDF : D ∈ F := (List.mem_filter.mp hDmax).1
    have hAD : strictSub n A D := (strictSubBool_eq_true n A D).mp hADb
    let mids := Fmid.filter (fun B => strictSubBool n A B && strictSubBool n B D)
    have hmids_le1 : mids.length ≤ 1 := by
      apply length_le_one_of_nodup_all_eq (hmid_nd.filter _)
      intro B₁ hB₁ B₂ hB₂
      have ⟨hB₁m, hB₁p⟩ := List.mem_filter.mp hB₁
      have ⟨hB₂m, hB₂p⟩ := List.mem_filter.mp hB₂
      have ⟨hAB₁, hB₁D⟩ := Bool.and_eq_true _ _ |>.mp hB₁p
      have ⟨hAB₂, hB₂D⟩ := Bool.and_eq_true _ _ |>.mp hB₂p
      exact diamond_free_interval_unique_mid hdf hAF hDF
        B₁ (List.mem_filter.mp hB₁m).1 B₂ (List.mem_filter.mp hB₂m).1
        ((strictSubBool_eq_true n A B₁).mp hAB₁) ((strictSubBool_eq_true n B₁ D).mp hB₁D)
        ((strictSubBool_eq_true n A B₂).mp hAB₂) ((strictSubBool_eq_true n B₂ D).mp hB₂D)
    cases hm : mids with
    | nil =>
      have hzero : (perms (List.range n)).countP (hit3ByAD A D) = 0 := by
        apply countP_eq_zero_of_all_false
        intro π _
        dsimp only [hit3ByAD]
        cases ha : onChain n A π <;> cases hd : onChain n D π
        · rfl
        · rfl
        · rfl
        · simp only [Bool.true_and]
          cases hany : Fmid.any (fun B => strictSubBool n A B && strictSubBool n B D && onChain n B π)
          · rfl
          · rcases List.any_eq_true.mp hany with ⟨B, hBm, hBp⟩
            have ⟨hBp1, _⟩ := Bool.and_eq_true _ _ |>.mp hBp
            have hBmem : B ∈ mids := List.mem_filter.mpr ⟨hBm, hBp1⟩
            rw [hm] at hBmem
            cases hBmem
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    | cons B rest =>
      have hrest_nil : rest = [] := by
        rw [hm] at hmids_le1
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hmids_le1
      subst hrest_nil
      have hBmem : B ∈ mids := by rw [hm]; exact List.mem_cons_self ..
      have ⟨hBmid, hBp⟩ := List.mem_filter.mp hBmem
      have hBF : B ∈ F := (List.mem_filter.mp hBmid).1
      have ⟨hABb, hBDb⟩ := Bool.and_eq_true _ _ |>.mp hBp
      have hAB : strictSub n A B := (strictSubBool_eq_true n A B).mp hABb
      have hBD : strictSub n B D := (strictSubBool_eq_true n B D).mp hBDb
      -- hit3ByAD A D pi -> onChain A pi && onChain B pi && onChain D pi
      have hle_flag3 : (perms (List.range n)).countP (hit3ByAD A D) ≤
          (perms (List.range n)).countP (fun π => onChain n A π && onChain n B π && onChain n D π) := by
        apply countP_le_of_imp
        intro π _ hhit
        dsimp only [hit3ByAD] at hhit
        have ⟨hADon, hany⟩ := Bool.and_eq_true _ _ |>.mp hhit
        have ⟨hAon, hDon⟩ := Bool.and_eq_true _ _ |>.mp hADon
        rcases List.any_eq_true.mp hany with ⟨B', hB'm, hB'p⟩
        have ⟨hB'sub, hB'on⟩ := Bool.and_eq_true _ _ |>.mp hB'p
        have hB'in : B' ∈ mids := List.mem_filter.mpr ⟨hB'm, hB'sub⟩
        rw [hm, List.mem_singleton] at hB'in
        subst hB'in
        rw [hAon, hB'on, hDon]; rfl
      rw [count_perms_flag2 hAD.1]
      have hflag3 := count_perms_flag3 hAB.1 hBD.1
      have hc1 : card n A < card n B := card_lt_of_strictSub (hbound A hAF) (hbound B hBF) hAB
      have hc2 : card n B < card n D := card_lt_of_strictSub (hbound B hBF) (hbound D hDF) hBD
      have hsplit_le : 2 * (fact (card n B - card n A) * fact (card n D - card n B)) ≤
          fact (card n D - card n A) := by
        have hsub : (card n D - card n A) - (card n B - card n A) = card n D - card n B := by omega
        have h := two_mul_fact_split_le (d := card n D - card n A) (b := card n B - card n A)
          (by omega) (by omega)
        rwa [hsub] at h
      calc
        2 * (perms (List.range n)).countP (hit3ByAD A D)
            ≤ 2 * (perms (List.range n)).countP (fun π => onChain n A π && onChain n B π && onChain n D π) :=
              Nat.mul_le_mul_left 2 hle_flag3
        _ = 2 * (fact (card n A) * fact (card n B - card n A) * fact (card n D - card n B) * fact (n - card n D)) := by
              rw [hflag3]
        _ = fact (card n A) * (2 * (fact (card n B - card n A) * fact (card n D - card n B))) * fact (n - card n D) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ fact (card n A) * fact (card n D - card n A) * fact (n - card n D) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsplit_le)
  -- Assemble 2 * count(hit3) <= fact n
  have htwo_hit3 : 2 * (perms (List.range n)).countP hit3 ≤ fact n := by
    calc
      2 * (perms (List.range n)).countP hit3
          = 2 * listSum (perms (List.range n)) (fun π => if hit3 π then 1 else 0) := by
            rw [listSum_indicator]
      _ ≤ 2 * listSum (perms (List.range n)) (fun π =>
            listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
              (fun D => if hit3ByAD A D π then 1 else 0))) :=
            Nat.mul_le_mul_left 2 (listSum_le_listSum hhit3_cover)
      _ = 2 * listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
            (fun D => (perms (List.range n)).countP (hit3ByAD A D))) := by
            congr 1
            rw [listSum_swap]
            apply listSum_congr
            intro A _
            rw [listSum_swap]
            apply listSum_congr
            intro D _
            exact listSum_indicator _ _
      _ = listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
            (fun D => 2 * (perms (List.range n)).countP (hit3ByAD A D))) := by
            rw [listSum_mul_left]
            apply listSum_congr
            intro A _
            exact listSum_mul_left _ 2 _
      _ ≤ listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
            (fun D => (perms (List.range n)).countP (fun π => onChain n A π && onChain n D π))) := by
            apply listSum_le_listSum
            intro A hA
            apply listSum_le_listSum
            intro D hD
            exact hpair_half A hA D hD
      _ = listSum (perms (List.range n)) (fun π =>
            listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
              (fun D => if onChain n A π && onChain n D π then 1 else 0))) := by
            have h1 : listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
                (fun D => (perms (List.range n)).countP (fun π => onChain n A π && onChain n D π))) =
              listSum Fmin (fun A => listSum (perms (List.range n))
                (fun π => listSum (Fmax.filter (fun D => strictSubBool n A D))
                  (fun D => if onChain n A π && onChain n D π then 1 else 0))) := by
              apply listSum_congr
              intro A _
              rw [← listSum_swap]
              apply listSum_congr
              intro D _
              exact (listSum_indicator _ _).symm
            rw [h1, listSum_swap]
      _ ≤ listSum (perms (List.range n)) (fun _ => 1) := by
            apply listSum_le_listSum
            intro π hπ
            have hmin1 := antichain_chain_count_le_one hmin_nd hmin_anti hπ
            have hmax1 := antichain_chain_count_le_one hmax_nd hmax_anti hπ
            have hbound_inner :
                listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
                  (fun D => if onChain n A π && onChain n D π then 1 else 0)) ≤
                Fmin.countP (fun A => onChain n A π) * Fmax.countP (fun D => onChain n D π) := by
              calc
                listSum Fmin (fun A => listSum (Fmax.filter (fun D => strictSubBool n A D))
                    (fun D => if onChain n A π && onChain n D π then 1 else 0))
                    ≤ listSum Fmin (fun A => if onChain n A π then Fmax.countP (fun D => onChain n D π) else 0) := by
                      apply listSum_le_listSum
                      intro A _
                      cases hAon : onChain n A π
                      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        rw [listSum_const, Nat.mul_zero]
                        exact Nat.le_refl 0
                      · simp only [Bool.true_and, ↓reduceIte]
                        rw [listSum_indicator]
                        calc
                          (Fmax.filter (fun D => strictSubBool n A D)).countP (fun D => onChain n D π)
                              = ((Fmax.filter (fun D => strictSubBool n A D)).filter (fun D => onChain n D π)).length :=
                                List.countP_eq_length_filter
                          _ ≤ (Fmax.filter (fun D => onChain n D π)).length := by
                                apply length_le_of_nodup_subset ((hmax_nd.filter _).filter _)
                                intro D hD
                                have ⟨hD1, hDon⟩ := List.mem_filter.mp hD
                                exact List.mem_filter.mpr ⟨(List.mem_filter.mp hD1).1, hDon⟩
                          _ = Fmax.countP (fun D => onChain n D π) :=
                                List.countP_eq_length_filter.symm
                _ = listSum Fmin (fun A => (if onChain n A π then 1 else 0) * Fmax.countP (fun D => onChain n D π)) := by
                      apply listSum_congr
                      intro A _
                      cases onChain n A π <;> simp
                _ = Fmin.countP (fun A => onChain n A π) * Fmax.countP (fun D => onChain n D π) := by
                      rw [← listSum_mul_right, listSum_indicator]
            have hprod1 : Fmin.countP (fun A => onChain n A π) * Fmax.countP (fun D => onChain n D π) ≤ 1 := by
              calc
                Fmin.countP (fun A => onChain n A π) * Fmax.countP (fun D => onChain n D π)
                    ≤ 1 * 1 := Nat.mul_le_mul hmin1 hmax1
                _ = 1 := rfl
            exact Nat.le_trans hbound_inner hprod1
      _ = fact n := by rw [listSum_const, perms_range_length, Nat.mul_one]
  omega

/-- Immediate Sperner-type size corollary of the 5/2 Diamond-Free Lubell Theorem:
    2 * |F| <= 5 * C(n, floor(n/2)) for every weak Diamond-free family F in B_n. -/
theorem diamond_free_card_le_five_halves_sperner (n : Nat) (F : List Nat)
    (hnd : F.Nodup) (hbound : ∀ A ∈ F, A < 2 ^ n) (hdf : IsDiamondFree n F) :
    2 * F.length ≤ 5 * choose n (n / 2) := by
  have hlym := diamond_free_lubell_le_five_halves n F hnd hbound hdf
  have hlow : F.length * (fact (n / 2) * fact (n - n / 2)) ≤ lymSum n F := by
    rw [← listSum_const]
    unfold lymSum
    apply listSum_le_listSum
    intro A _
    exact middle_fact_le (card_le_n n A)
  have hmul : (2 * F.length) * (fact (n / 2) * fact (n - n / 2)) ≤
              (5 * choose n (n / 2)) * (fact (n / 2) * fact (n - n / 2)) := by
    calc
      (2 * F.length) * (fact (n / 2) * fact (n - n / 2))
          = 2 * (F.length * (fact (n / 2) * fact (n - n / 2))) := Nat.mul_assoc _ _ _
      _ ≤ 2 * lymSum n F := Nat.mul_le_mul_left 2 hlow
      _ ≤ 5 * fact n := hlym
      _ = 5 * (choose n (n / 2) * (fact (n / 2) * fact (n - n / 2))) := by
            rw [choose_mul_fact n (n / 2) (Nat.div_le_self n 2)]
      _ = (5 * choose n (n / 2)) * (fact (n / 2) * fact (n - n / 2)) := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (fact_pos _) (fact_pos _))

/-- Exact Lubell Sharpness Witness for Weak Diamond-Free (5/2) at n = 2:
    F = {empty, {0}, {0, 1}} = [0, 1, 3] is Diamond-free and achieves 2 * lymSum = 5 * 2! = 10. -/
theorem diamond_free_lubell_sharp_n2 :
    ([0, 1, 3] : List Nat).Nodup ∧
    (∀ A ∈ ([0, 1, 3] : List Nat), A < 2 ^ 2) ∧
    IsDiamondFree 2 [0, 1, 3] ∧
    2 * lymSum 2 [0, 1, 3] = 5 * fact 2 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro A hA B hB C hC D hD hBC hAB hBD hAC hCD
  have hAB' := (strictSubBool_eq_true 2 A B).mpr hAB
  have hBD' := (strictSubBool_eq_true 2 B D).mpr hBD
  have hAC' := (strictSubBool_eq_true 2 A C).mpr hAC
  have hCD' := (strictSubBool_eq_true 2 C D).mpr hCD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB hC hD
  rcases hA with rfl | rfl | rfl <;>
  rcases hB with rfl | rfl | rfl <;>
  rcases hC with rfl | rfl | rfl <;>
  rcases hD with rfl | rfl | rfl <;>
  first | exact hBC rfl | exact absurd hAB' (by decide) | exact absurd hBD' (by decide)
        | exact absurd hAC' (by decide) | exact absurd hCD' (by decide)

/-- Exact Lubell Sharpness Witness for Weak Butterfly-Free (3) at n = 2:
    F = 2^{[2]} = [0, 1, 2, 3] is Butterfly-free and achieves lymSum = 3 * 2! = 6. -/
theorem butterfly_free_lubell_sharp_n2 :
    ([0, 1, 2, 3] : List Nat).Nodup ∧
    (∀ A ∈ ([0, 1, 2, 3] : List Nat), A < 2 ^ 2) ∧
    IsButterflyFree 2 [0, 1, 2, 3] ∧
    lymSum 2 [0, 1, 2, 3] = 3 * fact 2 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro A₁ hA₁ A₂ hA₂ D₁ hD₁ D₂ hD₂ hA hD h11 h12 h21 h22
  have h11' := (strictSubBool_eq_true 2 A₁ D₁).mpr h11
  have h12' := (strictSubBool_eq_true 2 A₁ D₂).mpr h12
  have h21' := (strictSubBool_eq_true 2 A₂ D₁).mpr h21
  have h22' := (strictSubBool_eq_true 2 A₂ D₂).mpr h22
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₁ hA₂ hD₁ hD₂
  rcases hA₁ with rfl | rfl | rfl | rfl <;>
  rcases hA₂ with rfl | rfl | rfl | rfl <;>
  rcases hD₁ with rfl | rfl | rfl | rfl <;>
  rcases hD₂ with rfl | rfl | rfl | rfl <;>
  first | exact hA rfl | exact hD rfl
        | exact absurd h11' (by decide) | exact absurd h12' (by decide)
        | exact absurd h21' (by decide) | exact absurd h22' (by decide)

end ExtremalSetTheory
