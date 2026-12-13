-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  ExtremalSetTheory/ErdosKoRado.lean
  Pillar 3: Universal Erdős–Ko–Rado Theorem (1961) via Constructive Katona Cycle Method (1972)
  - Katona's Cyclic Arc Lemma (pure constructive complementary arc pairing)
  - Universal EKR bound |F| <= C(n - 1, k - 1) for all n >= 2k, k >= 1
  - Exact Star Witness {A in C([n], k) : 0 in A} of cardinality C(n - 1, k - 1)
  100% Choice-free Init-only pure-Nat proofs.
-/

import ExtremalSetTheory.LymSperner

namespace ExtremalSetTheory

/-- A k-uniform family of subsets of [n]. -/
def IsUniform (n k : Nat) (F : List Nat) : Prop :=
  ∀ A ∈ F, A < 2 ^ n ∧ card n A = k

/-- Two subsets of [n] intersect if they share a common element i < n. -/
def Intersects (n A B : Nat) : Prop :=
  ∃ i, i < n ∧ A.testBit i = true ∧ B.testBit i = true

/-- An intersecting family: every pair of members shares at least one element of [n]. -/
def IsIntersecting (n : Nat) (F : List Nat) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Intersects n A B

/-- Membership of position j in the cyclic k-arc starting at s modulo n. -/
def inCyclicArc (n k s j : Nat) : Bool :=
  decide ((j + n - s) % n < k)

/-- Two cyclic k-arcs starting at s1 and s2 intersect in Z_n. -/
def cyclicArcsIntersect (n k s₁ s₂ : Nat) : Prop :=
  ∃ j, j < n ∧ inCyclicArc n k s₁ j = true ∧ inCyclicArc n k s₂ j = true

/-- Position mask of length n marking the k positions of the cyclic arc starting at s. -/
def cyclicArcMask (n k s : Nat) : List Bool :=
  (List.range n).map (inCyclicArc n k s)

theorem cyclicArcMask_length (n k s : Nat) : (cyclicArcMask n k s).length = n := by
  unfold cyclicArcMask
  rw [List.length_map, List.length_range]

/-- Cyclic shift invariance of countP on List.range n (forward shift). -/
theorem countP_range_add_shift {n s : Nat} (hs : s < n) (f : Nat → Bool) :
    (List.range n).countP (fun d => f ((s + d) % n)) = (List.range n).countP f := by
  have h1 : List.range n = List.range (n - s) ++ (List.range s).map (fun x => x + (n - s)) := by
    have h := range_add_eq (n - s) s
    have hsum : (n - s) + s = n := by omega
    rwa [hsum] at h
  have h2 : List.range n = List.range s ++ (List.range (n - s)).map (fun x => x + s) := by
    have h := range_add_eq s (n - s)
    have hsum : s + (n - s) = n := by omega
    rwa [hsum] at h
  have hl : (List.range (n - s)).countP (fun d => f ((s + d) % n)) =
            ((List.range (n - s)).map (fun x => x + s)).countP f := by
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro d hd
    have hdlt : d < n - s := List.mem_range.mp hd
    have hmod : (s + d) % n = d + s := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    simp [hmod]
  have hr : ((List.range s).map (fun x => x + (n - s))).countP (fun d => f ((s + d) % n)) =
            (List.range s).countP f := by
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro t ht
    have htlt : t < s := List.mem_range.mp ht
    have hmod : (s + (t + (n - s))) % n = t := by
      have heq : s + (t + (n - s)) = t + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]
  calc
    (List.range n).countP (fun d => f ((s + d) % n))
        = (List.range (n - s)).countP (fun d => f ((s + d) % n)) +
          ((List.range s).map (fun x => x + (n - s))).countP (fun d => f ((s + d) % n)) := by
          rw [h1, List.countP_append]
    _ = ((List.range (n - s)).map (fun x => x + s)).countP f + (List.range s).countP f := by
          rw [hl, hr]
    _ = (List.range s).countP f + ((List.range (n - s)).map (fun x => x + s)).countP f :=
          Nat.add_comm _ _
    _ = (List.range n).countP f := by rw [← List.countP_append, ← h2]

/-- Cyclic shift invariance of countP on List.range n (backward shift). -/
theorem countP_range_sub_shift {n s : Nat} (hs : s < n) (f : Nat → Bool) :
    (List.range n).countP (fun j => f ((j + n - s) % n)) = (List.range n).countP f := by
  have h1 : List.range n = List.range s ++ (List.range (n - s)).map (fun x => x + s) := by
    have h := range_add_eq s (n - s)
    have hsum : s + (n - s) = n := by omega
    rwa [hsum] at h
  have h2 : List.range n = List.range (n - s) ++ (List.range s).map (fun x => x + (n - s)) := by
    have h := range_add_eq (n - s) s
    have hsum : (n - s) + s = n := by omega
    rwa [hsum] at h
  have hl : (List.range s).countP (fun j => f ((j + n - s) % n)) =
            ((List.range s).map (fun x => x + (n - s))).countP f := by
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro j hj
    have hjlt : j < s := List.mem_range.mp hj
    have hmod : (j + n - s) % n = j + (n - s) := by
      have heq : j + n - s = j + (n - s) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]
  have hr : ((List.range (n - s)).map (fun x => x + s)).countP (fun j => f ((j + n - s) % n)) =
            (List.range (n - s)).countP f := by
    rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro t ht
    have htlt : t < n - s := List.mem_range.mp ht
    have hmod : (t + s + n - s) % n = t := by
      have heq : t + s + n - s = t + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]
  calc
    (List.range n).countP (fun j => f ((j + n - s) % n))
        = (List.range s).countP (fun j => f ((j + n - s) % n)) +
          ((List.range (n - s)).map (fun x => x + s)).countP (fun j => f ((j + n - s) % n)) := by
          rw [h1, List.countP_append]
    _ = ((List.range s).map (fun x => x + (n - s))).countP f + (List.range (n - s)).countP f := by
          rw [hl, hr]
    _ = (List.range (n - s)).countP f + ((List.range s).map (fun x => x + (n - s))).countP f :=
          Nat.add_comm _ _
    _ = (List.range n).countP f := by rw [← List.countP_append, ← h2]

theorem cyclicArcMask_countP {n k s : Nat} (hk : k ≤ n) (hs : s < n) :
    (cyclicArcMask n k s).countP id = k := by
  unfold cyclicArcMask inCyclicArc
  rw [List.countP_map]
  have hfn : (id ∘ fun j => decide ((j + n - s) % n < k)) =
             (fun j => decide ((j + n - s) % n < k)) := rfl
  rw [hfn, countP_range_sub_shift hs (fun t => decide (t < k))]
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (fun x => x + k) := by
    have h := range_add_eq k (n - k)
    have hsum : k + (n - k) = n := by omega
    rwa [hsum] at h
  rw [hsplit, List.countP_append, List.countP_map]
  have hc1 : (List.range k).countP (fun t => decide (t < k)) = k := by
    rw [List.countP_eq_length.mpr (by intro t ht; simp [List.mem_range.mp ht]), List.length_range]
  have hc2 : (List.range (n - k)).countP ((fun t => decide (t < k)) ∘ fun x => x + k) = 0 := by
    apply countP_eq_zero_of_all_false
    intro x _
    simp
  rw [hc1, hc2, Nat.add_zero]

/-- Whether subset A occurs as the cyclic k-arc starting at s in permutation pi. -/
def isArcOf (n k s A : Nat) (π : List Nat) : Bool :=
  posAligned (fun i => A.testBit i) (cyclicArcMask n k s) π

/-- For any k-set A and any start s < n, exactly k! * (n - k)! permutations of [n]
    place A on the cyclic k-arc starting at s. -/
theorem count_perms_isArcOf {n k s A : Nat} (hk : k ≤ n) (hs : s < n) (hcard : card n A = k) :
    (perms (List.range n)).countP (isArcOf n k s A) = fact k * fact (n - k) := by
  unfold isArcOf
  have hl : (List.range n).length = (cyclicArcMask n k s).length := by
    rw [List.length_range, cyclicArcMask_length]
  have hc : (List.range n).countP (fun i => A.testBit i) = (cyclicArcMask n k s).countP id := by
    rw [cyclicArcMask_countP hk hs]
    exact hcard
  have h := count_perms_posMask (fun i => A.testBit i) (cyclicArcMask n k s) (List.range n) hl hc
  rwa [cyclicArcMask_countP hk hs, cyclicArcMask_length] at h

def getElemPred {α : Type} (l : List α) (p : α → Bool) (j : Nat) : Bool :=
  match l[j]? with | none => false | some x => p x

theorem countP_range_getElem {α : Type} (l : List α) (p : α → Bool) :
    (List.range l.length).countP (getElemPred l p) = l.countP p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
    have h0 : getElemPred (a :: t) p 0 = p a := rfl
    rw [h0]
    have hfn : (getElemPred (a :: t) p ∘ Nat.succ) = getElemPred t p := by
      funext j
      rfl
    rw [hfn, ih, Nat.add_comm]

/-- Exact bit characterization of a k-set matching a cyclic k-arc of pi:
    A.testBit pi[j] = inCyclicArc n k s j for all j < n. -/
theorem isArcOf_testBit_eq {n k s A : Nat} {π : List Nat}
    (hk : k ≤ n) (hs : s < n) (hcard : card n A = k)
    (hπ : π ∈ perms (List.range n))
    (harc : isArcOf n k s A π = true) :
    ∀ (j : Nat) (hj : j < n), A.testBit (π[j]'(by rw [mem_perms_range_length hπ]; exact hj)) = inCyclicArc n k s j := by
  have hπlen : π.length = n := mem_perms_range_length hπ
  have hmlen : (cyclicArcMask n k s).length = π.length := by
    rw [cyclicArcMask_length, hπlen]
  have hpos := (posAligned_iff_getElem (fun i => A.testBit i) (cyclicArcMask n k s) π hmlen).mp harc
  let p1 : Nat → Bool := inCyclicArc n k s
  let p2 : Nat → Bool := getElemPred π (fun i => A.testBit i)
  have himp : ∀ j ∈ List.range n, p1 j = true → p2 j = true := by
    intro j hj hp1
    have hjlt : j < n := List.mem_range.mp hj
    have hjπ : j < π.length := by omega
    have hjm : j < (cyclicArcMask n k s).length := by rw [cyclicArcMask_length]; exact hjlt
    have hmget : (cyclicArcMask n k s)[j]'hjm = true := by
      simp only [cyclicArcMask, List.getElem_map, List.getElem_range]
      exact hp1
    have hbit := hpos j hjm hmget
    dsimp only [p2, getElemPred]
    rw [List.getElem?_eq_getElem hjπ]
    exact hbit
  have hcnt1 : (List.range n).countP p1 = k := by
    have := cyclicArcMask_countP hk hs
    unfold cyclicArcMask at this
    rwa [List.countP_map] at this
  have hcnt2 : (List.range n).countP p2 = k := by
    have h1 := countP_range_getElem π (fun i => A.testBit i)
    rw [hπlen] at h1
    calc
      (List.range n).countP p2 = π.countP (fun i => A.testBit i) := h1
      _ = (List.range n).countP (fun i => A.testBit i) := mem_perms_range_countP hπ (fun i => A.testBit i)
      _ = k := hcard
  have heq := eq_of_countP_eq_of_imp (List.range n) p1 p2 himp (hcnt1.trans hcnt2.symm)
  intro j hj
  have h := heq j (List.mem_range.mpr hj)
  have hjπ : j < π.length := by omega
  dsimp only [p1, p2, getElemPred] at h
  rw [List.getElem?_eq_getElem hjπ] at h
  exact h.symm

/-- At most one subset in a k-uniform family can match a fixed (pi, s) cyclic arc. -/
theorem isArcOf_unique_set {n k s A B : Nat} {π : List Nat}
    (hk : k ≤ n) (hs : s < n)
    (hA : A < 2 ^ n) (hAc : card n A = k)
    (hB : B < 2 ^ n) (hBc : card n B = k)
    (hπ : π ∈ perms (List.range n))
    (harcA : isArcOf n k s A π = true) (harcB : isArcOf n k s B π = true) :
    A = B := by
  have hπlen : π.length = n := mem_perms_range_length hπ
  have hbitA := isArcOf_testBit_eq hk hs hAc hπ harcA
  have hbitB := isArcOf_testBit_eq hk hs hBc hπ harcB
  apply eq_of_testBit_eq_below hA hB
  intro x hx
  have hxπ : x ∈ π := (mem_perms_range_iff hπ x).mpr hx
  rcases List.getElem_of_mem hxπ with ⟨j, hjπ, hget⟩
  have hjn : j < n := by omega
  rw [← hget, hbitA j hjn, hbitB j hjn]

/-- If two intersecting k-sets occur as cyclic arcs at s1 and s2 on pi,
    then the cyclic arcs at s1 and s2 intersect in Z_n. -/
theorem isArcOf_intersects_imp {n k s₁ s₂ A B : Nat} {π : List Nat}
    (hk : k ≤ n) (hs₁ : s₁ < n) (hs₂ : s₂ < n)
    (hAc : card n A = k) (hBc : card n B = k)
    (hπ : π ∈ perms (List.range n))
    (harcA : isArcOf n k s₁ A π = true) (harcB : isArcOf n k s₂ B π = true)
    (hint : Intersects n A B) :
    cyclicArcsIntersect n k s₁ s₂ := by
  have hπlen : π.length = n := mem_perms_range_length hπ
  have hbitA := isArcOf_testBit_eq hk hs₁ hAc hπ harcA
  have hbitB := isArcOf_testBit_eq hk hs₂ hBc hπ harcB
  rcases hint with ⟨x, hx, hAx, hBx⟩
  have hxπ : x ∈ π := (mem_perms_range_iff hπ x).mpr hx
  rcases List.getElem_of_mem hxπ with ⟨j, hjπ, hget⟩
  have hjn : j < n := by omega
  refine ⟨j, hjn, ?_, ?_⟩
  · rw [← hbitA j hjn, hget]; exact hAx
  · rw [← hbitB j hjn, hget]; exact hBx

theorem mod_sub_shift_eq {n s₀ d j : Nat} (hs₀ : s₀ < n) (hd : d < n) (hj : j < n) :
    ((j + n - s₀) % n + n - d) % n = (j + n - (s₀ + d) % n) % n := by
  have ha1 : (j + n - s₀) % n = if s₀ ≤ j then j - s₀ else j + n - s₀ := by
    by_cases hjs : s₀ ≤ j
    · simp only [hjs, ↓reduceIte]
      calc
        (j + n - s₀) % n = ((j - s₀) + n) % n := congrArg (· % n) (by omega)
        _ = (j - s₀) % n := Nat.add_mod_right _ _
        _ = j - s₀ := Nat.mod_eq_of_lt (by omega)
    · simp only [hjs, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  have ha2 : (s₀ + d) % n = if s₀ + d < n then s₀ + d else s₀ + d - n := by
    by_cases hsd : s₀ + d < n
    · simp only [hsd, ↓reduceIte]
      exact Nat.mod_eq_of_lt hsd
    · simp only [hsd, ↓reduceIte]
      calc
        (s₀ + d) % n = ((s₀ + d - n) + n) % n := congrArg (· % n) (by omega)
        _ = (s₀ + d - n) % n := Nat.add_mod_right _ _
        _ = s₀ + d - n := Nat.mod_eq_of_lt (by omega)
  rw [ha1, ha2]
  by_cases hjs : s₀ ≤ j <;> by_cases hsd : s₀ + d < n <;> simp only [hjs, hsd, ↓reduceIte]
  · exact congrArg (· % n) (by omega)
  · calc
      (j - s₀ + n - d) % n = ((j - s₀ + n - d) + n) % n := (Nat.add_mod_right _ _).symm
      _ = (j + n - (s₀ + d - n)) % n := congrArg (· % n) (by omega)
  · calc
      (j + n - s₀ + n - d) % n = ((j + n - (s₀ + d)) + n) % n := congrArg (· % n) (by omega)
      _ = (j + n - (s₀ + d)) % n := Nat.add_mod_right _ _
  · exact congrArg (· % n) (by omega)

/-- Cyclic arc intersection is invariant under simultaneous rotation modulo n. -/
theorem cyclicArcsIntersect_shift {n k s₀ d₁ d₂ : Nat} (hs₀ : s₀ < n) (hd₁ : d₁ < n) (hd₂ : d₂ < n)
    (h : cyclicArcsIntersect n k ((s₀ + d₁) % n) ((s₀ + d₂) % n)) :
    cyclicArcsIntersect n k d₁ d₂ := by
  rcases h with ⟨j, hj, h1, h2⟩
  refine ⟨(j + n - s₀) % n, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · unfold inCyclicArc at h1 ⊢
    rw [mod_sub_shift_eq hs₀ hd₁ hj]; exact h1
  · unfold inCyclicArc at h2 ⊢
    rw [mod_sub_shift_eq hs₀ hd₂ hj]; exact h2

/-- Arc starting at d in [k, n - k] is disjoint from arc starting at 0. -/
theorem not_cyclicArcsIntersect_zero_mid {n k d : Nat} (hd1 : k ≤ d) (hd2 : d ≤ n - k) :
    ¬ cyclicArcsIntersect n k 0 d := by
  rintro ⟨j, hj, h0, hd⟩
  unfold inCyclicArc at h0 hd
  simp only [decide_eq_true_eq] at h0 hd
  have h0' : j < k := by
    have : (j + n - 0) % n = j := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    omega
  have hd' : (j + n - d) % n = j + n - d := Nat.mod_eq_of_lt (by omega)
  omega

/-- Complementary arc pairing: for 1 <= d < k and n >= 2k, the arcs starting at d
    and at n - k + d are completely disjoint in Z_n. -/
theorem not_cyclicArcsIntersect_pair {n k d : Nat} (hn : 2 * k ≤ n) (hd1 : 1 ≤ d) (hd2 : d < k) :
    ¬ cyclicArcsIntersect n k d (n - k + d) := by
  rintro ⟨j, hj, h1, h2⟩
  unfold inCyclicArc at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  by_cases hjd : d ≤ j
  · have hm1 : (j + n - d) % n = j - d := by
      have : j + n - d = (j - d) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (j + n - (n - k + d)) % n = j + k - d := by
      have : j + n - (n - k + d) = j + k - d := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm1 : (j + n - d) % n = j + n - d := Nat.mod_eq_of_lt (by omega)
    omega

/-- Katona's Cyclic Arc Lemma (1972):
    In Z_n with n >= 2k and k >= 1, any pairwise-intersecting family of cyclic k-arcs
    contains at most k arcs. Pure constructive proof via complementary arc pairing. -/
theorem katona_cyclic_arc_lemma (n k : Nat) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (S : Nat → Bool)
    (hint : ∀ s₁ < n, ∀ s₂ < n, S s₁ = true → S s₂ = true → cyclicArcsIntersect n k s₁ s₂) :
    (List.range n).countP S ≤ k := by
  cases hfilt : (List.range n).filter S with
  | nil =>
    rw [List.countP_eq_length_filter, hfilt]
    exact Nat.zero_le k
  | cons s₀ rest =>
    have hs₀_mem : s₀ ∈ (List.range n).filter S := by rw [hfilt]; exact List.mem_cons_self ..
    have ⟨hs₀_r, hs₀_S⟩ := List.mem_filter.mp hs₀_mem
    have hs₀ : s₀ < n := List.mem_range.mp hs₀_r
    let T : Nat → Bool := fun d => S ((s₀ + d) % n)
    have hcount_eq : (List.range n).countP S = (List.range n).countP T :=
      (countP_range_add_shift hs₀ S).symm
    rw [hcount_eq]
    have hT0 : T 0 = true := by
      dsimp only [T]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hs₀]
      exact hs₀_S
    have hTint : ∀ d₁ < n, ∀ d₂ < n, T d₁ = true → T d₂ = true → cyclicArcsIntersect n k d₁ d₂ := by
      intro d₁ hd₁ d₂ hd₂ h1 h2
      have hhi := hint ((s₀ + d₁) % n) (Nat.mod_lt _ (by omega))
                       ((s₀ + d₂) % n) (Nat.mod_lt _ (by omega)) h1 h2
      exact cyclicArcsIntersect_shift hs₀ hd₁ hd₂ hhi
    -- Partition List.range n into [0], [1..k-1], [k..n-k], [n-k+1..n-1]
    have hpart : List.range n =
        [0] ++
        (List.range (k - 1)).map (fun t => t + 1) ++
        (List.range (n - 2 * k + 1)).map (fun t => t + k) ++
        (List.range (k - 1)).map (fun t => t + (n - k + 1)) := by
      have p1 : List.range k = [0] ++ (List.range (k - 1)).map (fun t => t + 1) := by
        have h := range_add_eq 1 (k - 1)
        have hk1 : 1 + (k - 1) = k := by omega
        rw [hk1] at h
        exact h
      have p2 : List.range (n - k + 1) =
          List.range k ++ (List.range (n - 2 * k + 1)).map (fun t => t + k) := by
        have h := range_add_eq k (n - 2 * k + 1)
        have hk2 : k + (n - 2 * k + 1) = n - k + 1 := by omega
        rwa [hk2] at h
      have p3 : List.range n =
          List.range (n - k + 1) ++ (List.range (k - 1)).map (fun t => t + (n - k + 1)) := by
        have h := range_add_eq (n - k + 1) (k - 1)
        have hk3 : (n - k + 1) + (k - 1) = n := by omega
        rwa [hk3] at h
      rw [p3, p2, p1]
    rw [hpart, List.countP_append, List.countP_append, List.countP_append]
    -- Piece 1: [0] contributes <= 1
    have hc0 : [0].countP T ≤ 1 := by
      simp [List.countP_cons]; cases T 0 <;> decide
    -- Piece 3: middle [k..n-k] contributes 0
    have hcmid : ((List.range (n - 2 * k + 1)).map (fun t => t + k)).countP T = 0 := by
      apply countP_eq_zero_of_all_false
      intro d hd
      simp only [List.mem_map, List.mem_range] at hd
      rcases hd with ⟨t, ht, rfl⟩
      cases hTd : T (t + k)
      · rfl
      · exact absurd (hTint 0 (by omega) (t + k) (by omega) hT0 hTd)
          (not_cyclicArcsIntersect_zero_mid (by omega) (by omega))
    -- Pieces 2 + 4: paired sum over t in [0..k-2] contributes <= k - 1
    have hcpair : ((List.range (k - 1)).map (fun t => t + 1)).countP T +
                  ((List.range (k - 1)).map (fun t => t + (n - k + 1))).countP T ≤ k - 1 := by
      rw [List.countP_map, List.countP_map, ← listSum_indicator, ← listSum_indicator, ← listSum_add]
      calc
        listSum (List.range (k - 1))
            (fun t => (if T (t + 1) then 1 else 0) + (if T (t + (n - k + 1)) then 1 else 0))
            ≤ listSum (List.range (k - 1)) (fun _ => 1) := by
              apply listSum_le_listSum
              intro t ht
              have htlt : t < k - 1 := List.mem_range.mp ht
              cases h1 : T (t + 1) <;> cases h2 : T (t + (n - k + 1))
              · decide
              · decide
              · decide
              · have heq : t + (n - k + 1) = n - k + (t + 1) := by omega
                rw [heq] at h2
                exact absurd (hTint (t + 1) (by omega) (n - k + (t + 1)) (by omega) h1 h2)
                  (not_cyclicArcsIntersect_pair hn (by omega) (by omega))
        _ = (List.range (k - 1)).length * 1 := listSum_const _ 1
        _ = k - 1 := by rw [List.length_range, Nat.mul_one]
    omega

/-- PILLAR 3 — Universal Erdős–Ko–Rado Theorem (1961) via Constructive Katona Cycle Method:
    For all n >= 2k and k >= 1, every k-uniform intersecting family F of subsets of [n]
    satisfies |F| <= C(n - 1, k - 1). -/
theorem erdos_ko_rado_katona_all_nk (n k : Nat) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (F : List Nat) (hnd : F.Nodup) (hunif : IsUniform n k F) (hint : IsIntersecting n F) :
    F.length ≤ choose (n - 1) (k - 1) := by
  have hkn : k ≤ n := by omega
  -- Double count triples (A in F, s in range n, pi in perms (range n)) with isArcOf n k s A pi
  let T : Nat := listSum F (fun A => listSum (List.range n) (fun s =>
      (perms (List.range n)).countP (isArcOf n k s A)))
  have hT_lhs : T = F.length * (n * (fact k * fact (n - k))) := by
    dsimp only [T]
    have h1 : listSum F (fun A => listSum (List.range n) (fun s =>
        (perms (List.range n)).countP (isArcOf n k s A)))
        = listSum F (fun _ => n * (fact k * fact (n - k))) := by
      apply listSum_congr
      intro A hA
      have h2 : listSum (List.range n) (fun s => (perms (List.range n)).countP (isArcOf n k s A))
          = listSum (List.range n) (fun _ => fact k * fact (n - k)) := by
        apply listSum_congr
        intro s hs
        exact count_perms_isArcOf hkn (List.mem_range.mp hs) (hunif A hA).2
      rw [h2, listSum_const, List.length_range]
    rw [h1, listSum_const]
  have hT_swap : T = listSum (perms (List.range n)) (fun π =>
      listSum (List.range n) (fun s => F.countP (fun A => isArcOf n k s A π))) := by
    dsimp only [T]
    calc
      listSum F (fun A => listSum (List.range n) (fun s => (perms (List.range n)).countP (isArcOf n k s A)))
          = listSum (List.range n) (fun s => listSum F (fun A => (perms (List.range n)).countP (isArcOf n k s A))) :=
            listSum_swap F (List.range n) _
      _ = listSum (List.range n) (fun s =>
            listSum F (fun A => listSum (perms (List.range n)) (fun π => if isArcOf n k s A π then 1 else 0))) := by
            apply listSum_congr
            intro s _
            apply listSum_congr
            intro A _
            exact (listSum_indicator (perms (List.range n)) (isArcOf n k s A)).symm
      _ = listSum (List.range n) (fun s =>
            listSum (perms (List.range n)) (fun π => listSum F (fun A => if isArcOf n k s A π then 1 else 0))) := by
            apply listSum_congr
            intro s _
            exact listSum_swap F (perms (List.range n)) _
      _ = listSum (perms (List.range n)) (fun π =>
            listSum (List.range n) (fun s => listSum F (fun A => if isArcOf n k s A π then 1 else 0))) :=
            listSum_swap (List.range n) (perms (List.range n)) _
      _ = listSum (perms (List.range n)) (fun π =>
            listSum (List.range n) (fun s => F.countP (fun A => isArcOf n k s A π))) := by
            apply listSum_congr
            intro π _
            apply listSum_congr
            intro s _
            exact listSum_indicator F (fun A => isArcOf n k s A π)
  have hT_rhs : T ≤ fact n * k := by
    rw [hT_swap]
    calc
      listSum (perms (List.range n)) (fun π =>
          listSum (List.range n) (fun s => F.countP (fun A => isArcOf n k s A π)))
          ≤ listSum (perms (List.range n)) (fun _ => k) := by
            apply listSum_le_listSum
            intro π hπ
            let S : Nat → Bool := fun s => F.any (fun A => isArcOf n k s A π)
            have hle_S : listSum (List.range n) (fun s => F.countP (fun A => isArcOf n k s A π)) ≤
                         (List.range n).countP S := by
              rw [← listSum_indicator]
              apply listSum_le_listSum
              intro s hs
              have hsn : s < n := List.mem_range.mp hs
              cases hSs : S s
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hzero : F.countP (fun A => isArcOf n k s A π) = 0 := by
                  apply countP_eq_zero_of_all_false
                  intro A hA
                  dsimp only [S] at hSs
                  cases harc : isArcOf n k s A π
                  · rfl
                  · have hany : F.any (fun B => isArcOf n k s B π) = true :=
                      List.any_eq_true.mpr ⟨A, hA, harc⟩
                    rw [hany] at hSs
                    exact absurd hSs (by decide)
                omega
              · simp only [↓reduceIte]
                rw [List.countP_eq_length_filter]
                apply length_le_one_of_nodup_all_eq (hnd.filter _)
                intro A hA B hB
                have ⟨hAF, harcA⟩ := List.mem_filter.mp hA
                have ⟨hBF, harcB⟩ := List.mem_filter.mp hB
                exact isArcOf_unique_set hkn hsn (hunif A hAF).1 (hunif A hAF).2
                  (hunif B hBF).1 (hunif B hBF).2 hπ harcA harcB
            have hkatona : (List.range n).countP S ≤ k := by
              apply katona_cyclic_arc_lemma n k hk hn S
              intro s₁ hs₁ s₂ hs₂ h1 h2
              rcases List.any_eq_true.mp h1 with ⟨A, hAF, harcA⟩
              rcases List.any_eq_true.mp h2 with ⟨B, hBF, harcB⟩
              exact isArcOf_intersects_imp hkn hs₁ hs₂ (hunif A hAF).2 (hunif B hBF).2
                hπ harcA harcB (hint A hAF B hBF)
            exact Nat.le_trans hle_S hkatona
      _ = (perms (List.range n)).length * k := listSum_const _ k
      _ = fact n * k := by rw [perms_range_length]
  -- Pure-Nat factorial cancellation without division
  have hmain : F.length * (n * (fact k * fact (n - k))) ≤ fact n * k := by
    rw [← hT_lhs]; exact hT_rhs
  have hn_eq : n = (n - 1) + 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hsub_eq : (n - 1) - (k - 1) = n - k := by omega
  have hch := choose_mul_fact (n - 1) (k - 1) (by omega)
  rw [hsub_eq] at hch
  have hfact_n : fact n = n * fact (n - 1) := by
    calc
      fact n = fact ((n - 1) + 1) := congrArg fact hn_eq
      _ = ((n - 1) + 1) * fact (n - 1) := fact_succ (n - 1)
      _ = n * fact (n - 1) := by rw [← hn_eq]
  have hfact_k : fact k = k * fact (k - 1) := by
    calc
      fact k = fact ((k - 1) + 1) := congrArg fact hk_eq
      _ = ((k - 1) + 1) * fact (k - 1) := fact_succ (k - 1)
      _ = k * fact (k - 1) := by rw [← hk_eq]
  have hden_pos : 0 < n * (k * (fact (k - 1) * fact (n - k))) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (fact_pos _) (fact_pos _)))
  have hmul_le : F.length * (n * (k * (fact (k - 1) * fact (n - k)))) ≤
                 choose (n - 1) (k - 1) * (n * (k * (fact (k - 1) * fact (n - k)))) := by
    calc
      F.length * (n * (k * (fact (k - 1) * fact (n - k))))
          = F.length * (n * (fact k * fact (n - k))) := by rw [hfact_k, Nat.mul_assoc]
      _ ≤ fact n * k := hmain
      _ = (n * fact (n - 1)) * k := by rw [hfact_n]
      _ = (n * (choose (n - 1) (k - 1) * (fact (k - 1) * fact (n - k)))) * k := by rw [← hch]
      _ = choose (n - 1) (k - 1) * (n * (k * (fact (k - 1) * fact (n - k)))) := by
            simp only [Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul_le hden_pos

/-- Exact Star Family centered at element 0: all k-subsets of [n] containing 0. -/
def starFamily (n k : Nat) : List Nat :=
  (layer n k).filter (fun A => A.testBit 0)

theorem starFamily_nodup (n k : Nat) : (starFamily n k).Nodup :=
  (layer_nodup n k).filter _

theorem starFamily_uniform (n k : Nat) : IsUniform n k (starFamily n k) := by
  intro A hA
  exact mem_layer.mp (List.mem_filter.mp hA).1

theorem starFamily_intersecting {n k : Nat} (hn : 1 ≤ n) :
    IsIntersecting n (starFamily n k) := by
  intro A hA B hB
  exact ⟨0, by omega, (List.mem_filter.mp hA).2, (List.mem_filter.mp hB).2⟩

theorem testBit_two_mul_add_one (B i : Nat) :
    (2 * B + 1).testBit i = match i with | 0 => true | j + 1 => B.testBit j := by
  cases i with
  | zero =>
    rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm 1, Nat.and_one_is_mod]
    have hmod : (2 * B + 1) % 2 = 1 := by omega
    rw [hmod]; rfl
  | succ j =>
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : (2 * B + 1) / 2 = B := by omega
    rw [hdiv]

theorem card_succ_two_mul_add_one (n B : Nat) :
    card (n + 1) (2 * B + 1) = card n B + 1 := by
  unfold card
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map, testBit_two_mul_add_one]
  have hfn : ((fun i => (2 * B + 1).testBit i) ∘ Nat.succ) = (fun j => B.testBit j) := by
    funext j
    simp [testBit_two_mul_add_one]
  rw [hfn]
  simp

theorem filter_range_two_mul_odd (m : Nat) (p : Nat → Bool) :
    ((List.range (2 * m)).filter (fun A => A.testBit 0 && p A)).length =
    ((List.range m).filter (fun B => p (2 * B + 1))).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.range_succ, List.filter_append, List.length_append]
    have heven : (2 * m).testBit 0 = false := by
      rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm 1, Nat.and_one_is_mod]
      have : (2 * m) % 2 = 0 := by omega
      rw [this]; rfl
    have hodd : (2 * m + 1).testBit 0 = true := testBit_two_mul_add_one m 0
    rw [ih]
    cases hp : p (2 * m + 1) <;>
      simp only [List.filter_cons, List.filter_nil, heven, hodd, hp, Bool.false_and, Bool.true_and,
                 Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons, Nat.add_zero]

/-- Exact cardinality of the Star Family: |starFamily n k| = C(n - 1, k - 1) for 1 <= k <= n. -/
theorem starFamily_length {n k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (starFamily n k).length = choose (n - 1) (k - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold starFamily layer
  rw [List.filter_filter]
  have hpow : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, filter_range_two_mul_odd]
  have hcongr : (List.range (2 ^ n')).filter (fun B => card (n' + 1) (2 * B + 1) == k' + 1) =
                layer n' k' := by
    unfold layer
    apply List.filter_congr
    intro B _
    rw [card_succ_two_mul_add_one]
    simp
  rw [hcongr, layer_length]
  simp

/-- Exact Sharpness Witness for the Erdős–Ko–Rado Theorem:
    For all n >= 2k and k >= 1, starFamily n k is a Nodup, k-uniform, intersecting family
    achieving exact cardinality C(n - 1, k - 1). -/
theorem erdos_ko_rado_star_witness (n k : Nat) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (starFamily n k).Nodup ∧
    IsUniform n k (starFamily n k) ∧
    IsIntersecting n (starFamily n k) ∧
    (starFamily n k).length = choose (n - 1) (k - 1) :=
  ⟨starFamily_nodup n k,
   starFamily_uniform n k,
   starFamily_intersecting (by omega),
   starFamily_length hk (by omega)⟩

end ExtremalSetTheory
