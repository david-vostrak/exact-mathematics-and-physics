-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDiamond.Rat

/-!
# Finite Boolean Lattice Combinatorics, Maximal Chains & Lubell Functionals

Choice-free (`Init`-only, zero Mathlib) formalization of finite ground sets
`U : List Nat` (`U.Nodup`), canonical subsets (`powerset U`), maximal chains
via permutations (`perms U`), first-element and prefix-set chain decompositions,
chain involutions (first-two-element swap, transposition, reversal), and the
exact Lubell and chain-disagreement variance functionals `lubell`, `dFunc`,
`hElem`, `muD`, `alphaO`.
-/

namespace AllLayerDiamond

/-! ## Canonical Subsets `powerset U` -/

/-- Canonical list of all sublists (subsets) of a `Nodup` ground set `U`. -/
def powerset : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => powerset xs ++ (powerset xs).map (x :: ·)

/-- Decidable subset test `S ⊆ T`. -/
def subsetB (S T : List Nat) : Bool :=
  S.all (fun x => decide (x ∈ T))

theorem subsetB_eq_true (S T : List Nat) : subsetB S T = true ↔ ∀ x, x ∈ S → x ∈ T := by
  unfold subsetB; simp [List.all_eq_true]

/-- Strict subset predicate `S ⊂ T` on canonical subsets. -/
def strictSubB (S T : List Nat) : Bool :=
  subsetB S T && decide (S.length < T.length)

theorem nodup_singleton {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hxs : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hxs with ⟨han, has⟩
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    exact han (hinj b a heq ▸ hb)

theorem erase_append_cons_of_not_mem {l r : List Nat} {x : Nat} (hx : x ∉ l) :
    (l ++ x :: r).erase x = l ++ r := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at hx
    have hne : a ≠ x := Ne.symm hx.1
    have hbeq : (a == x) = false := beq_false_of_ne hne
    rw [List.cons_append, List.erase_cons_tail (by simp [hbeq])]
    exact congrArg (a :: ·) (ih hx.2)

theorem mem_powerset_iff (U S : List Nat) : S ∈ powerset U ↔ S.Sublist U := by
  induction U generalizing S with
  | nil =>
    simp only [powerset, List.mem_singleton, List.sublist_nil]
  | cons x xs ih =>
    simp only [powerset, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨T, hT, rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x hT
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

theorem sublist_ext_of_nodup {U S T : List Nat} (hU : U.Nodup)
    (hS : S.Sublist U) (hT : T.Sublist U) (heq : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  induction U generalizing S T with
  | nil =>
    rw [List.sublist_nil.mp hS, List.sublist_nil.mp hT]
  | cons u us ih =>
    rcases List.nodup_cons.mp hU with ⟨hu_not, hus⟩
    cases hS with
    | cons _ hS' =>
      cases hT with
      | cons _ hT' => exact ih hus hS' hT' heq
      | cons_cons _ hT' =>
        exfalso
        have : u ∈ S := (heq u).mpr (List.mem_cons_self ..)
        exact hu_not (hS'.subset this)
    | cons_cons _ hS' =>
      cases hT with
      | cons _ hT' =>
        exfalso
        have : u ∈ T := (heq u).mp (List.mem_cons_self ..)
        exact hu_not (hT'.subset this)
      | cons_cons _ hT' =>
        congr 1
        apply ih hus hS' hT'
        intro x
        constructor
        · intro hx
          have hne : x ≠ u := fun h => hu_not (h ▸ hS'.subset hx)
          rcases List.mem_cons.mp ((heq x).mp (List.mem_cons_of_mem u hx)) with rfl | hxT
          · exact absurd rfl hne
          · exact hxT
        · intro hx
          have hne : x ≠ u := fun h => hu_not (h ▸ hT'.subset hx)
          rcases List.mem_cons.mp ((heq x).mpr (List.mem_cons_of_mem u hx)) with rfl | hxS
          · exact absurd rfl hne
          · exact hxS

theorem powerset_ext {U S T : List Nat} (hU : U.Nodup)
    (hS : S ∈ powerset U) (hT : T ∈ powerset U) (heq : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  sublist_ext_of_nodup hU ((mem_powerset_iff U S).mp hS) ((mem_powerset_iff U T).mp hT) heq

theorem powerset_nodup_elem {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) : S.Nodup :=
  hU.sublist ((mem_powerset_iff U S).mp hS)

theorem powerset_length_le {U S : List Nat} (hS : S ∈ powerset U) : S.length ≤ U.length :=
  ((mem_powerset_iff U S).mp hS).length_le

theorem powerset_subset {U S : List Nat} (hS : S ∈ powerset U) : ∀ x, x ∈ S → x ∈ U :=
  fun _ hx => ((mem_powerset_iff U S).mp hS).subset hx

theorem nodup_powerset {U : List Nat} (hU : U.Nodup) : (powerset U).Nodup := by
  induction U with
  | nil => exact nodup_singleton []
  | cons x xs ih =>
    rcases List.nodup_cons.mp hU with ⟨hxnot, hxs⟩
    have h1 := ih hxs
    have h2 : ((powerset xs).map (x :: ·)).Nodup :=
      nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) h1
    simp only [powerset]
    rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro S hS1 T hT2 heq
    subst heq
    rcases List.mem_map.mp hT2 with ⟨S', _, rfl⟩
    have hxS' : x ∈ x :: S' := List.mem_cons_self ..
    exact hxnot (powerset_subset hS1 x hxS')

theorem powerset_length (U : List Nat) : (powerset U).length = 2 ^ U.length := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    simp only [powerset, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem filter_mem_powerset (U : List Nat) (p : Nat → Bool) : U.filter p ∈ powerset U :=
  (mem_powerset_iff U _).mpr (List.filter_sublist)

theorem erase_sublist_erase {U S : List Nat} (hU : U.Nodup) (hS : S.Sublist U) (o : Nat) :
    S.erase o |>.Sublist (U.erase o) := by
  induction hS with
  | slnil => exact List.Sublist.slnil
  | cons x h ih =>
    rcases List.nodup_cons.mp hU with ⟨hxnot, hxs⟩
    by_cases hxo : x = o
    · subst hxo
      rw [List.erase_cons_head]
      have hnotS : x ∉ _ := fun hm => hxnot (h.subset hm)
      rw [List.erase_of_not_mem hnotS]
      exact h
    · have hbeq : (x == o) = false := beq_false_of_ne hxo
      rw [List.erase_cons_tail (by simp [hbeq])]
      exact List.Sublist.cons x (ih hxs)
  | cons_cons x h ih =>
    rcases List.nodup_cons.mp hU with ⟨hxnot, hxs⟩
    by_cases hxo : x = o
    · subst hxo
      rw [List.erase_cons_head, List.erase_cons_head]
      exact h
    · have hbeq : (x == o) = false := beq_false_of_ne hxo
      rw [List.erase_cons_tail (by simp [hbeq]), List.erase_cons_tail (by simp [hbeq])]
      exact List.Sublist.cons_cons x (ih hxs)

theorem erase_mem_powerset {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) (o : Nat) :
    S.erase o ∈ powerset (U.erase o) :=
  (mem_powerset_iff _ _).mpr (erase_sublist_erase hU ((mem_powerset_iff U S).mp hS) o)

theorem count_powerset_size (U : List Nat) (k : Nat) :
    ((powerset U).filter (fun S => S.length == k)).length = choose U.length k := by
  induction U generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | cons x xs ih =>
    simp only [powerset, List.filter_append, List.length_append, List.filter_map, List.length_map, List.length_cons]
    cases k with
    | zero =>
      rw [choose_zero, ih 0]
      have h0 : ((powerset xs).filter (fun S => ((x :: S).length == 0))).length = 0 := by
        have hempty : (powerset xs).filter (fun S => ((x :: S).length == 0)) = [] := by
          rw [filter_eq_nil_iff']
          intro S _; simp
        rw [hempty]; rfl
      have h1 : choose xs.length 0 = 1 := choose_zero xs.length
      simp only [Function.comp_def] at *
      rw [h0, h1]
    | succ k =>
      simp only [choose, Function.comp_def, List.length_cons]
      have heq : (fun S : List Nat => (S.length + 1 == k + 1)) = (fun S : List Nat => (S.length == k)) := by
        funext S; simp
      rw [heq, ih (k + 1), ih k, Nat.add_comm]

/-- Canonical subset equality: if `S, T ∈ powerset U`, `S ⊆ T`, and `|S| = |T|`, then `S = T`. -/
theorem eq_of_subset_of_length_eq {U S T : List Nat} (hU : U.Nodup)
    (hS : S ∈ powerset U) (hT : T ∈ powerset U)
    (hsub : ∀ x, x ∈ S → x ∈ T) (hlen : S.length = T.length) : S = T := by
  have hSn := powerset_nodup_elem hU hS
  have hTn := powerset_nodup_elem hU hT
  have hperm : S.Perm T := by
    -- By pigeonhole: nodup S ⊆ T with |S| = |T| implies every y ∈ T is in S
    have hrev : ∀ y, y ∈ T → y ∈ S := by
      -- Prove more generally: ∀ A B, A.Nodup → B.Nodup → (∀ x ∈ A, x ∈ B) → B.length ≤ A.length → ∀ y ∈ B, y ∈ A
      have hgen : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ x, x ∈ A → x ∈ B) →
          B.length ≤ A.length → ∀ y, y ∈ B → y ∈ A := by
        intro A; induction A with
        | nil =>
          intro B _ _ _ hle y hy
          cases B with
          | nil => exact absurd hy (List.not_mem_nil)
          | cons _ _ => simp at hle
        | cons a as iha =>
          intro B hA hB hAB hle y hy
          rcases List.nodup_cons.mp hA with ⟨hanot, has⟩
          by_cases hya : y = a
          · subst hya; exact List.mem_cons_self ..
          · right
            have haB : a ∈ B := hAB a (List.mem_cons_self ..)
            have hBe : (B.erase a).Nodup := hB.erase a
            have hsub' : ∀ x, x ∈ as → x ∈ B.erase a := by
              intro x hx
              have hxa : x ≠ a := fun h => hanot (h ▸ hx)
              exact (mem_erase_of_ne' hxa).mpr (hAB x (List.mem_cons_of_mem a hx))
            have hlenB : (B.erase a).length = B.length - 1 := length_erase_of_mem' haB
            have hposB : 0 < B.length := List.length_pos_of_mem haB
            have hle' : (B.erase a).length ≤ as.length := by
              simp only [List.length_cons] at hle; omega
            exact iha (B.erase a) has hBe hsub' hle' y ((mem_erase_of_ne' hya).mpr hy)
      exact hgen S T hSn hTn hsub (by omega)
    exact (perm_ext_iff_of_nodup' hSn hTn).mpr (fun x => ⟨hsub x, hrev x⟩)
  exact powerset_ext hU hS hT (fun x => hperm.mem_iff)

theorem length_le_of_nodup_subset {A B : List Nat} (hA : A.Nodup) (hsub : ∀ x, x ∈ A → x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rcases List.nodup_cons.mp hA with ⟨hanot, has⟩
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ as → x ∈ B.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hanot (h ▸ hx)
      exact (mem_erase_of_ne' hxa).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := ih has hsub'
    have hlenB : (B.erase a).length = B.length - 1 := length_erase_of_mem' haB
    have hposB : 0 < B.length := List.length_pos_of_mem haB
    simp only [List.length_cons]; omega

theorem strict_sub_iff {U S T : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) (hT : T ∈ powerset U) :
    strictSubB S T = true ↔ (∀ x, x ∈ S → x ∈ T) ∧ S ≠ T := by
  unfold strictSubB
  simp only [Bool.and_eq_true, subsetB_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, hlt⟩
    exact ⟨hsub, fun h => by rw [h] at hlt; omega⟩
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, ?_⟩
    have hle := length_le_of_nodup_subset (powerset_nodup_elem hU hS) hsub
    by_cases heq : S.length = T.length
    · exact absurd (eq_of_subset_of_length_eq hU hS hT hsub heq) hne
    · omega

/-! ## Permutations (Maximal Chains) `perms U` -/

/-- Insert `x` at every position in a list `ys`. -/
def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- All permutations (maximal chains) of a `Nodup` list `U`. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

theorem mem_insertAll_iff (x : Nat) (ys π : List Nat) :
    π ∈ insertAll x ys ↔ ∃ l r, ys = l ++ r ∧ π = l ++ x :: r := by
  induction ys generalizing π with
  | nil =>
    simp only [insertAll, List.mem_singleton]
    constructor
    · intro h; exact ⟨[], [], rfl, h⟩
    · rintro ⟨l, r, hlr, rfl⟩
      cases l <;> cases r <;> simp at hlr ⊢
  | cons y ys ih =>
    simp only [insertAll, List.mem_cons, List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨σ, ⟨l, r, hys, rfl⟩, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · exact ⟨y :: l, r, by simp [hys], rfl⟩
    · rintro ⟨l, r, hlr, rfl⟩
      cases l with
      | nil =>
        simp only [List.nil_append] at hlr ⊢
        exact Or.inl (by rw [hlr])
      | cons a l' =>
        simp only [List.cons_append, List.cons.injEq] at hlr
        rcases hlr with ⟨rfl, rfl⟩
        exact Or.inr ⟨l' ++ x :: r, ⟨l', r, rfl, rfl⟩, rfl⟩

theorem mem_perms_iff (U π : List Nat) : π ∈ perms U ↔ π.Perm U := by
  induction U generalizing π with
  | nil =>
    simp only [perms, List.mem_singleton, List.perm_nil]
  | cons x xs ih =>
    simp only [perms, List.mem_flatMap, ih, mem_insertAll_iff]
    constructor
    · rintro ⟨σ, hσ, l, r, rfl, rfl⟩
      exact (List.perm_middle (a := x) (l₁ := l) (l₂ := r)).trans (List.Perm.cons x hσ)
    · intro h
      have hx : x ∈ π := h.mem_iff.mpr (List.mem_cons_self ..)
      rcases List.append_of_mem hx with ⟨l, r, rfl⟩
      have hperm : (l ++ r).Perm xs := by
        have h1 : (x :: (l ++ r)).Perm (l ++ x :: r) := List.perm_middle.symm
        exact (List.perm_cons x).mp (h1.trans h)
      exact ⟨l ++ r, hperm, l, r, rfl, rfl⟩

theorem nodup_insertAll {x : Nat} {ys : List Nat} (hx : x ∉ ys) : (insertAll x ys).Nodup := by
  induction ys with
  | nil => exact nodup_singleton [x]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    rcases hx with ⟨hxy, hxin⟩
    have htail : ((insertAll x ys).map (y :: ·)).Nodup :=
      nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (ih hxin)
    refine List.nodup_cons.mpr ⟨?_, htail⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨σ, _, heq⟩
    exact hxy (List.cons.inj heq).1.symm

theorem nodup_perms {U : List Nat} (hU : U.Nodup) : (perms U).Nodup := by
  induction U with
  | nil => exact nodup_singleton []
  | cons x xs ih =>
    rcases List.nodup_cons.mp hU with ⟨hxnot, hxs⟩
    have hps := ih hxs
    simp only [perms]
    have hgen : ∀ (L : List (List Nat)), L.Nodup → (∀ σ, σ ∈ L → σ.Perm xs) →
        (L.flatMap (insertAll x)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons σ L ihL =>
        intro hL hperm
        rcases List.nodup_cons.mp hL with ⟨hσnot, hL'⟩
        have hσp := hperm σ (List.mem_cons_self ..)
        have hxσ : x ∉ σ := fun hm => hxnot (hσp.mem_iff.mp hm)
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨nodup_insertAll hxσ, ihL hL' (fun τ hτ => hperm τ (List.mem_cons_of_mem σ hτ)), ?_⟩
        intro π1 h1 π2 h2 heq
        subst heq
        rcases (mem_insertAll_iff x σ π1).mp h1 with ⟨l1, r1, hσ_eq, hπ1⟩
        rcases List.mem_flatMap.mp h2 with ⟨τ, hτL, h2'⟩
        rcases (mem_insertAll_iff x τ π1).mp h2' with ⟨l2, r2, hτ_eq, hπ2⟩
        have hτp := hperm τ (List.mem_cons_of_mem σ hτL)
        have hxτ : x ∉ τ := fun hm => hxnot (hτp.mem_iff.mp hm)
        have he1 : π1.erase x = σ := by
          rw [hπ1, hσ_eq]
          exact erase_append_cons_of_not_mem (fun hm => hxσ (hσ_eq ▸ List.mem_append_left r1 hm))
        have he2 : π1.erase x = τ := by
          rw [hπ2, hτ_eq]
          exact erase_append_cons_of_not_mem (fun hm => hxτ (hτ_eq ▸ List.mem_append_left r2 hm))
        exact hσnot (he1 ▸ he2 ▸ hτL)
    exact hgen (perms xs) hps (fun σ hσ => (mem_perms_iff xs σ).mp hσ)

theorem length_insertAll (x : Nat) (ys : List Nat) : (insertAll x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [insertAll, List.length_cons, List.length_map, ih]

theorem length_perms (U : List Nat) : (perms U).length = fact U.length := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    simp only [perms, List.length_cons, fact]
    have hflat : ∀ (L : List (List Nat)), (∀ σ, σ ∈ L → σ.length = xs.length) →
        (L.flatMap (insertAll x)).length = L.length * (xs.length + 1) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons σ L ihL =>
        intro hlen
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          length_insertAll, hlen σ (List.mem_cons_self ..),
          ihL (fun τ hτ => hlen τ (List.mem_cons_of_mem σ hτ))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat (perms xs) (fun σ hσ => ((mem_perms_iff xs σ).mp hσ).length_eq), ih, Nat.mul_comm]

/-! ## Chain Membership `onChain` and Core Permutations Decompositions -/

/-- `onChain π S = true` iff subset `S` equals the prefix set `π.take S.length` of chain `π`. -/
def onChain (π S : List Nat) : Bool :=
  S.all (fun x => decide (x ∈ π.take S.length))

theorem onChain_iff (π S : List Nat) :
    onChain π S = true ↔ ∀ x, x ∈ S → x ∈ π.take S.length := by
  unfold onChain; simp [List.all_eq_true]

theorem onChain_perm_take {U π S : List Nat} (hU : U.Nodup) (hπ : π ∈ perms U) (hS : S ∈ powerset U) :
    onChain π S = true ↔ (π.take S.length).Perm S := by
  have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
  have hπn : π.Nodup := hπp.nodup_iff.mpr hU
  have hSn : S.Nodup := powerset_nodup_elem hU hS
  have hSlen : S.length ≤ π.length := by rw [hπp.length_eq]; exact powerset_length_le hS
  have htkn : (π.take S.length).Nodup := hπn.sublist (List.take_sublist S.length π)
  have htklen : (π.take S.length).length = S.length := List.length_take_of_le hSlen
  constructor
  · intro hon
    have hsub : ∀ x, x ∈ S → x ∈ π.take S.length := (onChain_iff π S).mp hon
    -- S.Nodup, (π.take S.length).Nodup, S ⊆ π.take S.length, same length → Perm.
    have hrev : ∀ y, y ∈ π.take S.length → y ∈ S := by
      -- Reuse pigeonhole argument
      have hgen : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ x, x ∈ A → x ∈ B) →
          B.length ≤ A.length → ∀ y, y ∈ B → y ∈ A := by
        intro A; induction A with
        | nil =>
          intro B _ _ _ hle y hy
          cases B with | nil => exact absurd hy List.not_mem_nil | cons _ _ => simp at hle
        | cons a as iha =>
          intro B hA hB hAB hle y hy
          rcases List.nodup_cons.mp hA with ⟨hanot, has⟩
          by_cases hya : y = a
          · subst hya; exact List.mem_cons_self ..
          · right
            have haB : a ∈ B := hAB a (List.mem_cons_self ..)
            have hBe : (B.erase a).Nodup := hB.erase a
            have hsub' : ∀ x, x ∈ as → x ∈ B.erase a := fun x hx =>
              (mem_erase_of_ne' (fun h => hanot (by rw [← h]; exact hx))).mpr (hAB x (List.mem_cons_of_mem a hx))
            have hlenB : (B.erase a).length = B.length - 1 := length_erase_of_mem' haB
            have hposB : 0 < B.length := List.length_pos_of_mem haB
            exact iha (B.erase a) has hBe hsub' (by simp only [List.length_cons] at hle; omega) y
              ((mem_erase_of_ne' hya).mpr hy)
      exact hgen S (π.take S.length) hSn htkn hsub (by omega)
    exact (perm_ext_iff_of_nodup' htkn hSn).mpr (fun x => ⟨hrev x, hsub x⟩)
  · intro hperm
    exact (onChain_iff π S).mpr (fun x hx => hperm.mem_iff.mpr hx)

/-- If two sets `S, T ∈ powerset U` both lie on chain `π`, they are comparable (`S ⊆ T ∨ T ⊆ S`). -/
theorem onChain_comparable {U π S T : List Nat} (hU : U.Nodup) (hπ : π ∈ perms U)
    (hS : S ∈ powerset U) (hT : T ∈ powerset U)
    (h1 : onChain π S = true) (h2 : onChain π T = true) :
    (∀ x, x ∈ S → x ∈ T) ∨ (∀ x, x ∈ T → x ∈ S) := by
  have p1 := (onChain_perm_take hU hπ hS).mp h1
  have p2 := (onChain_perm_take hU hπ hT).mp h2
  have htake_sub : ∀ (a b : Nat), a ≤ b → ∀ x, x ∈ π.take a → x ∈ π.take b := by
    intro a b hab x hx
    have hsub : (π.take a).Sublist (π.take b) := by
      have : π.take a = (π.take b).take a := by
        rw [List.take_take, Nat.min_eq_left hab]
      rw [this]; exact List.take_sublist a (π.take b)
    exact hsub.subset hx
  by_cases hlen : S.length ≤ T.length
  · left; intro x hx
    exact p2.mem_iff.mp (htake_sub S.length T.length hlen x (p1.mem_iff.mpr hx))
  · right; intro x hx
    exact p1.mem_iff.mp (htake_sub T.length S.length (by omega) x (p2.mem_iff.mpr hx))

/-- First-element decomposition of sums over `perms U` (for `U ≠ []`):
    `∑_{π ∈ perms U} f π ≈ ∑_{x ∈ U} ∑_{σ ∈ perms (U.erase x)} f (x :: σ)`. -/
theorem sumQ_perms_first_elem {U : List Nat} (hU : U.Nodup) (hne : U ≠ []) (f : List Nat → Q) :
    sumQ (perms U) f ≈ sumQ U (fun x => sumQ (perms (U.erase x)) (fun σ => f (x :: σ))) := by
  let L := U.flatMap (fun x => (perms (U.erase x)).map (x :: ·))
  have hL_nodup : L.Nodup := by
    have hgen : ∀ (V : List Nat), V.Nodup → (∀ x, x ∈ V → x ∈ U) →
        (V.flatMap (fun x => (perms (U.erase x)).map (x :: ·))).Nodup := by
      intro V; induction V with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hV hVU
        rcases List.nodup_cons.mp hV with ⟨hxnot, hxs⟩
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        have hmap_nd : ((perms (U.erase x)).map (x :: ·)).Nodup :=
          nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (nodup_perms (hU.erase x))
        refine ⟨hmap_nd, ih hxs (fun y hy => hVU y (List.mem_cons_of_mem x hy)), ?_⟩
        intro π1 h1 π2 h2 heq; subst heq
        rcases List.mem_map.mp h1 with ⟨σ1, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨y, hy, h2'⟩
        rcases List.mem_map.mp h2' with ⟨σ2, _, heq2⟩
        have hxy : y = x := (List.cons.inj heq2).1
        exact hxnot (hxy ▸ hy)
    exact hgen U hU (fun _ h => h)
  have hperm : (perms U).Perm L := by
    rw [perm_ext_iff_of_nodup' (nodup_perms hU) hL_nodup]
    intro π
    rw [mem_perms_iff]
    simp only [L, List.mem_flatMap, List.mem_map, mem_perms_iff]
    constructor
    · intro hπ
      cases π with
      | nil => exact absurd (List.perm_nil.mp hπ.symm) hne
      | cons x σ =>
        have hxU : x ∈ U := hπ.mem_iff.mp (List.mem_cons_self ..)
        refine ⟨x, hxU, σ, ?_, rfl⟩
        have h1 : (x :: σ).Perm (x :: U.erase x) := hπ.trans (perm_cons_erase' hxU)
        exact (List.perm_cons x).mp h1
    · rintro ⟨x, hxU, σ, hσ, rfl⟩
      exact (List.Perm.cons x hσ).trans (perm_cons_erase' hxU).symm
  have hsumL : sumQ L f ≈ sumQ U (fun x => sumQ (perms (U.erase x)) (fun σ => f (x :: σ))) := by
    refine Q.eq_trans (sumQ_flatMap _ _ f) (sumQ_congr (fun x _ => ?_))
    rw [sumQ_map]; exact Q.eq_refl _
  exact Q.eq_trans (sumQ_perm hperm f) hsumL

/-! ## Prefix-Set Decomposition, Involutions & Functional Definitions -/

/-- Check if `onChain (o :: σ) S` reduces to `onChain σ (S.erase o)` for `S ≠ []`. -/
theorem onChain_cons_iff {U : List Nat} (hU : U.Nodup) {o : Nat} {σ S : List Nat}
    (hπ : (o :: σ) ∈ perms U) (hS : S ∈ powerset U) (hne : S ≠ []) :
    onChain (o :: σ) S = true ↔ o ∈ S ∧ onChain σ (S.erase o) = true := by
  have hπp : (o :: σ).Perm U := (mem_perms_iff U _).mp hπ
  have hπn : (o :: σ).Nodup := hπp.nodup_iff.mpr hU
  rcases List.nodup_cons.mp hπn with ⟨ho_not_σ, hσn⟩
  have hSn : S.Nodup := powerset_nodup_elem hU hS
  have hSpos : 1 ≤ S.length := by cases S with | nil => exact absurd rfl hne | cons _ _ => simp
  have htk : (o :: σ).take S.length = o :: σ.take (S.length - 1) := by
    cases hlen : S.length with
    | zero => omega
    | succ k => simp
  constructor
  · intro hon
    have hperm := (onChain_perm_take hU hπ hS).mp hon
    have hoS : o ∈ S := hperm.mem_iff.mp (by rw [htk]; exact List.mem_cons_self ..)
    refine ⟨hoS, ?_⟩
    have hSlen : (S.erase o).length = S.length - 1 := length_erase_of_mem' hoS
    rw [onChain_iff]
    intro x hx
    have hne_xo : x ≠ o := fun h => by subst h; exact absurd hx (nodup_not_mem_erase' hSn)
    have hxS : x ∈ S := List.mem_of_mem_erase hx
    have hx_tk : x ∈ o :: σ.take (S.length - 1) := by
      rw [← htk]; exact (onChain_iff _ _).mp hon x hxS
    rcases List.mem_cons.mp hx_tk with rfl | hx'
    · exact absurd rfl hne_xo
    · rw [hSlen]; exact hx'
  · rintro ⟨hoS, hon'⟩
    have hSlen : (S.erase o).length = S.length - 1 := length_erase_of_mem' hoS
    rw [onChain_iff, htk]
    intro x hx
    by_cases hxo : x = o
    · subst hxo; exact List.mem_cons_self ..
    · right
      rw [← hSlen]
      exact (onChain_iff _ _).mp hon' x ((mem_erase_of_ne' hxo).mpr hx)

/-- First-two-element swap on permutations: `x :: y :: τ ↦ y :: x :: τ`. -/
def swap12 : List Nat → List Nat
  | x :: y :: τ => y :: x :: τ
  | l => l

theorem swap12_invol (π : List Nat) : swap12 (swap12 π) = π := by
  cases π with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons y τ => rfl

theorem swap12_perm (π : List Nat) : (swap12 π).Perm π := by
  cases π with
  | nil => exact List.Perm.nil
  | cons x rest =>
    cases rest with
    | nil => exact List.Perm.refl _
    | cons y τ => exact List.Perm.swap x y τ

theorem onChain_swap12 {π S : List Nat} (hge : 2 ≤ S.length) :
    onChain (swap12 π) S = onChain π S := by
  cases π with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons y τ =>
      have hsub : ∃ k, S.length = k + 2 := ⟨S.length - 2, by omega⟩
      rcases hsub with ⟨k, hk⟩
      unfold onChain swap12
      rw [hk]
      have hmem : ∀ z, (z ∈ (y :: x :: τ).take (k + 2)) ↔ (z ∈ (x :: y :: τ).take (k + 2)) := by
        intro z
        simp only [List.take_succ_cons, List.mem_cons]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
      congr 1
      funext z
      exact decide_eq_decide.mpr (hmem z)

/-- Elementwise transposition of two natural numbers `d, d'`. -/
def swapVal (d d' z : Nat) : Nat :=
  if z = d then d' else if z = d' then d else z

theorem swapVal_invol (d d' z : Nat) : swapVal d d' (swapVal d d' z) = z := by
  unfold swapVal
  by_cases h1 : z = d
  · subst h1; simp
  · by_cases h2 : z = d'
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem map_swapVal_invol (d d' : Nat) (l : List Nat) :
    (l.map (swapVal d d')).map (swapVal d d') = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, swapVal_invol, ih]

theorem map_swapVal_perm {U : List Nat} (hU : U.Nodup) {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U) :
    (U.map (swapVal d d')).Perm U := by
  have hnd : (U.map (swapVal d d')).Nodup :=
    nodup_map_of_inj (fun a b h => by
      have := congrArg (swapVal d d') h
      rw [swapVal_invol, swapVal_invol] at this; exact this) hU
  rw [perm_ext_iff_of_nodup' hnd hU]
  intro z
  constructor
  · intro hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    unfold swapVal
    split
    · exact hd'
    · split
      · exact hd
      · exact hw
  · intro hz
    refine List.mem_map.mpr ⟨swapVal d d' z, ?_, swapVal_invol d d' z⟩
    unfold swapVal
    split
    · exact hd'
    · split
      · exact hd
      · exact hz

/-- First-two-element swap invariance on `perms U`. -/
theorem sumQ_perms_swap12 {U : List Nat} (hU : U.Nodup) (f : List Nat → Q) :
    sumQ (perms U) (fun π => f (swap12 π)) ≈ sumQ (perms U) f := by
  exact sumQ_bij (nodup_perms hU) (nodup_perms hU) swap12 swap12
    (fun π hπ => (mem_perms_iff U _).mpr ((swap12_perm π).trans ((mem_perms_iff U π).mp hπ)))
    (fun π hπ => (mem_perms_iff U _).mpr ((swap12_perm π).trans ((mem_perms_iff U π).mp hπ)))
    (fun π _ => swap12_invol π) (fun π _ => swap12_invol π)
    (fun π => f (swap12 π)) f (fun _ _ => Q.eq_refl _)

/-- Elementwise transposition invariance on `perms U`. -/
theorem sumQ_perms_transpose {U : List Nat} (hU : U.Nodup) {d d' : Nat} (hd : d ∈ U) (hd' : d' ∈ U)
    (f : List Nat → Q) :
    sumQ (perms U) (fun π => f (π.map (swapVal d d'))) ≈ sumQ (perms U) f := by
  have hmem : ∀ π, π ∈ perms U → π.map (swapVal d d') ∈ perms U := by
    intro π hπ
    have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
    exact (mem_perms_iff U _).mpr ((hπp.map (swapVal d d')).trans (map_swapVal_perm hU hd hd'))
  exact sumQ_bij (nodup_perms hU) (nodup_perms hU) (List.map (swapVal d d')) (List.map (swapVal d d'))
    hmem hmem (fun π _ => map_swapVal_invol d d' π) (fun π _ => map_swapVal_invol d d' π)
    (fun π => f (π.map (swapVal d d'))) f (fun _ _ => Q.eq_refl _)

/-- Reversal invariance on `perms U`. -/
theorem sumQ_perms_reverse {U : List Nat} (hU : U.Nodup) (f : List Nat → Q) :
    sumQ (perms U) (fun π => f π.reverse) ≈ sumQ (perms U) f := by
  have hmem : ∀ π, π ∈ perms U → π.reverse ∈ perms U := by
    intro π hπ
    exact (mem_perms_iff U _).mpr ((List.reverse_perm π).trans ((mem_perms_iff U π).mp hπ))
  exact sumQ_bij (nodup_perms hU) (nodup_perms hU) List.reverse List.reverse
    hmem hmem (fun π _ => List.reverse_reverse π) (fun π _ => List.reverse_reverse π)
    (fun π => f π.reverse) f (fun _ _ => Q.eq_refl _)

/-- Prefix-set decomposition of sums over `perms U` restricted to chains hitting `S`:
    `∑_{π ∈ (perms U).filter (onChain · S)} f π ≈ ∑_{π1 ∈ perms S} ∑_{π2 ∈ perms (U \ S)} f (π1 ++ π2)`. -/
theorem sumQ_perms_prefix_split {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) (f : List Nat → Q) :
    let Urest := U.filter (fun x => !(x ∈ S))
    sumQ ((perms U).filter (fun π => onChain π S)) f ≈
    sumQ (perms S) (fun π1 => sumQ (perms Urest) (fun π2 => f (π1 ++ π2))) := by
  intro Urest
  have hSn : S.Nodup := powerset_nodup_elem hU hS
  have hRn : Urest.Nodup := hU.filter _
  have hU_split : (S ++ Urest).Perm U := by
    have hnd : (S ++ Urest).Nodup := by
      rw [List.nodup_append]
      refine ⟨hSn, hRn, ?_⟩
      intro x hxS y hyR heq; subst heq
      simp only [Urest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hyR
      exact hyR.2 hxS
    rw [perm_ext_iff_of_nodup' hnd hU]
    intro x
    simp only [Urest, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro (hxS | ⟨hxU, _⟩)
      · exact powerset_subset hS x hxS
      · exact hxU
    · intro hxU
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hxU, hxS⟩
  let L := (perms S).flatMap (fun π1 => (perms Urest).map (fun π2 => π1 ++ π2))
  have hL_nd : L.Nodup := by
    have hgen : ∀ (A : List (List Nat)), A.Nodup → (∀ π1, π1 ∈ A → π1.length = S.length) →
        (A.flatMap (fun π1 => (perms Urest).map (fun π2 => π1 ++ π2))).Nodup := by
      intro A; induction A with
      | nil => intro _ _; exact List.nodup_nil
      | cons π1 As ih =>
        intro hA hlen
        rcases List.nodup_cons.mp hA with ⟨hπ1not, hAs⟩
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        have hmap_nd : ((perms Urest).map (fun π2 => π1 ++ π2)).Nodup :=
          nodup_map_of_inj (fun _ _ h => List.append_cancel_left h) (nodup_perms hRn)
        refine ⟨hmap_nd, ih hAs (fun x hx => hlen x (List.mem_cons_of_mem π1 hx)), ?_⟩
        intro p1 h1 p2 h2 heq; subst heq
        rcases List.mem_map.mp h1 with ⟨π2, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨π1', hπ1', h2'⟩
        rcases List.mem_map.mp h2' with ⟨π2', _, heq2⟩
        have hlen1 := hlen π1 (List.mem_cons_self ..)
        have hlen2 := hlen π1' (List.mem_cons_of_mem π1 hπ1')
        have htake := congrArg (List.take S.length) heq2
        rw [← hlen2, List.take_left, hlen2, ← hlen1, List.take_left] at htake
        exact hπ1not (htake ▸ hπ1')
    exact hgen (perms S) (nodup_perms hSn) (fun π1 hπ1 => ((mem_perms_iff S π1).mp hπ1).length_eq)
  have hfilt_nd : ((perms U).filter (fun π => onChain π S)).Nodup := (nodup_perms hU).filter _
  have hperm : ((perms U).filter (fun π => onChain π S)).Perm L := by
    rw [perm_ext_iff_of_nodup' hfilt_nd hL_nd]
    intro π
    simp only [L, List.mem_filter, List.mem_flatMap, List.mem_map, mem_perms_iff]
    constructor
    · rintro ⟨hπU, hon⟩
      have hp1 : (π.take S.length).Perm S := (onChain_perm_take hU ((mem_perms_iff U π).mpr hπU) hS).mp hon
      have hp2 : (π.drop S.length).Perm Urest := by
        have hcat : (π.take S.length ++ π.drop S.length).Perm (S ++ Urest) := by
          rw [List.take_append_drop]; exact hπU.trans hU_split.symm
        exact (List.perm_append_left_iff S).mp (hp1.symm.append_right (π.drop S.length) |>.trans hcat)
      exact ⟨π.take S.length, hp1, π.drop S.length, hp2, List.take_append_drop S.length π⟩
    · rintro ⟨π1, hp1, π2, hp2, rfl⟩
      have hπU : (π1 ++ π2).Perm U := (hp1.append hp2).trans hU_split
      refine ⟨hπU, (onChain_perm_take hU ((mem_perms_iff U _).mpr hπU) hS).mpr ?_⟩
      rw [← hp1.length_eq, List.take_left]
      exact hp1
  have hsumL : sumQ L f ≈ sumQ (perms S) (fun π1 => sumQ (perms Urest) (fun π2 => f (π1 ++ π2))) := by
    refine Q.eq_trans (sumQ_flatMap _ _ f) (sumQ_congr (fun π1 _ => ?_))
    rw [sumQ_map]; exact Q.eq_refl _
  exact Q.eq_trans (sumQ_perm hperm f) hsumL

/-- Exact count of maximal chains hitting `S ∈ powerset U`: `|S|! * (|U| - |S|)!`. -/
theorem count_perms_onChain {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    ((perms U).filter (fun π => onChain π S)).length = fact S.length * fact (U.length - S.length) := by
  have h1 := sumQ_perms_prefix_split hU hS (fun _ => (1 : Q))
  have hlhs : sumQ ((perms U).filter (fun π => onChain π S)) (fun _ => (1 : Q)) ≈
      Q.ofNat ((perms U).filter (fun π => onChain π S)).length :=
    Q.eq_trans (sumQ_const _ 1) (Q.mul_one _)
  let Urest := U.filter (fun x => !(x ∈ S))
  have hUrest_len : Urest.length = U.length - S.length := by
    have hSn : S.Nodup := powerset_nodup_elem hU hS
    have hRn : Urest.Nodup := hU.filter _
    have hnd : (S ++ Urest).Nodup := by
      rw [List.nodup_append]; refine ⟨hSn, hRn, ?_⟩
      intro x hxS y hyR heq; subst heq
      simp only [Urest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hyR
      exact hyR.2 hxS
    have hU_split : (S ++ Urest).Perm U := by
      rw [perm_ext_iff_of_nodup' hnd hU]
      intro x; simp only [Urest, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (hx | ⟨hx, _⟩); exact powerset_subset hS x hx; exact hx
      · intro hx; by_cases h : x ∈ S; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hlen := hU_split.length_eq
    rw [List.length_append] at hlen; omega
  have hrhs : sumQ (perms S) (fun _ => sumQ (perms Urest) (fun _ => (1 : Q))) ≈
      Q.ofNat (fact S.length * fact (U.length - S.length)) := by
    have hinner : ∀ π1, π1 ∈ perms S → sumQ (perms Urest) (fun _ => (1 : Q)) ≈ Q.ofNat (fact (U.length - S.length)) := by
      intro _ _
      exact Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _)
        (by rw [length_perms, hUrest_len]; exact Q.eq_refl _))
    exact Q.eq_trans (sumQ_congr hinner) (Q.eq_trans (sumQ_const _ _)
      (by rw [length_perms]; exact Q.eq_symm (Q.ofNat_mul _ _)))
  have heq : Q.ofNat ((perms U).filter (fun π => onChain π S)).length ≈
      Q.ofNat (fact S.length * fact (U.length - S.length)) :=
    Q.eq_trans (Q.eq_symm hlhs) (Q.eq_trans h1 hrhs)
  change (((perms U).filter (fun π => onChain π S)).length : Int) * 1 =
         ((fact S.length * fact (U.length - S.length) : Nat) : Int) * 1 at heq
  omega

/-- Reversal duality: `onChain π.reverse (U \ S) = onChain π S` for `π ∈ perms U`, `S ∈ powerset U`. -/
theorem onChain_reverse_compl {U π S : List Nat} (hU : U.Nodup) (hπ : π ∈ perms U) (hS : S ∈ powerset U) :
    onChain π.reverse (U.filter (fun x => !(x ∈ S))) = onChain π S := by
  let Sc := U.filter (fun x => !(x ∈ S))
  have hSc : Sc ∈ powerset U := filter_mem_powerset U _
  have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
  have hπr : π.reverse ∈ perms U := (mem_perms_iff U _).mpr (List.reverse_perm π |>.trans hπp)
  have hSlen : S.length ≤ U.length := powerset_length_le hS
  have hSclen : Sc.length = U.length - S.length := by
    have hSn : S.Nodup := powerset_nodup_elem hU hS
    have hnd : (S ++ Sc).Nodup := by
      rw [List.nodup_append]; refine ⟨hSn, hU.filter _, ?_⟩
      intro x hxS y hyR heq; subst heq
      simp only [Sc, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hyR
      exact hyR.2 hxS
    have hperm : (S ++ Sc).Perm U := by
      rw [perm_ext_iff_of_nodup' hnd hU]
      intro x; simp only [Sc, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (hx | ⟨hx, _⟩); exact powerset_subset hS x hx; exact hx
      · intro hx; by_cases h : x ∈ S; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have := hperm.length_eq; rw [List.length_append] at this; omega
  -- Key list identity: π.reverse.take (π.length - k) = (π.drop k).reverse
  have hrev_take : π.reverse.take Sc.length = (π.drop S.length).reverse := by
    have hπlen : π.length = U.length := hπp.length_eq
    have hrev : π.reverse = (π.drop S.length).reverse ++ (π.take S.length).reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    have hdrop_len : (π.drop S.length).reverse.length = Sc.length := by
      rw [List.length_reverse, List.length_drop, hπlen, hSclen]
    rw [hrev, ← hdrop_len, List.take_left]
  -- Now prove both directions of Bool equality via iff.
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hon_c
    have hpc := (onChain_perm_take hU hπr hSc).mp hon_c
    rw [hrev_take] at hpc
    rw [onChain_iff]
    intro x hxS
    have hxU : x ∈ U := powerset_subset hS x hxS
    have hxπ : x ∈ π := hπp.mem_iff.mpr hxU
    have hx_split : x ∈ π.take S.length ∨ x ∈ π.drop S.length := by
      rw [← List.mem_append, List.take_append_drop]; exact hxπ
    rcases hx_split with htk | hdr
    · exact htk
    · exfalso
      have hxSc : x ∈ Sc := hpc.mem_iff.mp (List.mem_reverse.mpr hdr)
      simp only [Sc, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hxSc
      exact hxSc.2 hxS
  · intro hon_s
    have hps := (onChain_perm_take hU hπ hS).mp hon_s
    rw [onChain_iff, hrev_take]
    intro x hxSc
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hxSc
    have hxπ : x ∈ π := hπp.mem_iff.mpr hxSc.1
    have hx_split : x ∈ π.take S.length ∨ x ∈ π.drop S.length := by
      rw [← List.mem_append, List.take_append_drop]; exact hxπ
    rcases hx_split with htk | hdr
    · exact absurd (hps.mem_iff.mp htk) hxSc.2
    · exact List.mem_reverse.mpr hdr

/-! ## Set Families, Antichains, `Λ`-Free, `Q₂`-Free & Lubell / Variance Functionals -/

/-- Family `F : List Nat → Bool` is an antichain on `U`. -/
def IsAntichain (U : List Nat) (F : List Nat → Bool) : Prop :=
  ∀ S, S ∈ powerset U → ∀ T, T ∈ powerset U → F S = true → F T = true →
    subsetB S T = true → S = T

/-- Family `F` is `Λ`-free on `U` (no two distinct strict subsets of a third set in `F`). -/
def IsLambdaFree (U : List Nat) (F : List Nat → Bool) : Prop :=
  ∀ S1, S1 ∈ powerset U → ∀ S2, S2 ∈ powerset U → ∀ T, T ∈ powerset U →
    F S1 = true → F S2 = true → F T = true →
    strictSubB S1 T = true → strictSubB S2 T = true → S1 = S2

/-- Family `F` is weak-$Q_2$-free (diamond-free) on `U`:
    no four distinct sets `A ⊂ B1, B2 ⊂ C` in `F` (note: forbids 4-chains too, since `B1, B2` may be comparable). -/
def IsQ2Free (U : List Nat) (F : List Nat → Bool) : Prop :=
  ∀ A, A ∈ powerset U → ∀ B1, B1 ∈ powerset U → ∀ B2, B2 ∈ powerset U → ∀ C, C ∈ powerset U →
    F A = true → F B1 = true → F B2 = true → F C = true →
    strictSubB A B1 = true → strictSubB A B2 = true →
    strictSubB B1 C = true → strictSubB B2 C = true → B1 = B2

/-- Exact Lubell weight `1 / choose |U| |S|` of a subset `S ∈ powerset U`. -/
def lubellWeight (U S : List Nat) : Q :=
  Q.frac 1 (choose U.length S.length)

theorem lubellWeight_eq_mk {U S : List Nat} (hS : S ∈ powerset U) :
    lubellWeight U S = Q.mk' 1 (choose U.length S.length) (choose_pos (powerset_length_le hS)) := by
  unfold lubellWeight Q.frac
  have hpos := choose_pos (powerset_length_le hS)
  simp only [hpos, ↓reduceDIte]; rfl

/-- Exact Lubell function `l(U, F) = ∑_{S ∈ F} 1 / choose |U| |S|`. -/
def lubell (U : List Nat) (F : List Nat → Bool) : Q :=
  sumQ ((powerset U).filter F) (fun S => lubellWeight U S)

/-- Whether chain `π` hits family `F` on `U`. -/
def hitsChain (U : List Nat) (F : List Nat → Bool) (π : List Nat) : Bool :=
  ((powerset U).filter F).any (fun S => onChain π S)

/-- Whether `S` has a strict superset in `F`. -/
def hasStrictSup (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Bool :=
  ((powerset U).filter F).any (fun T => strictSubB S T)

/-- Exact conditional upper-hit probability `γ_F(S)` over chains in `[S, U]`:
    fraction of `π2 ∈ perms (U \ S)` such that `S ++ π2` hits `F` strictly above `S`. -/
def gamma (U : List Nat) (F : List Nat → Bool) (S : List Nat) : Q :=
  let Urest := U.filter (fun x => !(x ∈ S))
  let Fup := (powerset U).filter (fun T => F T && strictSubB S T)
  Q.divNat
    (sumQ (perms Urest) (fun π2 => if Fup.any (fun T => onChain (S ++ π2) T) then 1 else 0))
    (fact Urest.length) (fact_pos _)

/-- Exact chain-disagreement variance functional `d(U, F) = ∑_{S ∈ F_min} γ(S)(1 - γ(S)) / choose |U| |S|`. -/
def dFunc (U : List Nat) (F : List Nat → Bool) : Q :=
  sumQ ((powerset U).filter (fun S => F S && hasStrictSup U F S))
    (fun S => lubellWeight U S * (gamma U F S * (1 - gamma U F S)))

/-- Exact probability `h_d(U, calX)` that a chain starting with `d` hits `calX`. -/
def hElem (U : List Nat) (calX : List Nat → Bool) (d : Nat) : Q :=
  Q.divNat
    (sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX (d :: σ) then 1 else 0))
    (fact (U.erase d).length) (fact_pos _)

/-- Exact forbidden-set variance functional `μ_d(U, X, calX) = (1/|U|) ∑_{d ∈ X} h_d (1 - h_d)`. -/
def muD (U X : List Nat) (calX : List Nat → Bool) : Q :=
  if h : 0 < U.length then
    Q.divNat (sumQ X (fun d => hElem U calX d * (1 - hElem U calX d))) U.length h
  else 0

/-- Exact probability `α_O(U, X, calX)` that a chain starts outside `X` and hits `calX`. -/
def alphaO (U X : List Nat) (calX : List Nat → Bool) : Q :=
  Q.divNat
    (sumQ (perms U) (fun π =>
      if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX π then 1 else 0))
    (fact U.length) (fact_pos _)

/-- Exact chain-averaging formula for `lubell U F`. -/
theorem lubell_eq_chain_avg {U : List Nat} (hU : U.Nodup) (F : List Nat → Bool) :
    lubell U F ≈
    Q.divNat
      (sumQ (perms U) (fun π => Q.ofNat (((powerset U).filter F).filter (fun S => onChain π S)).length))
      (fact U.length) (fact_pos _) := by
  let fl := (powerset U).filter F
  -- Rewrite inner count as sum over fl of (if onChain π S then 1 else 0)
  have hcount : ∀ π, Q.ofNat (fl.filter (fun S => onChain π S)).length ≈
      sumQ fl (fun S => if onChain π S then 1 else 0) := by
    intro π
    exact Q.eq_trans (Q.eq_symm (Q.mul_one _))
      (Q.eq_trans (Q.eq_symm (sumQ_const _ 1)) (sumQ_filter_eq_if fl (fun S => onChain π S) (fun _ => 1)))
  have hswap := sumQ_swap (perms U) fl (fun π S => if onChain π S then (1 : Q) else 0)
  have hinner : ∀ S, S ∈ fl →
      Q.divNat (sumQ (perms U) (fun π => if onChain π S then 1 else 0)) (fact U.length) (fact_pos _) ≈
      lubellWeight U S := by
    intro S hSfl
    have hS : S ∈ powerset U := (List.mem_filter.mp hSfl).1
    have hsum_eq : sumQ (perms U) (fun π => if onChain π S then 1 else 0) ≈
        Q.ofNat (fact S.length * fact (U.length - S.length)) := by
      have s1 := Q.eq_symm (sumQ_filter_eq_if (perms U) (fun π => onChain π S) (fun _ => 1))
      have s2 := Q.eq_trans (sumQ_const ((perms U).filter (fun π => onChain π S)) 1) (Q.mul_one _)
      rw [count_perms_onChain hU hS] at s2
      exact Q.eq_trans s1 s2
    rw [lubellWeight_eq_mk hS]
    have hch := choose_mul_fact (powerset_length_le hS)
    have hden_eq : Q.divNat (Q.ofNat (fact S.length * fact (U.length - S.length))) (fact U.length) (fact_pos _) ≈
        Q.mk' 1 (choose U.length S.length) (choose_pos (powerset_length_le hS)) := by
      show ((fact S.length * fact (U.length - S.length) : Nat) : Int) * (choose U.length S.length : Int) =
           1 * ((1 * fact U.length : Nat) : Int)
      simp only [Nat.one_mul, Int.one_mul]
      have := congrArg (fun n : Nat => (n : Int)) hch
      rw [Int.natCast_mul] at this
      rw [Int.mul_comm]; exact this
    exact Q.eq_trans (Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
      (Q.eq_trans (Q.mul_congr hsum_eq (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))) hden_eq
  -- Combine via sumQ_mul_right and swap
  have hdiv : ∀ (xs : List (List Nat)) (g : List Nat → Q),
      Q.divNat (sumQ xs g) (fact U.length) (fact_pos _) ≈
      sumQ xs (fun S => Q.divNat (g S) (fact U.length) (fact_pos _)) := by
    intro xs g
    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
      (Q.eq_trans (Q.eq_symm (sumQ_mul_right xs g _))
        (sumQ_congr (fun S _ => Q.eq_symm (Q.divNat_eq_mul_inv (g S) _ _))))
  have hstep1 : Q.divNat (sumQ (perms U) (fun π => Q.ofNat (fl.filter (fun S => onChain π S)).length)) (fact U.length) (fact_pos _) ≈
      Q.divNat (sumQ fl (fun S => sumQ (perms U) (fun π => if onChain π S then 1 else 0))) (fact U.length) (fact_pos _) := by
    have hnum := Q.eq_trans (sumQ_congr (fun π _ => hcount π)) hswap
    exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
      (Q.eq_trans (Q.mul_congr hnum (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))
  exact Q.eq_symm (Q.eq_trans hstep1 (Q.eq_trans (hdiv fl _) (sumQ_congr hinner)))

/-- For an antichain `A`, any chain `π` hits at most one set in `A`, so
    `lubell U A ≈ Pr_π[hitsChain U A π]`. -/
theorem lubell_antichain_eq_hits {U : List Nat} (hU : U.Nodup) {A : List Nat → Bool}
    (hA : IsAntichain U A) :
    lubell U A ≈
    Q.divNat (sumQ (perms U) (fun π => if hitsChain U A π then 1 else 0))
      (fact U.length) (fact_pos _) := by
  refine Q.eq_trans (lubell_eq_chain_avg hU A) ?_
  have hnum : sumQ (perms U) (fun π => Q.ofNat (((powerset U).filter A).filter (fun S => onChain π S)).length) ≈
      sumQ (perms U) (fun π => if hitsChain U A π then 1 else 0) := by
    refine sumQ_congr (fun π hπ => ?_)
    let hits := ((powerset U).filter A).filter (fun S => onChain π S)
    have hnd : hits.Nodup := ((nodup_powerset hU).filter A).filter _
    cases h : hits with
    | nil =>
      have hfalse : hitsChain U A π = false := by
        unfold hitsChain
        cases hb : ((powerset U).filter A).any (fun S => onChain π S) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp hb with ⟨S, hS, hon⟩
          have hmem : S ∈ hits := List.mem_filter.mpr ⟨hS, hon⟩
          rw [h] at hmem; exact absurd hmem List.not_mem_nil
      change Q.ofNat hits.length ≈ if hitsChain U A π = true then 1 else 0
      rw [h]; simp [hfalse]; exact Q.eq_refl 0
    | cons S rest =>
      have htrue : hitsChain U A π = true := by
        unfold hitsChain
        have hS : S ∈ hits := by rw [h]; exact List.mem_cons_self ..
        rcases List.mem_filter.mp hS with ⟨hSA, hon⟩
        exact List.any_eq_true.mpr ⟨S, hSA, hon⟩
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons T ts =>
          exfalso
          have hS : S ∈ hits := by rw [h]; exact List.mem_cons_self ..
          have hT : T ∈ hits := by rw [h]; exact List.mem_cons_of_mem S (List.mem_cons_self ..)
          rcases List.mem_filter.mp hS with ⟨hS1, honS⟩
          rcases List.mem_filter.mp hT with ⟨hT1, honT⟩
          rcases List.mem_filter.mp hS1 with ⟨hSp, hSA⟩
          rcases List.mem_filter.mp hT1 with ⟨hTp, hTA⟩
          have hST : S = T := by
            rcases onChain_comparable hU hπ hSp hTp honS honT with hsub | hsub
            · exact hA S hSp T hTp hSA hTA ((subsetB_eq_true S T).mpr hsub)
            · exact (hA T hTp S hSp hTA hSA ((subsetB_eq_true T S).mpr hsub)).symm
          rw [h] at hnd
          rcases List.nodup_cons.mp hnd with ⟨hSnot, _⟩
          exact hSnot (hST ▸ List.mem_cons_self ..)
      change Q.ofNat hits.length ≈ if hitsChain U A π = true then 1 else 0
      rw [h, hrest]; simp [htrue]; exact Q.eq_refl 1
  exact Q.eq_trans (Q.divNat_eq_mul_inv _ _ _)
    (Q.eq_trans (Q.mul_congr hnum (Q.eq_refl _)) (Q.eq_symm (Q.divNat_eq_mul_inv _ _ _)))

/-- **LYM Inequality:** Every antichain `A` on `U` satisfies `lubell U A ≤ 1`. -/
theorem lym_antichain {U : List Nat} (hU : U.Nodup) {A : List Nat → Bool} (hA : IsAntichain U A) :
    lubell U A ≤ 1 := by
  have heq := lubell_antichain_eq_hits hU hA
  have hle : sumQ (perms U) (fun π => if hitsChain U A π then (1 : Q) else 0) ≤
      sumQ (perms U) (fun _ => (1 : Q)) :=
    sumQ_le_sumQ (fun π _ => by split <;> decide)
  have hsum1 : sumQ (perms U) (fun _ => (1 : Q)) ≈ Q.ofNat (fact U.length) :=
    Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
  have hdiv1 : Q.divNat (Q.ofNat (fact U.length)) (fact U.length) (fact_pos _) ≈ 1 := by
    show (fact U.length : Int) * 1 = 1 * ((1 * fact U.length : Nat) : Int)
    simp
  exact Q.le_congr (Q.eq_symm heq) hdiv1
    (Q.divNat_le_divNat _ (fact_pos _) (Q.le_congr (Q.eq_refl _) hsum1 hle))

/-- Sperner / Lubell cardinality bridge:
    `|F| ≤ lubell U F * choose |U| (|U| / 2)`. -/
theorem card_le_lubell_mul_mid {U : List Nat} (F : List Nat → Bool) :
    Q.ofNat ((powerset U).filter F).length ≤
    lubell U F * Q.ofNat (choose U.length (U.length / 2)) := by
  let fl := (powerset U).filter F
  have h1 : Q.ofNat fl.length ≈ sumQ fl (fun _ => (1 : Q)) :=
    Q.eq_symm (Q.eq_trans (sumQ_const fl 1) (Q.mul_one _))
  have h2 : lubell U F * Q.ofNat (choose U.length (U.length / 2)) ≈
      sumQ fl (fun S => lubellWeight U S * Q.ofNat (choose U.length (U.length / 2))) :=
    Q.eq_symm (sumQ_mul_right fl (fun S => lubellWeight U S) _)
  refine Q.le_congr (Q.eq_symm h1) (Q.eq_symm h2) (sumQ_le_sumQ (fun S hSfl => ?_))
  have hS : S ∈ powerset U := (List.mem_filter.mp hSfl).1
  rw [lubellWeight_eq_mk hS]
  have hle := choose_le_mid U.length S.length
  show (1 : Int) * ((choose U.length S.length * 1 : Nat) : Int) ≤
       (1 * (choose U.length (U.length / 2) : Int)) * 1
  simp only [Nat.mul_one, Int.one_mul, Int.mul_one]
  omega

/-- Range bounds on `gamma U F S`: `0 ≤ gamma U F S ≤ 1`. -/
theorem gamma_bounds (U : List Nat) (F : List Nat → Bool) (S : List Nat) :
    (0 : Q) ≤ gamma U F S ∧ gamma U F S ≤ 1 := by
  unfold gamma
  let Urest := U.filter (fun x => !(x ∈ S))
  let Fup := (powerset U).filter (fun T => F T && strictSubB S T)
  have h0 : (0 : Q) ≤ sumQ (perms Urest) (fun π2 => if Fup.any (fun T => onChain (S ++ π2) T) then 1 else 0) :=
    sumQ_nonneg (fun _ _ => by split <;> decide)
  have h1 : sumQ (perms Urest) (fun π2 => if Fup.any (fun T => onChain (S ++ π2) T) then 1 else 0) ≤
      Q.ofNat (fact Urest.length) :=
    Q.le_congr (Q.eq_refl _)
      (Q.eq_trans (sumQ_const (perms Urest) 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _)))
      (sumQ_le_sumQ (fun _ _ => by split <;> decide))
  have hdiv0 : Q.divNat 0 (fact Urest.length) (fact_pos _) ≈ 0 := by
    show (0 : Int) * 1 = 0 * ((1 * fact Urest.length : Nat) : Int); simp
  have hdiv1 : Q.divNat (Q.ofNat (fact Urest.length)) (fact Urest.length) (fact_pos _) ≈ 1 := by
    show (fact Urest.length : Int) * 1 = 1 * ((1 * fact Urest.length : Nat) : Int); simp
  exact ⟨Q.le_congr hdiv0 (Q.eq_refl _) (Q.divNat_le_divNat _ (fact_pos _) h0),
         Q.le_congr (Q.eq_refl _) hdiv1 (Q.divNat_le_divNat _ (fact_pos _) h1)⟩

theorem dFunc_nonneg (U : List Nat) (F : List Nat → Bool) : (0 : Q) ≤ dFunc U F := by
  unfold dFunc
  refine sumQ_nonneg (fun S hS => ?_)
  have hSp : S ∈ powerset U := (List.mem_filter.mp hS).1
  rw [lubellWeight_eq_mk hSp]
  have hw : (0 : Q) ≤ Q.mk' 1 (choose U.length S.length) (choose_pos (powerset_length_le hSp)) :=
    (Q.nonneg_iff _).mpr (by change (0 : Int) ≤ 1; omega)
  have hg := gamma_bounds U F S
  exact Q.mul_nonneg hw (Q.mul_nonneg hg.1 ((Q.sub_nonneg_iff 1 _).mpr hg.2))

theorem hElem_bounds (U : List Nat) (calX : List Nat → Bool) (d : Nat) :
    (0 : Q) ≤ hElem U calX d ∧ hElem U calX d ≤ 1 := by
  unfold hElem
  have h0 : (0 : Q) ≤ sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX (d :: σ) then 1 else 0) :=
    sumQ_nonneg (fun _ _ => by split <;> decide)
  have h1 : sumQ (perms (U.erase d)) (fun σ => if hitsChain U calX (d :: σ) then 1 else 0) ≤
      Q.ofNat (fact (U.erase d).length) :=
    Q.le_congr (Q.eq_refl _)
      (Q.eq_trans (sumQ_const (perms (U.erase d)) 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _)))
      (sumQ_le_sumQ (fun _ _ => by split <;> decide))
  have hdiv0 : Q.divNat 0 (fact (U.erase d).length) (fact_pos _) ≈ 0 := by
    show (0 : Int) * 1 = 0 * ((1 * fact (U.erase d).length : Nat) : Int); simp
  have hdiv1 : Q.divNat (Q.ofNat (fact (U.erase d).length)) (fact (U.erase d).length) (fact_pos _) ≈ 1 := by
    show (fact (U.erase d).length : Int) * 1 = 1 * ((1 * fact (U.erase d).length : Nat) : Int); simp
  exact ⟨Q.le_congr hdiv0 (Q.eq_refl _) (Q.divNat_le_divNat _ (fact_pos _) h0),
         Q.le_congr (Q.eq_refl _) hdiv1 (Q.divNat_le_divNat _ (fact_pos _) h1)⟩

theorem muD_nonneg (U X : List Nat) (calX : List Nat → Bool) : (0 : Q) ≤ muD U X calX := by
  unfold muD
  split
  · rename_i h
    have h0 : (0 : Q) ≤ sumQ X (fun d => hElem U calX d * (1 - hElem U calX d)) :=
      sumQ_nonneg (fun d _ => Q.mul_nonneg (hElem_bounds U calX d).1
        ((Q.sub_nonneg_iff 1 _).mpr (hElem_bounds U calX d).2))
    have hdiv0 : Q.divNat 0 U.length h ≈ 0 := by
      show (0 : Int) * 1 = 0 * ((1 * U.length : Nat) : Int); simp
    exact Q.le_congr hdiv0 (Q.eq_refl _) (Q.divNat_le_divNat U.length h h0)
  · exact Q.le_refl 0

theorem alphaO_le_one_sub {U X : List Nat} (hU : U.Nodup) (hX : X ∈ powerset U) (hpos : 0 < U.length)
    (calX : List Nat → Bool) :
    alphaO U X calX ≤ 1 - Q.mk' (X.length : Int) U.length hpos := by
  have hne : U ≠ [] := by intro h; subst h; simp at hpos
  unfold alphaO
  have hle : sumQ (perms U) (fun π =>
        if (match π with | y :: _ => !(y ∈ X) | [] => false) && hitsChain U calX π then (1 : Q) else 0) ≤
      sumQ (perms U) (fun π =>
        if (match π with | y :: _ => !(y ∈ X) | [] => false) then (1 : Q) else 0) :=
    sumQ_le_sumQ (fun π _ => by
      cases (match π with | y :: _ => !(y ∈ X) | [] => false) <;> cases hitsChain U calX π <;> decide)
  have hdecomp := sumQ_perms_first_elem hU hne (fun π =>
    if (match π with | y :: _ => !(y ∈ X) | [] => false) then (1 : Q) else 0)
  have hinner : sumQ U (fun x => sumQ (perms (U.erase x)) (fun _ => if !(x ∈ X) then (1 : Q) else 0)) ≈
      Q.ofNat ((U.length - X.length) * fact (U.length - 1)) := by
    have h1 : sumQ U (fun x => sumQ (perms (U.erase x)) (fun _ => if !(x ∈ X) then (1 : Q) else 0)) ≈
        sumQ U (fun x => if !(x ∈ X) then Q.ofNat (fact (U.length - 1)) else 0) := by
      refine sumQ_congr (fun x hx => ?_)
      have hlen : (U.erase x).length = U.length - 1 := length_erase_of_mem' hx
      by_cases hxb : x ∈ X
      · simp only [hxb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact sumQ_zero _
      · simp only [hxb, decide_false, Bool.not_false, ↓reduceIte]
        exact Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms, hlen]; exact Q.eq_refl _))
    have h2 : sumQ U (fun x => if !(x ∈ X) then Q.ofNat (fact (U.length - 1)) else 0) ≈
        Q.ofNat (U.filter (fun x => !(x ∈ X))).length * Q.ofNat (fact (U.length - 1)) :=
      Q.eq_trans (Q.eq_symm (sumQ_filter_eq_if U (fun x => !(x ∈ X)) (fun _ => Q.ofNat (fact (U.length - 1)))))
        (sumQ_const _ _)
    have hflen : (U.filter (fun x => !(x ∈ X))).length = U.length - X.length := by
      have hXn : X.Nodup := powerset_nodup_elem hU hX
      have hnd : (X ++ U.filter (fun x => !(x ∈ X))).Nodup := by
        rw [List.nodup_append]; refine ⟨hXn, hU.filter _, ?_⟩
        intro x hx y hy heq; subst heq
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
        exact hy.2 hx
      have hp : (X ++ U.filter (fun x => !(x ∈ X))).Perm U := by
        rw [perm_ext_iff_of_nodup' hnd hU]
        intro x; simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro (hx | ⟨hx, _⟩); exact powerset_subset hX x hx; exact hx
        · intro hx; by_cases h : x ∈ X; exact Or.inl h; exact Or.inr ⟨hx, h⟩
      have hl := hp.length_eq; rw [List.length_append] at hl; omega
    rw [hflen] at h2
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_symm (Q.ofNat_mul _ _)))
  have hrhs_eq : Q.divNat (Q.ofNat ((U.length - X.length) * fact (U.length - 1))) (fact U.length) (fact_pos _) ≈
      1 - Q.mk' (X.length : Int) U.length hpos := by
    have hXle : X.length ≤ U.length := powerset_length_le hX
    have hfU : fact U.length = U.length * fact (U.length - 1) := fact_eq_mul_pred (by omega)
    show (((U.length - X.length) * fact (U.length - 1) : Nat) : Int) * ((1 * U.length : Nat) : Int) =
         (1 * (U.length : Int) - (X.length : Int) * 1) * ((1 * fact U.length : Nat) : Int)
    rw [hfU]
    simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.natCast_mul]
    have hsub : ((U.length - X.length : Nat) : Int) = (U.length : Int) - (X.length : Int) := by omega
    rw [hsub]; ac_rfl
  exact Q.le_congr (Q.eq_refl _) hrhs_eq
    (Q.divNat_le_divNat _ (fact_pos _) (Q.le_congr (Q.eq_refl _) (Q.eq_trans hdecomp hinner) hle))

end AllLayerDiamond
