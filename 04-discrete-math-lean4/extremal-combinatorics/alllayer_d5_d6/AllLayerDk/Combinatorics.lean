-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import AllLayerDk.Rat

/-!
# Finite Boolean Lattice Combinatorics, Maximal Chains & Lubell Functionals

Choice-free (`Init`-only, zero Mathlib) formalization of finite ground sets
`U : List Nat` (`U.Nodup`), canonical subsets (`powerset U`), maximal chains
via permutations (`perms U`), first-element and prefix-set chain decompositions,
chain involutions (first-two-element swap, transposition, reversal), and the
exact Lubell and chain-disagreement variance functionals `lubell`, `dFunc`,
`hElem`, `muD`, `alphaO`.
-/

namespace AllLayerDk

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


/-! ## Set Operations, `kSubsets`, and Prefix-Length Permutation Decomposition -/

/-- Complement of `S` inside `U`, preserving canonical sublist order. -/
def complU (U S : List Nat) : List Nat :=
  U.filter (fun z => !(z ∈ S))

/-- Union of `A` and `T` inside `U`, preserving canonical sublist order. -/
def unionU (U A T : List Nat) : List Nat :=
  U.filter (fun z => decide (z ∈ A) || decide (z ∈ T))

/-- Difference `S \ A` preserving sublist order. -/
def diffU (S A : List Nat) : List Nat :=
  S.filter (fun z => !(z ∈ A))

theorem complU_mem_powerset (U S : List Nat) : complU U S ∈ powerset U :=
  filter_mem_powerset U _

theorem unionU_mem_powerset (U A T : List Nat) : unionU U A T ∈ powerset U :=
  filter_mem_powerset U _

theorem mem_complU_iff {U S : List Nat} (z : Nat) :
    z ∈ complU U S ↔ z ∈ U ∧ z ∉ S := by
  simp only [complU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem mem_unionU_iff {U A T : List Nat} (z : Nat) :
    z ∈ unionU U A T ↔ z ∈ U ∧ (z ∈ A ∨ z ∈ T) := by
  simp only [unionU, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]

theorem mem_diffU_iff {S A : List Nat} (z : Nat) :
    z ∈ diffU S A ↔ z ∈ S ∧ z ∉ A := by
  simp only [diffU, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem complU_complU {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    complU U (complU U S) = S := by
  apply powerset_ext hU (complU_mem_powerset U _) hS
  intro z
  simp only [mem_complU_iff]
  constructor
  · rintro ⟨hzU, hnot⟩
    by_cases h : z ∈ S
    · exact h
    · exact absurd ⟨hzU, h⟩ hnot
  · intro hzS
    exact ⟨powerset_subset hS z hzS, fun h => h.2 hzS⟩

theorem length_complU {U S : List Nat} (hU : U.Nodup) (hS : S ∈ powerset U) :
    (complU U S).length = U.length - S.length := by
  have hSn : S.Nodup := powerset_nodup_elem hU hS
  have hCn : (complU U S).Nodup := hU.filter _
  have hnd : (S ++ complU U S).Nodup := by
    rw [List.nodup_append]; refine ⟨hSn, hCn, ?_⟩
    intro x hxS y hyC heq; subst heq
    exact ((mem_complU_iff x).mp hyC).2 hxS
  have hp : (S ++ complU U S).Perm U := by
    rw [perm_ext_iff_of_nodup' hnd hU]
    intro z; simp only [List.mem_append, mem_complU_iff]
    constructor
    · rintro (h | h); exact powerset_subset hS z h; exact h.1
    · intro hzU; by_cases h : z ∈ S; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
  have hlen := hp.length_eq
  rw [List.length_append] at hlen
  omega

/-- Exact count of subsets in `powerset U` of size `< m`: `sumChoose U.length m`. -/
theorem count_powerset_lt {U : List Nat} (_hU : U.Nodup) (m : Nat) :
    ((powerset U).filter (fun S => decide (S.length < m))).length = sumChoose U.length m := by
  induction m with
  | zero =>
    have hf : (powerset U).filter (fun S => decide (S.length < 0)) = [] := by
      rw [filter_eq_nil_iff']; intro S _; simp
    rw [hf]; rfl
  | succ m ih =>
    rw [sumChoose_succ, ← ih]
    have hsplit : ((powerset U).filter (fun S => decide (S.length < m + 1))).length =
        ((powerset U).filter (fun S => decide (S.length < m))).length +
        ((powerset U).filter (fun S => S.length == m)).length := by
      have hgen : ∀ (L : List (List Nat)),
          (L.filter (fun S => decide (S.length < m + 1))).length =
          (L.filter (fun S => decide (S.length < m))).length +
          (L.filter (fun S => S.length == m)).length := by
        intro L; induction L with
        | nil => rfl
        | cons S Ls ihL =>
          by_cases hlt : S.length < m
          · have h1 : S.length < m + 1 := by omega
            have h2 : (S.length == m) = false := beq_false_of_ne (by omega)
            simp only [List.filter_cons, h1, hlt, h2, decide_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · by_cases heq : S.length = m
            · have h1 : S.length < m + 1 := by omega
              have h2 : (S.length == m) = true := beq_iff_eq.mpr heq
              simp only [List.filter_cons, h1, hlt, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · have h1 : ¬(S.length < m + 1) := by omega
              have h2 : (S.length == m) = false := beq_false_of_ne heq
              simp only [List.filter_cons, h1, hlt, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihL
      exact hgen (powerset U)
    rw [hsplit, count_powerset_size U m]

/-- All `r`-element subsets of `U` in canonical order. -/
def kSubsets (U : List Nat) (r : Nat) : List (List Nat) :=
  (powerset U).filter (fun S => S.length == r)

theorem mem_kSubsets_iff {U S : List Nat} {r : Nat} :
    S ∈ kSubsets U r ↔ S ∈ powerset U ∧ S.length = r := by
  simp only [kSubsets, List.mem_filter, beq_iff_eq]

theorem nodup_kSubsets {U : List Nat} (hU : U.Nodup) (r : Nat) : (kSubsets U r).Nodup :=
  (nodup_powerset hU).filter _

theorem length_kSubsets (U : List Nat) (r : Nat) : (kSubsets U r).length = choose U.length r :=
  count_powerset_size U r

/-- Prefix-length decomposition of sums over `perms U`: for any `r ≤ U.length`,
    every permutation splits uniquely into its `r`-element prefix set `R ∈ kSubsets U r`,
    a permutation `π1 ∈ perms R`, and a suffix `π2 ∈ perms (complU U R)`. -/
theorem sumQ_perms_by_prefix_len {U : List Nat} (hU : U.Nodup) {r : Nat} (hr : r ≤ U.length)
    (f : List Nat → Q) :
    sumQ (perms U) f ≈
    sumQ (kSubsets U r) (fun R =>
      sumQ (perms R) (fun π1 => sumQ (perms (complU U R)) (fun π2 => f (π1 ++ π2)))) := by
  let L := (kSubsets U r).flatMap (fun R => (perms U).filter (fun π => onChain π R))
  have hL_nd : L.Nodup := by
    have hgen : ∀ (Rs : List (List Nat)), Rs.Nodup → (∀ R, R ∈ Rs → R ∈ kSubsets U r) →
        (Rs.flatMap (fun R => (perms U).filter (fun π => onChain π R))).Nodup := by
      intro Rs; induction Rs with
      | nil => intro _ _; exact List.nodup_nil
      | cons R Rs ih =>
        intro hnd hmem
        rcases List.nodup_cons.mp hnd with ⟨hRnot, hRs⟩
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨(nodup_perms hU).filter _, ih hRs (fun x hx => hmem x (List.mem_cons_of_mem R hx)), ?_⟩
        intro π1 h1 π2 h2 heq; subst heq
        rcases List.mem_filter.mp h1 with ⟨hπ, hon1⟩
        rcases List.mem_flatMap.mp h2 with ⟨R', hR', h2'⟩
        rcases List.mem_filter.mp h2' with ⟨_, hon2⟩
        rcases mem_kSubsets_iff.mp (hmem R (List.mem_cons_self ..)) with ⟨hRp, hRlen⟩
        rcases mem_kSubsets_iff.mp (hmem R' (List.mem_cons_of_mem R hR')) with ⟨hRp', hRlen'⟩
        have hp1 := (onChain_perm_take hU hπ hRp).mp hon1
        have hp2 := (onChain_perm_take hU hπ hRp').mp hon2
        rw [hRlen] at hp1; rw [hRlen'] at hp2
        have hRR' : R = R' := powerset_ext hU hRp hRp' (fun x => by
          rw [← hp1.mem_iff, hp2.mem_iff])
        exact hRnot (hRR' ▸ hR')
    exact hgen (kSubsets U r) (nodup_kSubsets hU r) (fun _ h => h)
  have hperm : (perms U).Perm L := by
    rw [perm_ext_iff_of_nodup' (nodup_perms hU) hL_nd]
    intro π
    simp only [L, List.mem_flatMap, List.mem_filter]
    constructor
    · intro hπ
      let R := U.filter (fun x => decide (x ∈ π.take r))
      have hRp : R ∈ powerset U := filter_mem_powerset U _
      have hπp : π.Perm U := (mem_perms_iff U π).mp hπ
      have hπn : π.Nodup := hπp.nodup_iff.mpr hU
      have htk_nd : (π.take r).Nodup := hπn.sublist (List.take_sublist r π)
      have htk_len : (π.take r).length = r := List.length_take_of_le (by rw [hπp.length_eq]; exact hr)
      have hR_perm : R.Perm (π.take r) := by
        rw [perm_ext_iff_of_nodup' (hU.filter _) htk_nd]
        intro x
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · intro hx
          have hxπ : x ∈ π := (List.take_sublist r π).subset hx
          exact ⟨hπp.mem_iff.mp hxπ, hx⟩
      have hRlen : R.length = r := by rw [hR_perm.length_eq, htk_len]
      refine ⟨R, mem_kSubsets_iff.mpr ⟨hRp, hRlen⟩, hπ, ?_⟩
      exact (onChain_perm_take hU hπ hRp).mpr (by rw [hRlen]; exact hR_perm.symm)
    · rintro ⟨_, _, hπ, _⟩; exact hπ
  refine Q.eq_trans (sumQ_perm hperm f) (Q.eq_trans (sumQ_flatMap _ _ f) (sumQ_congr (fun R hR => ?_)))
  exact sumQ_perms_prefix_split hU (mem_kSubsets_iff.mp hR).1 f

/-! ## Weak `D_k`-Free and `Λ_k`-Free Definitions & Upward Shift -/

/-- Family `F` is weak `D_k`-free on `U`: for all `A ⊂ C` in `F`, strictly fewer than `k`
    sets `B ∈ F` satisfy `A ⊂ B ⊂ C`. -/
def IsDkFree (U : List Nat) (k : Nat) (F : List Nat → Bool) : Prop :=
  ∀ A, A ∈ powerset U → ∀ C, C ∈ powerset U →
    F A = true → F C = true → strictSubB A C = true →
    ((powerset U).filter (fun B => F B && strictSubB A B && strictSubB B C)).length < k

/-- Explicit weak-poset containment of `D_k` (`a < b_1, ..., b_k < c` as an injective map
    from `Fin (k + 2)` to `F`). -/
def HasWeakDk (U : List Nat) (k : Nat) (F : List Nat → Bool) : Prop :=
  ∃ (a c : List Nat) (bs : Fin k → List Nat),
    a ∈ powerset U ∧ c ∈ powerset U ∧ F a = true ∧ F c = true ∧ strictSubB a c = true ∧
    (∀ i : Fin k, bs i ∈ powerset U ∧ F (bs i) = true ∧ strictSubB a (bs i) = true ∧ strictSubB (bs i) c = true) ∧
    (∀ i j : Fin k, bs i = bs j → i = j)

/-- Helper: any `Nodup` list `L` with `k ≤ L.length` admits an injection `Fin k → α` into `L`. -/
theorem inj_from_length_ge {α : Type} {L : List α} (hnd : L.Nodup) {k : Nat} (hk : k ≤ L.length) :
    ∃ f : Fin k → α, (∀ i, f i ∈ L) ∧ (∀ i j, f i = f j → i = j) := by
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
           fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨han, has⟩
    cases k with
    | zero =>
      exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
             fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      rcases ih has (by omega : k' ≤ as.length) with ⟨f, hmem, hinj⟩
      let g : Fin (k' + 1) → α := fun i =>
        if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩
      refine ⟨g, ?_, ?_⟩
      · intro i
        dsimp only [g]
        split
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hmem _)
      · intro i j heq
        dsimp only [g] at heq
        split at heq <;> split at heq
        · exact Fin.ext (by omega)
        · exfalso; exact han (heq ▸ hmem _)
        · exfalso; exact han (heq.symm ▸ hmem _)
        · have hij := hinj _ _ heq
          have hv : i.val - 1 = j.val - 1 := congrArg Fin.val hij
          exact Fin.ext (by omega)

/-- Helper: any injection `Fin k → α` into a list `L` implies `k ≤ L.length`. -/
theorem length_ge_of_inj {α : Type} [DecidableEq α] {k : Nat} {L : List α}
    (f : Fin k → α) (hmem : ∀ i, f i ∈ L) (hinj : ∀ i j, f i = f j → i = j) :
    k ≤ L.length := by
  induction k generalizing L with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let a := f ⟨k, Nat.lt_succ_self k⟩
    have haL : a ∈ L := hmem ⟨k, Nat.lt_succ_self k⟩
    let f' : Fin k → α := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmem' : ∀ i : Fin k, f' i ∈ L.erase a := by
      intro i
      have hne : f' i ≠ a := by
        intro heq
        have h : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ heq
        have hv : i.val = k := congrArg Fin.val h
        omega
      exact (mem_erase_of_ne' hne).mpr (hmem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hinj' : ∀ i j : Fin k, f' i = f' j → i = j := by
      intro i j heq
      have h : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ heq
      have hv : i.val = j.val := congrArg (fun x : Fin (k + 1) => x.val) h
      exact Fin.ext hv
    have hle := ih f' hmem' hinj'
    have hlen : (L.erase a).length = L.length - 1 := length_erase_of_mem' haL
    have hpos : 0 < L.length := List.length_pos_of_mem haL
    omega

/-- Exact equivalence between `IsDkFree U k F` and `¬ HasWeakDk U k F`. -/
theorem isDkFree_iff_not_hasWeakDk {U : List Nat} (hU : U.Nodup) (k : Nat) (F : List Nat → Bool) :
    IsDkFree U k F ↔ ¬ HasWeakDk U k F := by
  constructor
  · intro hfree ⟨a, c, bs, ha, hc, hFa, hFc, hac, hbs, hinj⟩
    have hlt := hfree a ha c hc hFa hFc hac
    let L := (powerset U).filter (fun B => F B && strictSubB a B && strictSubB B c)
    have hmem : ∀ i : Fin k, bs i ∈ L := by
      intro i
      rcases hbs i with ⟨hp, hFb, hab, hbc⟩
      exact List.mem_filter.mpr ⟨hp, by simp [hFb, hab, hbc]⟩
    have hge : k ≤ ((powerset U).filter (fun B => F B && strictSubB a B && strictSubB B c)).length :=
      length_ge_of_inj bs hmem hinj
    omega
  · intro hnot A hA C hC hFA hFC hAC
    by_cases hlt : ((powerset U).filter (fun B => F B && strictSubB A B && strictSubB B C)).length < k
    · exact hlt
    · exfalso
      apply hnot
      let L := (powerset U).filter (fun B => F B && strictSubB A B && strictSubB B C)
      have hnd : L.Nodup := (nodup_powerset hU).filter _
      have hge : k ≤ L.length := by dsimp only [L]; omega
      rcases inj_from_length_ge hnd hge with ⟨bs, hmem, hinj⟩
      refine ⟨A, C, bs, hA, hC, hFA, hFC, hAC, ?_, hinj⟩
      intro i
      rcases List.mem_filter.mp (hmem i) with ⟨hp, hcond⟩
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hp, hcond.1.1, hcond.1.2, hcond.2⟩

/-- Family `G` on `U` is `Λ_k`-free: `[] ∉ G`, and every `C ∈ G` contains strictly fewer
    than `k` strict subsets in `G`. -/
def IsLambdaKFree (U : List Nat) (k : Nat) (G : List Nat → Bool) : Prop :=
  G [] = false ∧
  ∀ C, C ∈ powerset U → G C = true →
    ((powerset U).filter (fun B => G B && strictSubB B C)).length < k

/-- Upward shifted family `F_A^+` on `complU U A`: nonempty `T ⊆ U \ A` with `A ∪ T ∈ F`. -/
def upwardShift (U A : List Nat) (F : List Nat → Bool) (T : List Nat) : Bool :=
  !(T == []) && F (unionU U A T)

theorem subset_unionU_left {U A T : List Nat} (hA : A ∈ powerset U) :
    ∀ z, z ∈ A → z ∈ unionU U A T := fun z hz =>
  (mem_unionU_iff z).mpr ⟨powerset_subset hA z hz, Or.inl hz⟩

theorem subset_unionU_right {U A T : List Nat} (hT : T ∈ powerset (complU U A)) :
    ∀ z, z ∈ T → z ∈ unionU U A T := fun z hz =>
  (mem_unionU_iff z).mpr ⟨((mem_complU_iff z).mp (powerset_subset hT z hz)).1, Or.inr hz⟩

theorem length_unionU_disjoint {U A T : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A)) :
    (unionU U A T).length = A.length + T.length := by
  have hAn : A.Nodup := powerset_nodup_elem hU hA
  have hTn : T.Nodup := powerset_nodup_elem (hU.filter _) hT
  have hnd : (A ++ T).Nodup := by
    rw [List.nodup_append]; refine ⟨hAn, hTn, ?_⟩
    intro x hxA y hyT heq; subst heq
    exact ((mem_complU_iff x).mp (powerset_subset hT x hyT)).2 hxA
  have hndU : (unionU U A T).Nodup := hU.filter _
  have hp : (A ++ T).Perm (unionU U A T) := by
    rw [perm_ext_iff_of_nodup' hnd hndU]
    intro z
    simp only [List.mem_append, mem_unionU_iff]
    constructor
    · rintro (hzA | hzT)
      · exact ⟨powerset_subset hA z hzA, Or.inl hzA⟩
      · exact ⟨((mem_complU_iff z).mp (powerset_subset hT z hzT)).1, Or.inr hzT⟩
    · exact fun h => h.2
  have hlen := hp.length_eq
  rw [List.length_append] at hlen
  exact hlen.symm

theorem strictSubB_of_unionU {U A T : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A)) (hne : T ≠ []) :
    strictSubB A (unionU U A T) = true := by
  unfold strictSubB
  have hsub : subsetB A (unionU U A T) = true :=
    (subsetB_eq_true _ _).mpr (subset_unionU_left hA)
  have hlen := length_unionU_disjoint hU hA hT
  have hTpos : 0 < T.length := by cases T with | nil => exact absurd rfl hne | cons _ _ => simp
  simp [hsub, hlen, hTpos]

theorem unionU_inj_on_compl {U A T1 T2 : List Nat} (hU : U.Nodup)
    (hT1 : T1 ∈ powerset (complU U A)) (hT2 : T2 ∈ powerset (complU U A))
    (heq : unionU U A T1 = unionU U A T2) : T1 = T2 := by
  apply powerset_ext (hU.filter _) hT1 hT2
  intro z
  constructor
  · intro hz1
    have hzc := powerset_subset hT1 z hz1
    have hnotinA : z ∉ A := ((mem_complU_iff z).mp hzc).2
    have hmem : z ∈ unionU U A T2 := by
      rw [← heq]; exact (mem_unionU_iff z).mpr ⟨((mem_complU_iff z).mp hzc).1, Or.inr hz1⟩
    rcases ((mem_unionU_iff z).mp hmem).2 with hzA | hz2
    · exact absurd hzA hnotinA
    · exact hz2
  · intro hz2
    have hzc := powerset_subset hT2 z hz2
    have hnotinA : z ∉ A := ((mem_complU_iff z).mp hzc).2
    have hmem : z ∈ unionU U A T1 := by
      rw [heq]; exact (mem_unionU_iff z).mpr ⟨((mem_complU_iff z).mp hzc).1, Or.inr hz2⟩
    rcases ((mem_unionU_iff z).mp hmem).2 with hzA | hz1
    · exact absurd hzA hnotinA
    · exact hz1

theorem strictSubB_unionU_mono {U A T1 T2 : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hT1 : T1 ∈ powerset (complU U A)) (hT2 : T2 ∈ powerset (complU U A))
    (hsub : strictSubB T1 T2 = true) :
    strictSubB (unionU U A T1) (unionU U A T2) = true := by
  unfold strictSubB at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub ⊢
  have h1 := (subsetB_eq_true T1 T2).mp hsub.1
  refine ⟨(subsetB_eq_true _ _).mpr (fun z hz => ?_), ?_⟩
  · rcases (mem_unionU_iff z).mp hz with ⟨hzU, hzA | hzT1⟩
    · exact (mem_unionU_iff z).mpr ⟨hzU, Or.inl hzA⟩
    · exact (mem_unionU_iff z).mpr ⟨hzU, Or.inr (h1 z hzT1)⟩
  · rw [length_unionU_disjoint hU hA hT1, length_unionU_disjoint hU hA hT2]; omega

/-- Upward shift of a weak `D_k`-free family at any `A ∈ F` is `Λ_k`-free on `complU U A`. -/
theorem upward_isLambdaKFree {U A : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U)
    {k : Nat} {F : List Nat → Bool} (hDk : IsDkFree U k F) (hFA : F A = true) :
    IsLambdaKFree (complU U A) k (upwardShift U A F) := by
  refine ⟨by unfold upwardShift; rfl, ?_⟩
  intro C hC hFC
  simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hFC
  have hAC : strictSubB A (unionU U A C) = true := strictSubB_of_unionU hU hA hC hFC.1
  have hDk_bound := hDk A hA (unionU U A C) (unionU_mem_powerset U A C) hFA hFC.2 hAC
  let L1 := (powerset (complU U A)).filter (fun B => upwardShift U A F B && strictSubB B C)
  let L2 := (powerset U).filter (fun B => F B && strictSubB A B && strictSubB B (unionU U A C))
  have hmap_nd : (L1.map (unionU U A)).Nodup := by
    have hgen : ∀ (L : List (List Nat)), L.Nodup → (∀ T, T ∈ L → T ∈ powerset (complU U A)) →
        (L.map (unionU U A)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons T Ts ih =>
        intro hnd hmem
        rcases List.nodup_cons.mp hnd with ⟨hnot, hTs⟩
        refine List.nodup_cons.mpr ⟨?_, ih hTs (fun x hx => hmem x (List.mem_cons_of_mem T hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨T', hT', heq⟩
        have hEq := unionU_inj_on_compl hU (hmem T' (List.mem_cons_of_mem T hT')) (hmem T (List.mem_cons_self ..)) heq
        exact hnot (hEq ▸ hT')
    exact hgen L1 ((nodup_powerset (hU.filter _)).filter _) (fun T hT => (List.mem_filter.mp hT).1)
  have hsub : ∀ S, S ∈ L1.map (unionU U A) → S ∈ L2 := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨B, hBL1, rfl⟩
    rcases List.mem_filter.mp hBL1 with ⟨hBp, hcond⟩
    simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond
    refine List.mem_filter.mpr ⟨unionU_mem_powerset U A B, ?_⟩
    have h1 := strictSubB_of_unionU hU hA hBp hcond.1.1
    have h2 := strictSubB_unionU_mono hU hA hBp hC hcond.2
    simp [hcond.1.2, h1, h2]
  -- length of Nodup list whose elements all lie in L2 is ≤ length of L2
  have hle_len : ∀ (A' B' : List (List Nat)), A'.Nodup → (∀ x, x ∈ A' → x ∈ B') → A'.length ≤ B'.length := by
    intro A'; induction A' with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B' hnd hs
      rcases List.nodup_cons.mp hnd with ⟨han, has⟩
      have haB : a ∈ B' := hs a (List.mem_cons_self ..)
      let B2 := B'.filter (fun y => decide (y ≠ a))
      have hsub' : ∀ x, x ∈ as → x ∈ B2 := fun x hx =>
        List.mem_filter.mpr ⟨hs x (List.mem_cons_of_mem a hx), decide_eq_true (fun h => han (h ▸ hx))⟩
      have h1 := ih B2 has hsub'
      have hlt : B2.length < B'.length := by
        have hgen : ∀ (L : List (List Nat)), a ∈ L → (L.filter (fun y => decide (y ≠ a))).length < L.length := by
          intro L; induction L with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y ys ihy =>
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hys
            · have hfl : ((a :: ys).filter (fun z => decide (z ≠ a))) = ys.filter (fun z => decide (z ≠ a)) := by
                rw [List.filter_cons]
                have hne : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
                rw [hne]; rfl
              rw [hfl, List.length_cons]
              have := List.length_filter_le (fun z => decide (z ≠ a)) ys; omega
            · have hlt' := ihy hys
              rw [List.filter_cons, List.length_cons]
              cases decide (y ≠ a)
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte, List.length_cons]; omega
        exact hgen B' haB
      simp only [List.length_cons]; omega
  have hlen1 := hle_len (L1.map (unionU U A)) L2 hmap_nd hsub
  rw [List.length_map] at hlen1
  dsimp only [L1, L2] at hlen1
  omega

/-! ## Min-Element Chain Partition & Max-Element Tail Bound -/

/-- Number of sets in `F ⊆ 2^U` lying on chain `π`. -/
def chainHits (U : List Nat) (F : List Nat → Bool) (π : List Nat) : Nat :=
  (((powerset U).filter F).filter (fun S => onChain π S)).length

/-- Predicate: `A` is the unique minimum-length element of `F` on chain `π`. -/
def isMinHit (U : List Nat) (F : List Nat → Bool) (π A : List Nat) : Bool :=
  onChain π A && !((powerset U).filter F).any (fun S => strictSubB S A && onChain π S)

/-- Predicate: `M` is the unique maximum-length element of `F` on chain `π`. -/
def isMaxHit (U : List Nat) (F : List Nat → Bool) (π M : List Nat) : Bool :=
  onChain π M && !((powerset U).filter F).any (fun T => strictSubB M T && onChain π T)

/-- Every nonempty list of lists has an element of minimum length. -/
theorem exists_min_length : ∀ (L : List (List Nat)), L ≠ [] →
    ∃ A, A ∈ L ∧ ∀ S, S ∈ L → A.length ≤ S.length := by
  intro L; induction L with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self .., fun S hS => by rcases List.mem_singleton.mp hS; exact Nat.le_refl _⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨A, hA, hmin⟩
      by_cases hle : x.length ≤ A.length
      · refine ⟨x, List.mem_cons_self .., fun S hS => ?_⟩
        rcases List.mem_cons.mp hS with rfl | hS'
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin S hS')
      · refine ⟨A, List.mem_cons_of_mem x hA, fun S hS => ?_⟩
        rcases List.mem_cons.mp hS with rfl | hS'
        · omega
        · exact hmin S hS'

/-- Every nonempty list of lists has an element of maximum length. -/
theorem exists_max_length : ∀ (L : List (List Nat)), L ≠ [] →
    ∃ M, M ∈ L ∧ ∀ S, S ∈ L → S.length ≤ M.length := by
  intro L; induction L with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self .., fun S hS => by rcases List.mem_singleton.mp hS; exact Nat.le_refl _⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨M, hM, hmax⟩
      by_cases hle : M.length ≤ x.length
      · refine ⟨x, List.mem_cons_self .., fun S hS => ?_⟩
        rcases List.mem_cons.mp hS with rfl | hS'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax S hS') hle
      · refine ⟨M, List.mem_cons_of_mem x hM, fun S hS => ?_⟩
        rcases List.mem_cons.mp hS with rfl | hS'
        · omega
        · exact hmax S hS'

/-- On any split chain `π1 ++ π2` (`π1 ∈ perms A`, `π2 ∈ perms (complU U A)`),
    a set `T ∈ powerset (complU U A)` satisfies `onChain (π1 ++ π2) (unionU U A T) = onChain π2 T`. -/
theorem onChain_append_unionU {U A T π1 π2 : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hT : T ∈ powerset (complU U A))
    (hπ1 : π1 ∈ perms A) (hπ2 : π2 ∈ perms (complU U A)) :
    onChain (π1 ++ π2) (unionU U A T) = onChain π2 T := by
  have hp1 : π1.Perm A := (mem_perms_iff A π1).mp hπ1
  have hp2 : π2.Perm (complU U A) := (mem_perms_iff (complU U A) π2).mp hπ2
  have hlen1 : π1.length = A.length := hp1.length_eq
  have hlenU : (unionU U A T).length = A.length + T.length := length_unionU_disjoint hU hA hT
  have htk : (π1 ++ π2).take (unionU U A T).length = π1 ++ π2.take T.length := by
    rw [hlenU, ← hlen1, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  apply Bool.eq_iff_iff.mpr
  rw [onChain_iff, onChain_iff, htk]
  constructor
  · intro h z hzT
    have hzu : z ∈ unionU U A T := subset_unionU_right hT z hzT
    rcases List.mem_append.mp (h z hzu) with hz1 | hz2
    · exfalso
      have hzA : z ∈ A := hp1.mem_iff.mp hz1
      exact ((mem_complU_iff z).mp (powerset_subset hT z hzT)).2 hzA
    · exact hz2
  · intro h z hzu
    rcases ((mem_unionU_iff z).mp hzu).2 with hzA | hzT
    · exact List.mem_append_left _ (hp1.mem_iff.mpr hzA)
    · exact List.mem_append_right _ (h z hzT)

/-- On `π1 ++ π2` (`π1 ∈ perms A`), any subset `S ⊆ A` satisfies `onChain (π1 ++ π2) S = onChain π1 S`. -/
theorem onChain_append_sub {A S π1 π2 : List Nat} (hS : S ∈ powerset A) (hπ1 : π1 ∈ perms A) :
    onChain (π1 ++ π2) S = onChain π1 S := by
  have hp1 : π1.Perm A := (mem_perms_iff A π1).mp hπ1
  have hSle : S.length ≤ π1.length := by rw [hp1.length_eq]; exact powerset_length_le hS
  unfold onChain
  rw [List.take_append_of_le_length hSle]

/-- On `π1 ++ π2` (`π1 ∈ perms A`, `π2 ∈ perms (complU U A)`), `π1 ++ π2 ∈ perms U`. -/
theorem append_mem_perms {U A π1 π2 : List Nat} (hU : U.Nodup) (hA : A ∈ powerset U)
    (hπ1 : π1 ∈ perms A) (hπ2 : π2 ∈ perms (complU U A)) :
    π1 ++ π2 ∈ perms U := by
  have hp1 : π1.Perm A := (mem_perms_iff A π1).mp hπ1
  have hp2 : π2.Perm (complU U A) := (mem_perms_iff (complU U A) π2).mp hπ2
  have hAn : A.Nodup := powerset_nodup_elem hU hA
  have hnd : (A ++ complU U A).Nodup := by
    rw [List.nodup_append]; refine ⟨hAn, hU.filter _, ?_⟩
    intro x hx y hy heq; subst heq; exact ((mem_complU_iff x).mp hy).2 hx
  have hsplit : (A ++ complU U A).Perm U := by
    rw [perm_ext_iff_of_nodup' hnd hU]
    intro z; simp only [List.mem_append, mem_complU_iff]
    constructor
    · rintro (h | h); exact powerset_subset hA z h; exact h.1
    · intro hzU; by_cases h : z ∈ A; exact Or.inl h; exact Or.inr ⟨hzU, h⟩
  exact (mem_perms_iff U _).mpr ((hp1.append hp2).trans hsplit)

/-- Any `S ∈ powerset U` with `subsetB S A = true` lies in `powerset A`. -/
theorem mem_powerset_of_subsetB {U A S : List Nat} (hU : U.Nodup)
    (hA : A ∈ powerset U) (hS : S ∈ powerset U) (hsub : subsetB S A = true) :
    S ∈ powerset A := by
  have hSsub : S.Sublist U := (mem_powerset_iff U S).mp hS
  have hAsub : A.Sublist U := (mem_powerset_iff U A).mp hA
  have hmem : ∀ x, x ∈ S → x ∈ A := (subsetB_eq_true S A).mp hsub
  rw [mem_powerset_iff]
  -- Sublist of a Nodup list whose elements all lie in another Sublist A is a Sublist of A.
  have hgen : ∀ (W X Y : List Nat), W.Nodup → X.Sublist W → Y.Sublist W → (∀ z, z ∈ X → z ∈ Y) → X.Sublist Y := by
    intro W; induction W with
    | nil =>
      intro X Y _ hX hY _
      rw [List.sublist_nil.mp hX, List.sublist_nil.mp hY]; exact List.Sublist.slnil
    | cons w ws ih =>
      intro X Y hW hX hY hXY
      rcases List.nodup_cons.mp hW with ⟨hw, hws⟩
      cases hX with
      | cons _ hX' =>
        cases hY with
        | cons _ hY' => exact ih _ _ hws hX' hY' hXY
        | cons_cons _ hY' =>
          refine List.Sublist.cons w (ih _ _ hws hX' hY' (fun z hz => ?_))
          rcases List.mem_cons.mp (hXY z hz) with rfl | hz'
          · exact absurd (hX'.subset hz) hw
          · exact hz'
      | cons_cons _ hX' =>
        cases hY with
        | cons _ hY' =>
          exfalso; exact hw (hY'.subset (hXY w (List.mem_cons_self ..)))
        | cons_cons _ hY' =>
          refine List.Sublist.cons_cons w (ih _ _ hws hX' hY' (fun z hz => ?_))
          rcases List.mem_cons.mp (hXY z (List.mem_cons_of_mem w hz)) with rfl | hz'
          · exact absurd (hX'.subset hz) hw
          · exact hz'
  exact hgen U S A hU hSsub hAsub hmem

/-- **Min-Element Chain Partition Bound:**
    If for every `A ∈ F`, the upward shifted family `upwardShift U A F` on `U \ A` has
    `lubell ≤ B` (with `0 ≤ B`), then `lubell U F ≤ 1 + B`. -/
theorem lubell_le_one_add_max_upward {U : List Nat} (hU : U.Nodup) (F : List Nat → Bool)
    {B : Q} (hB0 : (0 : Q) ≤ B)
    (hup : ∀ A, A ∈ powerset U → F A = true →
      lubell (complU U A) (upwardShift U A F) ≤ B) :
    lubell U F ≤ 1 + B := by
  let fl := (powerset U).filter F
  have h1B : (0 : Q) ≤ 1 + B :=
    Q.le_congr (by decide) (Q.eq_refl _) (Q.add_le_add (by decide : (0 : Q) ≤ 1) hB0)
  -- Uniqueness of isMinHit on any chain π ∈ perms U
  have huniq : ∀ π, π ∈ perms U → ∀ A1, A1 ∈ fl → ∀ A2, A2 ∈ fl →
      isMinHit U F π A1 = true → isMinHit U F π A2 = true → A1 = A2 := by
    intro π hπ A1 hA1 A2 hA2 hm1 hm2
    rcases List.mem_filter.mp hA1 with ⟨hA1p, hFA1⟩
    rcases List.mem_filter.mp hA2 with ⟨hA2p, hFA2⟩
    simp only [isMinHit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hm1 hm2
    rcases onChain_comparable hU hπ hA1p hA2p hm1.1 hm2.1 with h12 | h21
    · by_cases hlen : A1.length < A2.length
      · exfalso
        have hst : strictSubB A1 A2 = true := by
          unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h12, hlen]
        have hbad := hm2.2 A1 hA1
        simp [hst, hm1.1] at hbad
      · have hlen' : A1.length = A2.length := by
          have := (onChain_perm_take hU hπ hA1p).mp hm1.1
          have := (onChain_perm_take hU hπ hA2p).mp hm2.1
          -- A1 ⊆ A2 and both Nodup implies A1.length ≤ A2.length
          have hsub : A1 ∈ powerset A2 := mem_powerset_of_subsetB hU hA2p hA1p ((subsetB_eq_true _ _).mpr h12)
          have := powerset_length_le hsub; omega
        exact powerset_ext hU hA1p hA2p (fun x => by
          have p1 := (onChain_perm_take hU hπ hA1p).mp hm1.1
          have p2 := (onChain_perm_take hU hπ hA2p).mp hm2.1
          rw [← p1.mem_iff, hlen', p2.mem_iff])
    · by_cases hlen : A2.length < A1.length
      · exfalso
        have hst : strictSubB A2 A1 = true := by
          unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h21, hlen]
        have hbad := hm1.2 A2 hA2
        simp [hst, hm2.1] at hbad
      · have hlen' : A2.length = A1.length := by
          have hsub : A2 ∈ powerset A1 := mem_powerset_of_subsetB hU hA1p hA2p ((subsetB_eq_true _ _).mpr h21)
          have := powerset_length_le hsub; omega
        exact powerset_ext hU hA1p hA2p (fun x => by
          have p1 := (onChain_perm_take hU hπ hA1p).mp hm1.1
          have p2 := (onChain_perm_take hU hπ hA2p).mp hm2.1
          rw [← p1.mem_iff, ← hlen', p2.mem_iff])
  -- Sum of isMinHit indicators over A ∈ fl is ≤ 1 for each π
  have hsum_ind_le : ∀ π, π ∈ perms U →
      sumQ fl (fun A => if isMinHit U F π A then (1 : Q) else 0) ≤ 1 := by
    intro π hπ
    have hflt_nd : (fl.filter (fun A => isMinHit U F π A)).Nodup := ((nodup_powerset hU).filter F).filter _
    have hflt_len : (fl.filter (fun A => isMinHit U F π A)).length ≤ 1 := by
      cases hf : fl.filter (fun A => isMinHit U F π A) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b bs =>
          exfalso
          have ha : a ∈ fl.filter (fun A => isMinHit U F π A) := by rw [hf]; exact List.mem_cons_self ..
          have hb : b ∈ fl.filter (fun A => isMinHit U F π A) := by rw [hf]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
          rcases List.mem_filter.mp ha with ⟨hafl, hma⟩
          rcases List.mem_filter.mp hb with ⟨hbfl, hmb⟩
          have hab := huniq π hπ a hafl b hbfl hma hmb
          rw [hf] at hflt_nd
          rcases List.nodup_cons.mp hflt_nd with ⟨hnot, _⟩
          exact hnot (hab ▸ List.mem_cons_self ..)
    have h1 := Q.eq_symm (sumQ_filter_eq_if fl (fun A => isMinHit U F π A) (fun _ => (1 : Q)))
    have h2 := Q.eq_trans (sumQ_const (fl.filter (fun A => isMinHit U F π A)) 1) (Q.mul_one _)
    have hle : Q.ofNat (fl.filter (fun A => isMinHit U F π A)).length ≤ 1 := by
      show ((fl.filter (fun A => isMinHit U F π A)).length : Int) * 1 ≤ 1 * 1; omega
    exact Q.le_congr (Q.eq_symm (Q.eq_trans h1 h2)) (Q.eq_refl 1) hle
  -- Every π with chainHits > 0 has a unique A ∈ fl with isMinHit π A = true
  have hhits_decomp : ∀ π, π ∈ perms U →
      Q.ofNat (chainHits U F π) ≈
      sumQ fl (fun A => if isMinHit U F π A then Q.ofNat (chainHits U F π) else 0) := by
    intro π hπ
    let hits := fl.filter (fun S => onChain π S)
    cases hh : hits with
    | nil =>
      have hzero : chainHits U F π = 0 := by unfold chainHits; change hits.length = 0; rw [hh]; rfl
      rw [hzero]
      have hall : ∀ A, A ∈ fl → (if isMinHit U F π A then Q.ofNat 0 else 0) ≈ (0 : Q) := by
        intro _ _; split <;> exact Q.eq_refl 0
      exact Q.eq_symm (Q.eq_trans (sumQ_congr hall) (sumQ_zero fl))
    | cons h0 hs =>
      have hne : hits ≠ [] := by rw [hh]; simp
      rcases exists_min_length hits hne with ⟨A0, hA0, hmin⟩
      rcases List.mem_filter.mp hA0 with ⟨hA0fl, honA0⟩
      have hmA0 : isMinHit U F π A0 = true := by
        simp only [isMinHit, honA0, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
        intro S hSfl
        by_cases honS : onChain π S = true
        · have hShits : S ∈ hits := List.mem_filter.mpr ⟨hSfl, honS⟩
          have hle := hmin S hShits
          have hst : strictSubB S A0 = false := by
            unfold strictSubB
            have : ¬(S.length < A0.length) := by omega
            simp [this]
          simp [hst]
        · simp [honS]
      have hflt_eq : fl.filter (fun A => isMinHit U F π A) = [A0] := by
        have hnd : (fl.filter (fun A => isMinHit U F π A)).Nodup := ((nodup_powerset hU).filter F).filter _
        have hp : (fl.filter (fun A => isMinHit U F π A)).Perm [A0] := by
          rw [perm_ext_iff_of_nodup' hnd (nodup_singleton A0)]
          intro A
          simp only [List.mem_filter, List.mem_singleton]
          constructor
          · rintro ⟨hAfl, hmA⟩; exact huniq π hπ A hAfl A0 hA0fl hmA hmA0
          · rintro rfl; exact ⟨hA0fl, hmA0⟩
        exact List.Perm.eq_singleton hp
      have h1 := Q.eq_symm (sumQ_filter_eq_if fl (fun A => isMinHit U F π A) (fun _ => Q.ofNat (chainHits U F π)))
      rw [hflt_eq] at h1
      have h2 : sumQ [A0] (fun _ => Q.ofNat (chainHits U F π)) ≈ Q.ofNat (chainHits U F π) := by
        simp only [sumQ]; exact Q.add_zero _
      exact Q.eq_symm (Q.eq_trans h1 h2)
  -- Key per-A bound: ∑_{π ∈ perms U} (if isMinHit π A then hits π else 0) ≤ (1 + B) * ∑_{π ∈ perms U} (if isMinHit π A then 1 else 0)
  have hperA : ∀ A, A ∈ fl →
      sumQ (perms U) (fun π => if isMinHit U F π A then Q.ofNat (chainHits U F π) else 0) ≤
      (1 + B) * sumQ (perms U) (fun π => if isMinHit U F π A then (1 : Q) else 0) := by
    intro A hAfl
    rcases List.mem_filter.mp hAfl with ⟨hAp, hFA⟩
    -- Filter perms U to onChain π A (since isMinHit implies onChain)
    have hfilt_eq : ∀ (g : List Nat → Q),
        sumQ (perms U) (fun π => if isMinHit U F π A then g π else 0) ≈
        sumQ ((perms U).filter (fun π => onChain π A)) (fun π => if isMinHit U F π A then g π else 0) := by
      intro g
      refine Q.eq_trans (Q.eq_symm (sumQ_congr (fun π _ => ?_)))
        (Q.eq_symm (sumQ_filter_eq_if (perms U) (fun π => onChain π A) (fun π => if isMinHit U F π A then g π else 0)))
      by_cases hon : onChain π A = true
      · simp [hon]; exact Q.eq_refl _
      · have hmf : isMinHit U F π A = false := by unfold isMinHit; simp [hon]
        simp [hon, hmf]; exact Q.eq_refl 0
    let Urest := complU U A
    let Fup := upwardShift U A F
    -- Prefix-only min predicate on π1 ∈ perms A
    let minPre (π1 : List Nat) : Bool :=
      !((powerset A).filter (fun S => F S && decide (S.length < A.length))).any (fun S => onChain π1 S)
    have hmin_split : ∀ π1, π1 ∈ perms A → ∀ π2, π2 ∈ perms Urest →
        isMinHit U F (π1 ++ π2) A = minPre π1 := by
      intro π1 hπ1 π2 hπ2
      have hπU := append_mem_perms hU hAp hπ1 hπ2
      have honA : onChain (π1 ++ π2) A = true := by
        have hp1 : π1.Perm A := (mem_perms_iff A π1).mp hπ1
        exact (onChain_perm_take hU hπU hAp).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
      apply Bool.eq_iff_iff.mpr
      simp only [isMinHit, minPre, honA, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h S hSf
        rcases List.mem_filter.mp hSf with ⟨hSA, hcond⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hSU : S ∈ powerset U := (mem_powerset_iff U S).mpr (((mem_powerset_iff A S).mp hSA).trans ((mem_powerset_iff U A).mp hAp))
        have hst : strictSubB S A = true := by
          unfold strictSubB; simp [(subsetB_eq_true _ _).mpr (powerset_subset hSA), hcond.2]
        have hbad := h S (List.mem_filter.mpr ⟨hSU, hcond.1⟩)
        rw [onChain_append_sub hSA hπ1] at hbad
        simp [hst] at hbad; exact Bool.eq_false_iff.mp hbad
      · intro h S hSfl
        rcases List.mem_filter.mp hSfl with ⟨hSU, hFS⟩
        by_cases hst : strictSubB S A = true
        · simp only [strictSubB, Bool.and_eq_true, decide_eq_true_eq] at hst
          have hSA : S ∈ powerset A := mem_powerset_of_subsetB hU hAp hSU hst.1
          rw [onChain_append_sub hSA hπ1]
          have hbad := h S (List.mem_filter.mpr ⟨hSA, by simp [hFS, hst.2]⟩)
          simp [hbad]
        · simp [hst]
    -- When minPre π1 = true, chainHits U F (π1 ++ π2) = 1 + chainHits Urest Fup π2
    have hhits_split : ∀ π1, π1 ∈ perms A → ∀ π2, π2 ∈ perms Urest →
        minPre π1 = true →
        chainHits U F (π1 ++ π2) = 1 + chainHits Urest Fup π2 := by
      intro π1 hπ1 π2 hπ2 hmp
      have hπU := append_mem_perms hU hAp hπ1 hπ2
      have hmA : isMinHit U F (π1 ++ π2) A = true := by rw [hmin_split π1 hπ1 π2 hπ2]; exact hmp
      have honA : onChain (π1 ++ π2) A = true := (Bool.and_eq_true _ _).mp hmA |>.1
      let L_all := fl.filter (fun S => onChain (π1 ++ π2) S)
      let L_up := ((powerset Urest).filter Fup).filter (fun T => onChain π2 T)
      have hA_in : A ∈ L_all := List.mem_filter.mpr ⟨hAfl, honA⟩
      have hmap_nd : (A :: L_up.map (unionU U A)).Nodup := by
        have hnd_up : (L_up.map (unionU U A)).Nodup := by
          have hgen : ∀ (L : List (List Nat)), L.Nodup → (∀ T, T ∈ L → T ∈ powerset Urest) →
              (L.map (unionU U A)).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons T Ts ih =>
              intro hnd hmem
              rcases List.nodup_cons.mp hnd with ⟨hnot, hTs⟩
              refine List.nodup_cons.mpr ⟨?_, ih hTs (fun x hx => hmem x (List.mem_cons_of_mem T hx))⟩
              intro hm; rcases List.mem_map.mp hm with ⟨T', hT', heq⟩
              exact hnot ((unionU_inj_on_compl hU (hmem T' (List.mem_cons_of_mem T hT')) (hmem T (List.mem_cons_self ..)) heq) ▸ hT')
          exact hgen L_up (((nodup_powerset (hU.filter _)).filter Fup).filter _) (fun T hT => (List.mem_filter.mp (List.mem_filter.mp hT).1).1)
        refine List.nodup_cons.mpr ⟨?_, hnd_up⟩
        intro hm; rcases List.mem_map.mp hm with ⟨T, hTL, heq⟩
        rcases List.mem_filter.mp (List.mem_filter.mp hTL).1 with ⟨hTp, hFT⟩
        simp only [Fup, upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hFT
        have hlen := length_unionU_disjoint hU hAp hTp
        rw [heq] at hlen
        have hpos : 0 < T.length := by cases T with | nil => exact absurd rfl hFT.1 | cons _ _ => simp
        omega
      have hperm : L_all.Perm (A :: L_up.map (unionU U A)) := by
        rw [perm_ext_iff_of_nodup' (((nodup_powerset hU).filter F).filter _) hmap_nd]
        intro S
        simp only [L_up, List.mem_cons, List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨⟨hSp, hFS⟩, honS⟩
          by_cases hSA : S = A
          · exact Or.inl hSA
          · right
            -- Since S ≠ A and both lie on π1 ++ π2, S must be a strict superset of A
            have hAsubS : ∀ z, z ∈ A → z ∈ S := by
              rcases onChain_comparable hU hπU hAp hSp honA honS with h | h
              · exact h
              · exfalso
                have hSsubA : S ∈ powerset A := mem_powerset_of_subsetB hU hAp hSp ((subsetB_eq_true _ _).mpr h)
                have hlen := powerset_length_le hSsubA
                by_cases hlt : S.length < A.length
                · have hst : strictSubB S A = true := by unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h, hlt]
                  simp only [isMinHit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hmA
                  have hbad := hmA.2 S (List.mem_filter.mpr ⟨hSp, hFS⟩)
                  simp [hst, honS] at hbad
                · have hlen_eq : S.length = A.length := by omega
                  have hp1 := (onChain_perm_take hU hπU hSp).mp honS
                  have hp2 := (onChain_perm_take hU hπU hAp).mp honA
                  exact hSA (powerset_ext hU hSp hAp (fun x => by rw [← hp1.mem_iff, hlen_eq, hp2.mem_iff]))
            let T := diffU S A
            have hTp : T ∈ powerset Urest := by
              have hTU : T ∈ powerset U := (mem_powerset_iff U T).mpr ((List.filter_sublist).trans ((mem_powerset_iff U S).mp hSp))
              exact mem_powerset_of_subsetB hU (complU_mem_powerset U A) hTU
                ((subsetB_eq_true _ _).mpr (fun z hz => by
                  rcases (mem_diffU_iff z).mp hz with ⟨hzS, hznA⟩
                  exact (mem_complU_iff z).mpr ⟨powerset_subset hSp z hzS, hznA⟩))
            have hunion : unionU U A T = S := by
              apply powerset_ext hU (unionU_mem_powerset U A T) hSp
              intro z
              rw [mem_unionU_iff]
              have hzT_iff : z ∈ T ↔ z ∈ S ∧ z ∉ A := mem_diffU_iff z
              rw [hzT_iff]
              constructor
              · rintro ⟨_, hzA | ⟨hzS, _⟩⟩; exact hAsubS z hzA; exact hzS
              · intro hzS
                refine ⟨powerset_subset hSp z hzS, ?_⟩
                by_cases hzA : z ∈ A; exact Or.inl hzA; exact Or.inr ⟨hzS, hzA⟩
            have hTne : T ≠ [] := by
              intro hnil; rw [hnil] at hunion
              have hSA' : A = S := by
                rw [← hunion]
                apply powerset_ext hU hAp (unionU_mem_powerset U A [])
                intro z; simp only [mem_unionU_iff, List.not_mem_nil, or_false]
                exact ⟨fun h => ⟨powerset_subset hAp z h, h⟩, fun h => h.2⟩
              exact hSA hSA'.symm
            have hFT : Fup T = true := by
              simp only [Fup, upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
              exact ⟨hTne, hunion ▸ hFS⟩
            have honT : onChain π2 T = true := by
              rw [← onChain_append_unionU hU hAp hTp hπ1 hπ2, hunion]; exact honS
            exact ⟨T, ⟨⟨hTp, hFT⟩, honT⟩, hunion⟩
        · rintro (rfl | ⟨T, ⟨⟨hTp, hFT⟩, honT⟩, rfl⟩)
          · exact ⟨⟨hAp, hFA⟩, honA⟩
          · simp only [Fup, upwardShift, Bool.and_eq_true] at hFT
            exact ⟨⟨unionU_mem_powerset U A T, hFT.2⟩, (onChain_append_unionU hU hAp hTp hπ1 hπ2).symm ▸ honT⟩
      have hlen := hperm.length_eq
      simp only [List.length_cons, List.length_map] at hlen
      show L_all.length = 1 + L_up.length; omega
    -- Now split both LHS and RHS via sumQ_perms_prefix_split
    have hlhs := Q.eq_trans (hfilt_eq (fun π => Q.ofNat (chainHits U F π)))
      (sumQ_perms_prefix_split hU hAp (fun π => if isMinHit U F π A then Q.ofNat (chainHits U F π) else 0))
    have hrhs := Q.eq_trans (hfilt_eq (fun _ => (1 : Q)))
      (sumQ_perms_prefix_split hU hAp (fun π => if isMinHit U F π A then (1 : Q) else 0))
    have hmul_rhs : (1 + B) * sumQ (perms U) (fun π => if isMinHit U F π A then (1 : Q) else 0) ≈
        sumQ (perms A) (fun π1 =>
          sumQ (perms Urest) (fun π2 => (1 + B) * (if isMinHit U F (π1 ++ π2) A then (1 : Q) else 0))) := by
      refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hrhs) ?_
      refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) (sumQ_congr (fun π1 _ => ?_))
      exact Q.eq_symm (sumQ_mul_left _ _ _)
    refine Q.le_congr (Q.eq_symm hlhs) (Q.eq_symm hmul_rhs) (sumQ_le_sumQ (fun π1 hπ1 => ?_))
    by_cases hmp : minPre π1 = true
    · -- LHS inner sum = ∑_{π2} (1 + chainHits Urest Fup π2) = fact |Urest| * (1 + lubell Urest Fup)
      have hL : sumQ (perms Urest) (fun π2 => if isMinHit U F (π1 ++ π2) A then Q.ofNat (chainHits U F (π1 ++ π2)) else 0) ≈
          Q.ofNat (fact Urest.length) * (1 + lubell Urest Fup) := by
        have h1 : sumQ (perms Urest) (fun π2 => if isMinHit U F (π1 ++ π2) A then Q.ofNat (chainHits U F (π1 ++ π2)) else 0) ≈
            sumQ (perms Urest) (fun π2 => (1 : Q) + Q.ofNat (chainHits Urest Fup π2)) := by
          refine sumQ_congr (fun π2 hπ2 => ?_)
          rw [hmin_split π1 hπ1 π2 hπ2, hmp]; simp only [↓reduceIte]
          rw [hhits_split π1 hπ1 π2 hπ2 hmp]
          exact Q.ofNat_add 1 _
        have h2 : sumQ (perms Urest) (fun π2 => (1 : Q) + Q.ofNat (chainHits Urest Fup π2)) ≈
            Q.ofNat (fact Urest.length) + sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2)) := by
          refine Q.eq_trans (sumQ_add _ _ _) (Q.add_congr ?_ (Q.eq_refl _))
          exact Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
        have h3 : sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2)) ≈
            Q.ofNat (fact Urest.length) * lubell Urest Fup := by
          have hUrest_nd : Urest.Nodup := hU.filter _
          have havg := lubell_eq_chain_avg hUrest_nd Fup
          have hmul : Q.ofNat (fact Urest.length) * lubell Urest Fup ≈
              Q.ofNat (fact Urest.length) * Q.divNat (sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2))) (fact Urest.length) (fact_pos _) :=
            Q.mul_congr (Q.eq_refl _) havg
          have hcan : Q.ofNat (fact Urest.length) * Q.divNat (sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2))) (fact Urest.length) (fact_pos _) ≈
              sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2)) := by
            let s := sumQ (perms Urest) (fun π2 => Q.ofNat (chainHits Urest Fup π2))
            show ((fact Urest.length : Int) * s.num) * (s.den : Int) = s.num * ((1 * (s.den * fact Urest.length) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
          exact Q.eq_symm (Q.eq_trans hmul hcan)
        have h4 : Q.ofNat (fact Urest.length) + Q.ofNat (fact Urest.length) * lubell Urest Fup ≈
            Q.ofNat (fact Urest.length) * (1 + lubell Urest Fup) := by
          exact Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_one _)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add _ _ _))
        exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.add_congr (Q.eq_refl _) h3) h4))
      have hR : sumQ (perms Urest) (fun π2 => (1 + B) * (if isMinHit U F (π1 ++ π2) A then (1 : Q) else 0)) ≈
          Q.ofNat (fact Urest.length) * (1 + B) := by
        have h1 : sumQ (perms Urest) (fun π2 => (1 + B) * (if isMinHit U F (π1 ++ π2) A then (1 : Q) else 0)) ≈
            sumQ (perms Urest) (fun _ => (1 + B)) := by
          refine sumQ_congr (fun π2 hπ2 => ?_)
          rw [hmin_split π1 hπ1 π2 hπ2, hmp]; simp only [↓reduceIte]; exact Q.mul_one _
        exact Q.eq_trans h1 (Q.eq_trans (sumQ_const _ _) (by rw [length_perms]; exact Q.eq_refl _))
      exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR)
        (Q.mul_le_mul_of_nonneg_left (Q.ofNat_nonneg _) (Q.add_le_add_left 1 (hup A hAp hFA)))
    · have hmpf : minPre π1 = false := Bool.eq_false_iff.mpr hmp
      have hL : sumQ (perms Urest) (fun π2 => if isMinHit U F (π1 ++ π2) A then Q.ofNat (chainHits U F (π1 ++ π2)) else 0) ≈ 0 :=
        Q.eq_trans (sumQ_congr (fun π2 hπ2 => by rw [hmin_split π1 hπ1 π2 hπ2, hmpf]; exact Q.eq_refl 0)) (sumQ_zero _)
      have hR : sumQ (perms Urest) (fun π2 => (1 + B) * (if isMinHit U F (π1 ++ π2) A then (1 : Q) else 0)) ≈ 0 :=
        Q.eq_trans (sumQ_congr (fun π2 hπ2 => by rw [hmin_split π1 hπ1 π2 hπ2, hmpf]; exact Q.mul_zero _)) (sumQ_zero _)
      exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR) (Q.le_refl 0)
  -- Sum hperA over A ∈ fl and swap back to π ∈ perms U
  have hsum_all : sumQ (perms U) (fun π => Q.ofNat (chainHits U F π)) ≤
      (1 + B) * Q.ofNat (fact U.length) := by
    have hL1 : sumQ (perms U) (fun π => Q.ofNat (chainHits U F π)) ≈
        sumQ fl (fun A => sumQ (perms U) (fun π => if isMinHit U F π A then Q.ofNat (chainHits U F π) else 0)) :=
      Q.eq_trans (sumQ_congr hhits_decomp) (sumQ_swap (perms U) fl _)
    have hmid : sumQ fl (fun A => sumQ (perms U) (fun π => if isMinHit U F π A then Q.ofNat (chainHits U F π) else 0)) ≤
        (1 + B) * sumQ fl (fun A => sumQ (perms U) (fun π => if isMinHit U F π A then (1 : Q) else 0)) :=
      Q.le_congr (Q.eq_refl _) (sumQ_mul_left _ _ _) (sumQ_le_sumQ hperA)
    have hR1 : sumQ fl (fun A => sumQ (perms U) (fun π => if isMinHit U F π A then (1 : Q) else 0)) ≤
        Q.ofNat (fact U.length) := by
      have hsw := Q.eq_symm (sumQ_swap (perms U) fl (fun π A => if isMinHit U F π A then (1 : Q) else 0))
      have h1 := sumQ_le_sumQ hsum_ind_le
      have h2 : sumQ (perms U) (fun _ => (1 : Q)) ≈ Q.ofNat (fact U.length) :=
        Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
      exact Q.le_congr (Q.eq_symm hsw) h2 h1
    exact Q.le_trans (Q.le_congr (Q.eq_symm hL1) (Q.eq_refl _) hmid)
      (Q.mul_le_mul_of_nonneg_left h1B hR1)
  -- Divide by fact U.length
  have hdiv_rhs : Q.divNat ((1 + B) * Q.ofNat (fact U.length)) (fact U.length) (fact_pos _) ≈ 1 + B := by
    show ((1 + B).num * (fact U.length : Int)) * ((1 + B).den : Int) =
         (1 + B).num * ((((1 + B).den * 1) * fact U.length : Nat) : Int)
    simp only [Nat.mul_one, Int.natCast_mul]; ac_rfl
  exact Q.le_congr (Q.eq_symm (lubell_eq_chain_avg hU F)) hdiv_rhs
    (Q.divNat_le_divNat _ (fact_pos _) hsum_all)

/-- Elementary binomial lower bound: `m ≤ choose m j` for `1 ≤ j ≤ m - 1`. -/
theorem length_le_choose_interior {m j : Nat} (hj1 : 1 ≤ j) (hjm : j + 1 ≤ m) :
    m ≤ choose m j := by
  have hch1 : choose m 1 = m := by
    have h := choose_step (n := m) (k := 1) (by omega) (by omega)
    simp only [Nat.one_mul, Nat.sub_self, choose_zero, Nat.mul_one] at h; exact h
  by_cases hmid : j ≤ m / 2
  · exact Nat.le_trans (Nat.le_of_eq hch1.symm) (choose_le_of_le_mid hj1 hmid)
  · rw [← choose_symm (by omega : j ≤ m)]
    exact Nat.le_trans (Nat.le_of_eq hch1.symm) (choose_le_of_le_mid (by omega) (by omega))

/-- **Max-Element Tail Bound for `Λ_k`-Free Families:**
    If `IsLambdaKFree U k G` and `k ≤ r0 + 1` (e.g. `k = 5, r0 = 4` or `k = 6, r0 = 5`),
    then on the set `C_ge` of chains hitting at least one set of size `≥ r0` in `G`,
    the sum of `chainHits U G π` over `C_ge` is at most `2 * |C_ge|`. -/
theorem max_element_tail_bound {U : List Nat} (hU : U.Nodup) {k r0 : Nat}
    {G : List Nat → Bool} (hLk : IsLambdaKFree U k G) (hkr : k ≤ r0 + 1) (hr0 : 1 ≤ r0) :
    let Gge := (powerset U).filter (fun S => G S && decide (r0 ≤ S.length))
    let Cge := (perms U).filter (fun π => Gge.any (fun S => onChain π S))
    sumQ Cge (fun π => Q.ofNat (chainHits U G π)) ≤ (2 : Q) * Q.ofNat Cge.length := by
  intro Gge Cge
  let gl := (powerset U).filter G
  -- Uniqueness of isMaxHit on any chain π ∈ perms U
  have huniq : ∀ π, π ∈ perms U → ∀ M1, M1 ∈ gl → ∀ M2, M2 ∈ gl →
      isMaxHit U G π M1 = true → isMaxHit U G π M2 = true → M1 = M2 := by
    intro π hπ M1 hM1 M2 hM2 hm1 hm2
    rcases List.mem_filter.mp hM1 with ⟨hM1p, hGM1⟩
    rcases List.mem_filter.mp hM2 with ⟨hM2p, hGM2⟩
    simp only [isMaxHit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hm1 hm2
    rcases onChain_comparable hU hπ hM1p hM2p hm1.1 hm2.1 with h12 | h21
    · by_cases hlen : M1.length < M2.length
      · exfalso
        have hst : strictSubB M1 M2 = true := by unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h12, hlen]
        have hbad := hm1.2 M2 hM2; simp [hst, hm2.1] at hbad
      · have hsub : M1 ∈ powerset M2 := mem_powerset_of_subsetB hU hM2p hM1p ((subsetB_eq_true _ _).mpr h12)
        have hlen' : M1.length = M2.length := by have := powerset_length_le hsub; omega
        exact powerset_ext hU hM1p hM2p (fun x => by
          have p1 := (onChain_perm_take hU hπ hM1p).mp hm1.1
          have p2 := (onChain_perm_take hU hπ hM2p).mp hm2.1
          rw [← p1.mem_iff, hlen', p2.mem_iff])
    · by_cases hlen : M2.length < M1.length
      · exfalso
        have hst : strictSubB M2 M1 = true := by unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h21, hlen]
        have hbad := hm2.2 M1 hM1; simp [hst, hm1.1] at hbad
      · have hsub : M2 ∈ powerset M1 := mem_powerset_of_subsetB hU hM1p hM2p ((subsetB_eq_true _ _).mpr h21)
        have hlen' : M2.length = M1.length := by have := powerset_length_le hsub; omega
        exact powerset_ext hU hM1p hM2p (fun x => by
          have p1 := (onChain_perm_take hU hπ hM1p).mp hm1.1
          have p2 := (onChain_perm_take hU hπ hM2p).mp hm2.1
          rw [← p1.mem_iff, ← hlen', p2.mem_iff])
  -- Every π ∈ Cge has a unique M ∈ Gge with isMaxHit U G π M = true; and if isMaxHit U G π M = true for M ∈ Gge, then π ∈ Cge
  have hmem_Cge_of_max : ∀ π, π ∈ perms U → ∀ M, M ∈ Gge → isMaxHit U G π M = true → π ∈ Cge := by
    intro π hπ M hM hm
    have hon : onChain π M = true := (Bool.and_eq_true _ _).mp hm |>.1
    exact List.mem_filter.mpr ⟨hπ, List.any_eq_true.mpr ⟨M, hM, hon⟩⟩
  have hunique_Gge : ∀ π, π ∈ Cge →
      Gge.filter (fun M => isMaxHit U G π M) ≠ [] ∧ (Gge.filter (fun M => isMaxHit U G π M)).length = 1 := by
    intro π hπC
    rcases List.mem_filter.mp hπC with ⟨hπ, hany⟩
    rcases List.any_eq_true.mp hany with ⟨S0, hS0, honS0⟩
    rcases List.mem_filter.mp hS0 with ⟨hS0p, hS0c⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS0c
    let hits := gl.filter (fun S => onChain π S)
    have hS0in : S0 ∈ hits := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hS0p, hS0c.1⟩, honS0⟩
    have hne : hits ≠ [] := by intro h; rw [h] at hS0in; exact absurd hS0in List.not_mem_nil
    rcases exists_max_length hits hne with ⟨M0, hM0, hmax⟩
    rcases List.mem_filter.mp hM0 with ⟨hM0gl, honM0⟩
    rcases List.mem_filter.mp hM0gl with ⟨hM0p, hGM0⟩
    have hM0ge : r0 ≤ M0.length := Nat.le_trans hS0c.2 (hmax S0 hS0in)
    have hM0Gge : M0 ∈ Gge := List.mem_filter.mpr ⟨hM0p, by simp [hGM0, hM0ge]⟩
    have hmM0 : isMaxHit U G π M0 = true := by
      simp only [isMaxHit, honM0, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      intro T hTgl
      by_cases honT : onChain π T = true
      · have hle := hmax T (List.mem_filter.mpr ⟨hTgl, honT⟩)
        have hst : strictSubB M0 T = false := by
          unfold strictSubB; rw [decide_eq_false (by omega)]; simp
        simp [hst]
      · simp [honT]
    have hflt_eq : Gge.filter (fun M => isMaxHit U G π M) = [M0] := by
      have hnd : (Gge.filter (fun M => isMaxHit U G π M)).Nodup := ((nodup_powerset hU).filter _).filter _
      have hp : (Gge.filter (fun M => isMaxHit U G π M)).Perm [M0] := by
        rw [perm_ext_iff_of_nodup' hnd (nodup_singleton M0)]
        intro M; simp only [List.mem_filter, List.mem_singleton]
        constructor
        · rintro ⟨hMG, hmM⟩
          rcases List.mem_filter.mp hMG with ⟨hMp, hMc⟩
          exact huniq π hπ M (List.mem_filter.mpr ⟨hMp, (Bool.and_eq_true _ _).mp hMc |>.1⟩) M0 hM0gl hmM hmM0
        · rintro rfl; exact ⟨hM0Gge, hmM0⟩
      exact List.Perm.eq_singleton hp
    rw [hflt_eq]; exact ⟨by simp, rfl⟩
  -- For any π ∈ Cge and any f : Q, f ≈ ∑_{M ∈ Gge} (if isMaxHit π M then f else 0)
  have hdecomp_Cge : ∀ π, π ∈ Cge → ∀ (v : Q),
      v ≈ sumQ Gge (fun M => if isMaxHit U G π M then v else 0) := by
    intro π hπC v
    have h1 := Q.eq_symm (sumQ_filter_eq_if Gge (fun M => isMaxHit U G π M) (fun _ => v))
    have h2 := sumQ_const (Gge.filter (fun M => isMaxHit U G π M)) v
    have hlen := (hunique_Gge π hπC).2
    rw [hlen] at h2
    exact Q.eq_symm (Q.eq_trans h1 (Q.eq_trans h2 (Q.one_mul v)))
  -- Per-M bound on perms U: ∑_{π ∈ perms U} (if isMaxHit π M then hits π else 0) ≤ 2 * ∑_{π ∈ perms U} (if isMaxHit π M then 1 else 0)
  have hperM : ∀ M, M ∈ Gge →
      sumQ (perms U) (fun π => if isMaxHit U G π M then Q.ofNat (chainHits U G π) else 0) ≤
      (2 : Q) * sumQ (perms U) (fun π => if isMaxHit U G π M then (1 : Q) else 0) := by
    intro M hMGge
    rcases List.mem_filter.mp hMGge with ⟨hMp, hMc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMc
    rcases hMc with ⟨hGM, hMlen⟩
    have hfilt_eq : ∀ (g : List Nat → Q),
        sumQ (perms U) (fun π => if isMaxHit U G π M then g π else 0) ≈
        sumQ ((perms U).filter (fun π => onChain π M)) (fun π => if isMaxHit U G π M then g π else 0) := by
      intro g
      refine Q.eq_trans (Q.eq_symm (sumQ_congr (fun π _ => ?_)))
        (Q.eq_symm (sumQ_filter_eq_if (perms U) (fun π => onChain π M) (fun π => if isMaxHit U G π M then g π else 0)))
      by_cases hon : onChain π M = true
      · simp [hon]; exact Q.eq_refl _
      · have hmf : isMaxHit U G π M = false := by unfold isMaxHit; simp [hon]
        simp [hon, hmf]; exact Q.eq_refl 0
    let Urest := complU U M
    let maxSuf (π2 : List Nat) : Bool :=
      !((powerset Urest).filter (upwardShift U M G)).any (fun T => onChain π2 T)
    have hmax_split : ∀ π1, π1 ∈ perms M → ∀ π2, π2 ∈ perms Urest →
        isMaxHit U G (π1 ++ π2) M = maxSuf π2 := by
      intro π1 hπ1 π2 hπ2
      have hπU := append_mem_perms hU hMp hπ1 hπ2
      have honM : onChain (π1 ++ π2) M = true := by
        have hp1 : π1.Perm M := (mem_perms_iff M π1).mp hπ1
        exact (onChain_perm_take hU hπU hMp).mpr (by rw [← hp1.length_eq, List.take_left]; exact hp1)
      apply Bool.eq_iff_iff.mpr
      simp only [isMaxHit, maxSuf, honM, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h T hTf
        rcases List.mem_filter.mp hTf with ⟨hTp, hGT⟩
        simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hGT
        have hst := strictSubB_of_unionU hU hMp hTp hGT.1
        have hbad := h (unionU U M T) (List.mem_filter.mpr ⟨unionU_mem_powerset U M T, hGT.2⟩)
        rw [onChain_append_unionU hU hMp hTp hπ1 hπ2] at hbad
        simp [hst] at hbad; exact Bool.eq_false_iff.mp hbad
      · intro h T hTgl
        rcases List.mem_filter.mp hTgl with ⟨hTp, hGT⟩
        by_cases hst : strictSubB M T = true
        · simp only [strictSubB, Bool.and_eq_true, decide_eq_true_eq] at hst
          let D := diffU T M
          have hDp : D ∈ powerset Urest := by
            have hDU : D ∈ powerset U := (mem_powerset_iff U D).mpr ((List.filter_sublist).trans ((mem_powerset_iff U T).mp hTp))
            exact mem_powerset_of_subsetB hU (complU_mem_powerset U M) hDU
              ((subsetB_eq_true _ _).mpr (fun z hz => by
                rcases (mem_diffU_iff z).mp hz with ⟨hzT, hznM⟩
                exact (mem_complU_iff z).mpr ⟨powerset_subset hTp z hzT, hznM⟩))
          have hMsubT := (subsetB_eq_true M T).mp hst.1
          have hunion : unionU U M D = T := by
            apply powerset_ext hU (unionU_mem_powerset U M D) hTp
            intro z
            rw [mem_unionU_iff]
            have hzD_iff : z ∈ D ↔ z ∈ T ∧ z ∉ M := mem_diffU_iff z
            rw [hzD_iff]
            constructor
            · rintro ⟨_, hzM | ⟨hzT, _⟩⟩; exact hMsubT z hzM; exact hzT
            · intro hzT; refine ⟨powerset_subset hTp z hzT, ?_⟩
              by_cases hzM : z ∈ M; exact Or.inl hzM; exact Or.inr ⟨hzT, hzM⟩
          have hDne : D ≠ [] := by
            intro hnil
            have hlen := length_unionU_disjoint hU hMp hDp
            rw [hunion, hnil] at hlen; simp at hlen; omega
          have hGD : upwardShift U M G D = true := by
            simp only [upwardShift, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
            exact ⟨hDne, hunion ▸ hGT⟩
          have hbad := h D (List.mem_filter.mpr ⟨hDp, hGD⟩)
          rw [← hunion, onChain_append_unionU hU hMp hDp hπ1 hπ2]
          simp [hbad]
        · simp [hst]
    -- When maxSuf π2 = true, chainHits U G (π1 ++ π2) = 1 + chainHits M Gsub π1
    let Gsub : List Nat → Bool := fun S => G S && decide (S.length < M.length)
    have hhits_split : ∀ π1, π1 ∈ perms M → ∀ π2, π2 ∈ perms Urest →
        maxSuf π2 = true →
        chainHits U G (π1 ++ π2) = 1 + chainHits M Gsub π1 := by
      intro π1 hπ1 π2 hπ2 hms
      have hπU := append_mem_perms hU hMp hπ1 hπ2
      have hmM : isMaxHit U G (π1 ++ π2) M = true := by rw [hmax_split π1 hπ1 π2 hπ2]; exact hms
      have honM : onChain (π1 ++ π2) M = true := (Bool.and_eq_true _ _).mp hmM |>.1
      let L_all := gl.filter (fun S => onChain (π1 ++ π2) S)
      let L_sub := ((powerset M).filter Gsub).filter (fun S => onChain π1 S)
      have hnd_r : (M :: L_sub).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, (((nodup_powerset (powerset_nodup_elem hU hMp)).filter Gsub).filter _)⟩
        intro hm
        have hcond := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
        simp only [Gsub, Bool.and_eq_true, decide_eq_true_eq] at hcond; omega
      have hperm : L_all.Perm (M :: L_sub) := by
        rw [perm_ext_iff_of_nodup' (((nodup_powerset hU).filter G).filter _) hnd_r]
        intro S
        simp only [L_sub, List.mem_cons, List.mem_filter, Gsub, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hSp, hGS⟩, honS⟩
          by_cases hSM : S = M
          · exact Or.inl hSM
          · right
            have hSsubM : ∀ z, z ∈ S → z ∈ M := by
              rcases onChain_comparable hU hπU hSp hMp honS honM with h | h
              · exact h
              · exfalso
                have hMsubS : M ∈ powerset S := mem_powerset_of_subsetB hU hSp hMp ((subsetB_eq_true _ _).mpr h)
                have hlen := powerset_length_le hMsubS
                by_cases hlt : M.length < S.length
                · have hst : strictSubB M S = true := by unfold strictSubB; simp [(subsetB_eq_true _ _).mpr h, hlt]
                  simp only [isMaxHit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hmM
                  have hbad := hmM.2 S (List.mem_filter.mpr ⟨hSp, hGS⟩)
                  simp [hst, honS] at hbad
                · have hlen_eq : M.length = S.length := by omega
                  have hp1 := (onChain_perm_take hU hπU hSp).mp honS
                  have hp2 := (onChain_perm_take hU hπU hMp).mp honM
                  exact hSM (powerset_ext hU hSp hMp (fun x => by rw [← hp1.mem_iff, ← hlen_eq, hp2.mem_iff]))
            have hSMp : S ∈ powerset M := mem_powerset_of_subsetB hU hMp hSp ((subsetB_eq_true _ _).mpr hSsubM)
            have hSlt : S.length < M.length := by
              have hle := powerset_length_le hSMp
              by_cases heq : S.length = M.length
              · exfalso
                have hp1 := (onChain_perm_take hU hπU hSp).mp honS
                have hp2 := (onChain_perm_take hU hπU hMp).mp honM
                exact hSM (powerset_ext hU hSp hMp (fun x => by rw [← hp1.mem_iff, heq, hp2.mem_iff]))
              · omega
            rw [onChain_append_sub hSMp hπ1] at honS
            exact ⟨⟨hSMp, hGS, hSlt⟩, honS⟩
        · rintro (rfl | ⟨⟨hSMp, hGS, _⟩, hon1⟩)
          · exact ⟨⟨hMp, hGM⟩, honM⟩
          · have hSU : S ∈ powerset U := (mem_powerset_iff U S).mpr (((mem_powerset_iff M S).mp hSMp).trans ((mem_powerset_iff U M).mp hMp))
            rw [← onChain_append_sub hSMp hπ1 (π2 := π2)] at hon1
            exact ⟨⟨hSU, hGS⟩, hon1⟩
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      show L_all.length = 1 + L_sub.length; omega
    -- Bound lubell M Gsub ≤ 1 using IsLambdaKFree U k G and k ≤ r0 + 1 ≤ M.length + 1
    have hlub_sub_le : lubell M Gsub ≤ 1 := by
      have hLkM := hLk.2 M hMp hGM
      let L_sub := (powerset M).filter Gsub
      let L_strict := (powerset U).filter (fun B => G B && strictSubB B M)
      have hsub_len : L_sub.length ≤ L_strict.length := by
        have hsub_mem : ∀ B, B ∈ L_sub → B ∈ L_strict := by
          intro B hB
          rcases List.mem_filter.mp hB with ⟨hBM, hcond⟩
          simp only [Gsub, Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hBU : B ∈ powerset U := (mem_powerset_iff U B).mpr (((mem_powerset_iff M B).mp hBM).trans ((mem_powerset_iff U M).mp hMp))
          have hst : strictSubB B M = true := by
            unfold strictSubB; simp [(subsetB_eq_true _ _).mpr (powerset_subset hBM), hcond.2]
          exact List.mem_filter.mpr ⟨hBU, by simp [hcond.1, hst]⟩
        have hle_len : ∀ (A' B' : List (List Nat)), A'.Nodup → (∀ x, x ∈ A' → x ∈ B') → A'.length ≤ B'.length := by
          intro A'; induction A' with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a as ih =>
            intro B' hnd hs
            rcases List.nodup_cons.mp hnd with ⟨han, has⟩
            have haB : a ∈ B' := hs a (List.mem_cons_self ..)
            let B2 := B'.filter (fun y => decide (y ≠ a))
            have hsub' : ∀ x, x ∈ as → x ∈ B2 := fun x hx =>
              List.mem_filter.mpr ⟨hs x (List.mem_cons_of_mem a hx), decide_eq_true (fun h => han (h ▸ hx))⟩
            have h1 := ih B2 has hsub'
            have hlt : B2.length < B'.length := by
              have hgen : ∀ (L : List (List Nat)), a ∈ L → (L.filter (fun y => decide (y ≠ a))).length < L.length := by
                intro L; induction L with
                | nil => intro h; exact absurd h List.not_mem_nil
                | cons y ys ihy =>
                  intro hmem
                  rcases List.mem_cons.mp hmem with rfl | hys
                  · have hfl : ((a :: ys).filter (fun z => decide (z ≠ a))) = ys.filter (fun z => decide (z ≠ a)) := by
                      rw [List.filter_cons]; simp
                    rw [hfl, List.length_cons]
                    have := List.length_filter_le (fun z => decide (z ≠ a)) ys; omega
                  · have hlt' := ihy hys
                    rw [List.filter_cons, List.length_cons]
                    cases decide (y ≠ a)
                    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                    · simp only [↓reduceIte, List.length_cons]; omega
              exact hgen B' haB
            simp only [List.length_cons]; omega
        exact hle_len L_sub L_strict ((nodup_powerset (powerset_nodup_elem hU hMp)).filter Gsub) hsub_mem
      have hcount_le : L_sub.length ≤ M.length := by dsimp only [L_strict] at hsub_len; omega
      have hMpos : 0 < M.length := by omega
      have hterm : ∀ S, S ∈ L_sub → lubellWeight M S ≤ Q.mk' 1 M.length hMpos := by
        intro S hS
        rcases List.mem_filter.mp hS with ⟨hSM, hcond⟩
        simp only [Gsub, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hSne : S ≠ [] := by intro hnil; rw [hnil] at hcond; rw [hLk.1] at hcond; exact absurd hcond.1 (by decide)
        have hS1 : 1 ≤ S.length := by cases S with | nil => exact absurd rfl hSne | cons _ _ => simp
        have hch : M.length ≤ choose M.length S.length := length_le_choose_interior hS1 (by omega)
        rw [lubellWeight_eq_mk hSM]
        show (1 : Int) * (M.length : Int) ≤ 1 * (choose M.length S.length : Int)
        omega
      have hsum_le : sumQ L_sub (fun S => lubellWeight M S) ≤ Q.ofNat L_sub.length * Q.mk' 1 M.length hMpos :=
        Q.le_congr (Q.eq_refl _) (sumQ_const L_sub (Q.mk' 1 M.length hMpos)) (sumQ_le_sumQ hterm)
      have hprod_le : Q.ofNat L_sub.length * Q.mk' 1 M.length hMpos ≤ 1 := by
        show ((L_sub.length : Int) * 1) * 1 ≤ 1 * ((1 * M.length : Nat) : Int)
        simp only [Nat.one_mul, Int.mul_one, Int.one_mul]; omega
      exact Q.le_trans hsum_le hprod_le
    -- Split via sumQ_perms_prefix_split, swap sums (π1, π2) -> (π2, π1), and apply hlub_sub_le
    have hlhs := Q.eq_trans (hfilt_eq (fun π => Q.ofNat (chainHits U G π)))
      (Q.eq_trans (sumQ_perms_prefix_split hU hMp (fun π => if isMaxHit U G π M then Q.ofNat (chainHits U G π) else 0))
        (sumQ_swap (perms M) (perms Urest) _))
    have hrhs := Q.eq_trans (hfilt_eq (fun _ => (1 : Q)))
      (Q.eq_trans (sumQ_perms_prefix_split hU hMp (fun π => if isMaxHit U G π M then (1 : Q) else 0))
        (sumQ_swap (perms M) (perms Urest) _))
    have hmul_rhs : (2 : Q) * sumQ (perms U) (fun π => if isMaxHit U G π M then (1 : Q) else 0) ≈
        sumQ (perms Urest) (fun π2 =>
          sumQ (perms M) (fun π1 => (2 : Q) * (if isMaxHit U G (π1 ++ π2) M then (1 : Q) else 0))) := by
      refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hrhs) ?_
      refine Q.eq_trans (Q.eq_symm (sumQ_mul_left _ _ _)) (sumQ_congr (fun π2 _ => ?_))
      exact Q.eq_symm (sumQ_mul_left _ _ _)
    refine Q.le_congr (Q.eq_symm hlhs) (Q.eq_symm hmul_rhs) (sumQ_le_sumQ (fun π2 hπ2 => ?_))
    by_cases hms : maxSuf π2 = true
    · have hL : sumQ (perms M) (fun π1 => if isMaxHit U G (π1 ++ π2) M then Q.ofNat (chainHits U G (π1 ++ π2)) else 0) ≈
          Q.ofNat (fact M.length) * (1 + lubell M Gsub) := by
        have h1 : sumQ (perms M) (fun π1 => if isMaxHit U G (π1 ++ π2) M then Q.ofNat (chainHits U G (π1 ++ π2)) else 0) ≈
            sumQ (perms M) (fun π1 => (1 : Q) + Q.ofNat (chainHits M Gsub π1)) := by
          refine sumQ_congr (fun π1 hπ1 => ?_)
          rw [hmax_split π1 hπ1 π2 hπ2, hms]; simp only [↓reduceIte]
          rw [hhits_split π1 hπ1 π2 hπ2 hms]
          exact Q.ofNat_add 1 _
        have h2 : sumQ (perms M) (fun π1 => (1 : Q) + Q.ofNat (chainHits M Gsub π1)) ≈
            Q.ofNat (fact M.length) + sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1)) := by
          refine Q.eq_trans (sumQ_add _ _ _) (Q.add_congr ?_ (Q.eq_refl _))
          exact Q.eq_trans (sumQ_const _ 1) (Q.eq_trans (Q.mul_one _) (by rw [length_perms]; exact Q.eq_refl _))
        have h3 : sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1)) ≈
            Q.ofNat (fact M.length) * lubell M Gsub := by
          have havg := lubell_eq_chain_avg (powerset_nodup_elem hU hMp) Gsub
          have hmul : Q.ofNat (fact M.length) * lubell M Gsub ≈
              Q.ofNat (fact M.length) * Q.divNat (sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1))) (fact M.length) (fact_pos _) :=
            Q.mul_congr (Q.eq_refl _) havg
          have hcan : Q.ofNat (fact M.length) * Q.divNat (sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1))) (fact M.length) (fact_pos _) ≈
              sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1)) := by
            let s := sumQ (perms M) (fun π1 => Q.ofNat (chainHits M Gsub π1))
            show ((fact M.length : Int) * s.num) * (s.den : Int) = s.num * ((1 * (s.den * fact M.length) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul]; ac_rfl
          exact Q.eq_symm (Q.eq_trans hmul hcan)
        have h4 : Q.ofNat (fact M.length) + Q.ofNat (fact M.length) * lubell M Gsub ≈
            Q.ofNat (fact M.length) * (1 + lubell M Gsub) :=
          Q.eq_trans (Q.add_congr (Q.eq_symm (Q.mul_one _)) (Q.eq_refl _)) (Q.eq_symm (Q.mul_add _ _ _))
        exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.add_congr (Q.eq_refl _) h3) h4))
      have hR : sumQ (perms M) (fun π1 => (2 : Q) * (if isMaxHit U G (π1 ++ π2) M then (1 : Q) else 0)) ≈
          Q.ofNat (fact M.length) * 2 := by
        have h1 : sumQ (perms M) (fun π1 => (2 : Q) * (if isMaxHit U G (π1 ++ π2) M then (1 : Q) else 0)) ≈
            sumQ (perms M) (fun _ => (2 : Q)) := by
          refine sumQ_congr (fun π1 hπ1 => ?_)
          rw [hmax_split π1 hπ1 π2 hπ2, hms]; simp only [↓reduceIte]; exact Q.mul_one _
        exact Q.eq_trans h1 (Q.eq_trans (sumQ_const _ _) (by rw [length_perms]; exact Q.eq_refl _))
      have h12 : (1 : Q) + lubell M Gsub ≤ 2 := by
        have hadd := Q.add_le_add_left (1 : Q) hlub_sub_le
        have h11 : (1 : Q) + 1 ≈ 2 := by decide
        exact Q.le_congr (Q.eq_refl _) h11 hadd
      exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR) (Q.mul_le_mul_of_nonneg_left (Q.ofNat_nonneg _) h12)
    · have hmsf : maxSuf π2 = false := Bool.eq_false_iff.mpr hms
      have hL : sumQ (perms M) (fun π1 => if isMaxHit U G (π1 ++ π2) M then Q.ofNat (chainHits U G (π1 ++ π2)) else 0) ≈ 0 :=
        Q.eq_trans (sumQ_congr (fun π1 hπ1 => by rw [hmax_split π1 hπ1 π2 hπ2, hmsf]; exact Q.eq_refl 0)) (sumQ_zero _)
      have hR : sumQ (perms M) (fun π1 => (2 : Q) * (if isMaxHit U G (π1 ++ π2) M then (1 : Q) else 0)) ≈ 0 :=
        Q.eq_trans (sumQ_congr (fun π1 hπ1 => by rw [hmax_split π1 hπ1 π2 hπ2, hmsf]; exact Q.mul_zero _)) (sumQ_zero _)
      exact Q.le_congr (Q.eq_symm hL) (Q.eq_symm hR) (Q.le_refl 0)
  -- Restrict perms U sums in hperM to Cge (since isMaxHit π M = true for M ∈ Gge implies π ∈ Cge)
  have hrestrict : ∀ M, M ∈ Gge → ∀ (g : List Nat → Q),
      sumQ Cge (fun π => if isMaxHit U G π M then g π else 0) ≈
      sumQ (perms U) (fun π => if isMaxHit U G π M then g π else 0) := by
    intro M hM g
    have h1 := sumQ_filter_eq_if (perms U) (fun π => Gge.any (fun S => onChain π S))
      (fun π => if isMaxHit U G π M then g π else 0)
    refine Q.eq_trans h1 (sumQ_congr (fun π hπ => ?_))
    by_cases hcond : Gge.any (fun S => onChain π S) = true
    · simp [hcond]; exact Q.eq_refl _
    · have hmfalse : isMaxHit U G π M = false := by
        cases hm : isMaxHit U G π M with
        | false => rfl
        | true =>
          have hmem := hmem_Cge_of_max π hπ M hM hm
          exact absurd (List.mem_filter.mp hmem).2 hcond
      simp [hcond, hmfalse]; exact Q.eq_refl 0
  have hL_eq : sumQ Cge (fun π => Q.ofNat (chainHits U G π)) ≈
      sumQ Gge (fun M => sumQ (perms U) (fun π => if isMaxHit U G π M then Q.ofNat (chainHits U G π) else 0)) := by
    refine Q.eq_trans (sumQ_congr (fun π hπ => hdecomp_Cge π hπ _)) ?_
    exact Q.eq_trans (sumQ_swap Cge Gge _) (sumQ_congr (fun M hM => hrestrict M hM _))
  have hR_eq : (2 : Q) * Q.ofNat Cge.length ≈
      (2 : Q) * sumQ Gge (fun M => sumQ (perms U) (fun π => if isMaxHit U G π M then (1 : Q) else 0)) := by
    have hC1 : Q.ofNat Cge.length ≈ sumQ Cge (fun _ => (1 : Q)) :=
      Q.eq_symm (Q.eq_trans (sumQ_const Cge 1) (Q.mul_one _))
    have hC2 : sumQ Cge (fun _ => (1 : Q)) ≈
        sumQ Gge (fun M => sumQ (perms U) (fun π => if isMaxHit U G π M then (1 : Q) else 0)) :=
      Q.eq_trans (sumQ_congr (fun π hπ => hdecomp_Cge π hπ 1))
        (Q.eq_trans (sumQ_swap Cge Gge _) (sumQ_congr (fun M hM => hrestrict M hM (fun _ => 1))))
    exact Q.mul_congr (Q.eq_refl 2) (Q.eq_trans hC1 hC2)
  exact Q.le_congr (Q.eq_symm hL_eq) (Q.eq_symm (Q.eq_trans hR_eq (Q.eq_symm (sumQ_mul_left _ _ _))))
    (sumQ_le_sumQ hperM)

end AllLayerDk
