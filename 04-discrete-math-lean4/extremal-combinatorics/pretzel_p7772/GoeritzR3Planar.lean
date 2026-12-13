-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import GoeritzFinalWeld

/-!
# Unconditional Proof of `r3_valid_implies_planar` (`GoeritzR3Planar.lean`)

Zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`, zero-`native_decide` proof that
every valid oriented Reidemeister III move `D_X ↔ D_Y` (`D_X.Valid ∧ D_Y.Valid ∧ IsR3Triangle ...`)
satisfies `isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true`.

## Proof Architecture
1. **Section 1 (`PermCycles` Extensions):** `cycCount_le_length`, `cycCount_eq_length_imp_id`,
   `cycCount_eq_pred_imp_transposition`, `cycCount_split_closed`, `cycCount_induce_0`, constructive
   induced return map `inducedReturn`, and component-count upper bound / separation lemma
   (`numComps_le_cycCount`, `numComps_eq_cycCount_sep`).
2. **Section 2 (Ribbon-Graph Euler Inequality):** Pure permutation induction (`euler_foldSwap`)
   using `cycCount_swapOut_diff` and `cycCount_swapOut_same` from `GoeritzFinalWeld.lean`,
   establishing `V + F ≤ E + 2 * C` with zero graph library.
3. **Section 3 (Canonical Non-Planar Tangle & `48 × 15` Kernel-Decided Theorem):**
   Canonical 3-crossing tangle on labels `0..8`, single-step relabeling transport via injectivity
   of `dec`, and a fast `<0.1s` `decide` lemma over all 48 non-planar tuples × 15 transpositions
   on `Fin 6`.
4. **Section 4 (Exterior Tangle `G_ext`, Port Return Map `P_rest`, and `faceCount` Split):**
   Constructs `L_ext = allHalfEdges rest ++ P_6`, `σ_ext`, `f_ext`, `comp_final`, proves
   `faceCount D_X = F_int + cyc(pX ∘ P_rest)`, `faceCount D_Y = F_int + cyc(pY ∘ P_rest)`,
   `C_ext ≤ 3`, and `C_ext ≤ cyc(P_rest)`.
5. **Section 5 (1-Component Contradiction & Main Theorem `r3_valid_implies_planar`):**
   Combines Euler's inequality with the `48 × 15` theorem to force `C_ext = 3 = cyc(P_rest)` and
   an isolated self-paired 2-cycle `{tIn, tOut}` / `{mIn, mOut}` / `{bIn, bOut}`, contradicting
   1-component connectivity (`traceComponentLen`).
-/

namespace OP1GoeritzR3Planar

open OP1Unknotting
open OP1Goeritz
open OP1GoeritzMoves
open OP1GoeritzFinalWeld

/-- Constructive (choice-free) case split using `Decidable`. -/
local macro "dby_cases " h:ident " : " p:term : tactic =>
  `(tactic| refine dite ($p) (fun $h => ?_) (fun $h => ?_))

/-- Choice-free reflexive `BEq` lemma (avoids `ReflBEq` / `LawfulEqOrd` Choice injection on `Nat`). -/
theorem beq_refl_pure {α : Type} [BEq α] [LawfulBEq α] (x : α) : (x == x) = true :=
  beq_iff_eq.mpr rfl

/-! ## Section 1: Pure Permutation Cycle-Count & Component-Count Utilities -/

section PermExt

set_option linter.unusedSectionVars false

variable {α : Type} [BEq α] [LawfulBEq α]

theorem noDupList_filter (p : α → Bool) : ∀ (L : List α), NoDupList L → NoDupList (L.filter p)
  | [], _ => True.intro
  | x :: xs, ⟨hnot, hnd⟩ => by
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ite_false]
      exact noDupList_filter p xs hnd
    · simp only [ite_true]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, noDupList_filter p xs hnd⟩

theorem listPerm_append_left {A₁ A₂ : List α} (B : List α) (hp : ListPerm A₁ A₂) :
    ListPerm (A₁ ++ B) (A₂ ++ B) := by
  induction hp with
  | nil => exact ListPerm.refl _
  | cons x _ ih => exact ListPerm.cons x ih
  | swap x y l => exact ListPerm.swap x y (l ++ B)
  | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2

theorem listPerm_append_right (A : List α) {B₁ B₂ : List α} (hp : ListPerm B₁ B₂) :
    ListPerm (A ++ B₁) (A ++ B₂) := by
  induction A with
  | nil => exact hp
  | cons x xs ih => exact ListPerm.cons x ih

theorem filter_congr_on {p q : α → Bool} : ∀ (L : List α),
    (∀ x ∈ L, p x = q x) → L.filter p = L.filter q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..)]
    cases q x <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact filter_congr_on xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    · exact congrArg (x :: ·) (filter_congr_on xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Every bijection on `L` has at most `L.length` cycles. -/
theorem cycCount_le_length {f : α → α} : ∀ (n : Nat) (L : List α),
    L.length ≤ n → IsBijOn f L → cycCount f L ≤ L.length
  | 0, [], _, _ => Nat.le_refl 0
  | 0, _ :: _, hlen, _ => False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, [], _, _ => Nat.le_refl 0
  | n + 1, a :: rest, hlen, hBij => by
    have ⟨hRBij, hPeel⟩ := cycCount_peel_orbit hBij (List.mem_cons_self ..)
    let orb := orbitList f a ((a :: rest).length + 1) a [a]
    let R := (a :: rest).filter (fun x => !orb.contains x)
    have hOrb := orbitList_mem_iff_reach hBij (by omega : (a :: rest).length ≤ (a :: rest).length + 1)
      (List.mem_cons_self ..)
    have hSubRest : ∀ x ∈ R, x ∈ rest := by
      intro x hx
      have ⟨hm, hnot⟩ := List.mem_filter.mp hx
      simp only [Bool.not_eq_true'] at hnot
      rcases List.mem_cons.mp hm with rfl | hr
      · rw [List.contains_iff_mem.mpr ((hOrb x).mpr (orbitReach_refl f x))] at hnot; cases hnot
      · exact hr
    have hRLen : R.length ≤ rest.length := nodup_length_le R rest hRBij.1 hBij.1.2 hSubRest
    have hih := cycCount_le_length n R (by simp only [List.length_cons] at hlen; omega) hRBij
    dsimp only [R, orb] at hPeel hRLen hih
    simp only [List.length_cons]
    omega

/-- If `cycCount f L = L.length`, then `f` fixes every element of `L`. -/
theorem cycCount_eq_length_imp_id {f : α → α} {L : List α} (hBij : IsBijOn f L)
    (hEq : cycCount f L = L.length) : ∀ x ∈ L, f x = x := by
  intro x hx
  cases hfx : (f x == x)
  · have hfxNe : f x ≠ x := fun h => by rw [h, beq_refl_pure] at hfx; cases hfx
    have ⟨hRBij, hPeel⟩ := cycCount_peel_orbit hBij hx
    let orb := orbitList f x (L.length + 1) x [x]
    let R := L.filter (fun y => !orb.contains y)
    have hOrb := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hx
    have hfxMem : f x ∈ L := hBij.2.1 x hx
    have hfxEr : f x ∈ eraseOne x L := eraseOne_mem_of_ne x (f x) L hfxMem hfxNe
    have hSub : ∀ y ∈ R, y ∈ eraseOne (f x) (eraseOne x L) := by
      intro y hy
      have ⟨hyL, hnot⟩ := List.mem_filter.mp hy
      simp only [Bool.not_eq_true'] at hnot
      have hyNeX : y ≠ x := fun h => by
        subst h; rw [List.contains_iff_mem.mpr ((hOrb y).mpr (orbitReach_refl f y))] at hnot; cases hnot
      have hyNeFX : y ≠ f x := fun h => by
        subst h; rw [List.contains_iff_mem.mpr ((hOrb (f x)).mpr ⟨1, rfl⟩)] at hnot; cases hnot
      exact eraseOne_mem_of_ne (f x) y (eraseOne x L) (eraseOne_mem_of_ne x y L hyL hyNeX) hyNeFX
    have hnd2 : NoDupList (eraseOne (f x) (eraseOne x L)) :=
      eraseOne_nodup (f x) _ (eraseOne_nodup x L hBij.1)
    have hLe := nodup_length_le R _ hRBij.1 hnd2 hSub
    have hL1 := eraseOne_length x L hx
    have hL2 := eraseOne_length (f x) (eraseOne x L) hfxEr
    have hCycLe := cycCount_le_length R.length R (Nat.le_refl _) hRBij
    dsimp only [R, orb] at hPeel hLe hCycLe
    exact False.elim (by omega)
  · exact eq_of_beq hfx

/-- Constructive search for a non-fixed point of `f` in `L`. -/
def findNonFix (f : α → α) : List α → Option α
  | [] => none
  | x :: xs => if f x == x then findNonFix f xs else some x

theorem findNonFix_none {f : α → α} : ∀ (L : List α), findNonFix f L = none → ∀ x ∈ L, f x = x
  | [], _, _, hx => by cases hx
  | x :: xs, h, y, hy => by
    unfold findNonFix at h
    cases hfx : (f x == x)
    · rw [hfx] at h; cases h
    · rw [hfx] at h; simp only [ite_true] at h
      rcases List.mem_cons.mp hy with rfl | hr
      · exact eq_of_beq hfx
      · exact findNonFix_none xs h y hr

theorem findNonFix_some {f : α → α} : ∀ (L : List α) (a : α),
    findNonFix f L = some a → a ∈ L ∧ f a ≠ a
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findNonFix at h
    cases hfx : (f x == x)
    · rw [hfx] at h; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      refine ⟨List.mem_cons_self .., fun heq => by rw [heq, beq_refl_pure] at hfx; cases hfx⟩
    · rw [hfx] at h; simp only [ite_true] at h
      have ⟨hm, hne⟩ := findNonFix_some xs a h
      exact ⟨List.mem_cons_of_mem x hm, hne⟩

/-- If `cycCount f L + 1 = L.length`, then `f` is a single transposition `(a b)` on `L`! -/
theorem cycCount_eq_pred_imp_transposition {f : α → α} {L : List α} (hBij : IsBijOn f L)
    (hEq : cycCount f L + 1 = L.length) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧
      ∀ x ∈ L, f x = if x == a then b else if x == b then a else x := by
  cases hf : findNonFix f L with
  | none =>
    have hId := findNonFix_none L hf
    have hAll : cycCount f L = L.length := by
      have aux : ∀ (xs : List α), NoDupList xs → (∀ x ∈ xs, f x = x) → cycCount f xs = xs.length := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x rest ih =>
          rintro ⟨hnot, hnd⟩ hid
          have hBijX : IsBijOn f (x :: rest) :=
            ⟨⟨hnot, hnd⟩, fun y hy => by rw [hid y hy]; exact hy,
              fun y hy z hz h => by rw [hid y hy, hid z hz] at h; exact h⟩
          have ⟨_, hPeel⟩ := cycCount_peel_orbit hBijX (List.mem_cons_self ..)
          have hOrbX := orbitList_mem_iff_reach hBijX
            (by omega : (x :: rest).length ≤ (x :: rest).length + 1) (List.mem_cons_self ..)
          have hFilt : (x :: rest).filter (fun y => !(orbitList f x ((x :: rest).length + 1) x [x]).contains y) = rest := by
            simp only [List.filter_cons]
            rw [List.contains_iff_mem.mpr ((hOrbX x).mpr (orbitReach_refl f x))]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have hKeep : ∀ y ∈ rest, (!(orbitList f x ((x :: rest).length + 1) x [x]).contains y) = true := by
              intro y hy
              cases hc : (orbitList f x ((x :: rest).length + 1) x [x]).contains y
              · rfl
              · rcases (hOrbX y).mp (List.contains_iff_mem.mp hc) with ⟨k, hk⟩
                have hIter : ∀ m, iter f m x = x := by
                  intro m; induction m with
                  | zero => rfl
                  | succ m' ihm => rw [iter_succ_right, ihm, hid x (List.mem_cons_self ..)]
                rw [hIter k] at hk; exact False.elim (hnot (hk ▸ hy))
            have hAllTrue : ∀ (ys : List α) (p : α → Bool), (∀ y ∈ ys, p y = true) → ys.filter p = ys := by
              intro ys p hp; induction ys with
              | nil => rfl
              | cons u us ihu =>
                simp only [List.filter_cons, hp u (List.mem_cons_self ..), ite_true]
                exact congrArg (u :: ·) (ihu (fun w hw => hp w (List.mem_cons_of_mem u hw)))
            exact hAllTrue rest _ hKeep
          rw [hFilt] at hPeel
          rw [hPeel, ih hnd (fun y hy => hid y (List.mem_cons_of_mem x hy)), List.length_cons]
          omega
      exact aux L hBij.1 hId
    exact False.elim (by omega)
  | some a =>
    have ⟨ha, hfaNe⟩ := findNonFix_some L a hf
    let b := f a
    have hb : b ∈ L := hBij.2.1 a ha
    have hab : a ≠ b := fun h => hfaNe h.symm
    have ⟨hRBij, hPeel⟩ := cycCount_peel_orbit hBij ha
    let orb := orbitList f a (L.length + 1) a [a]
    let R := L.filter (fun y => !orb.contains y)
    have hOrb := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) ha
    have hfb : f b = a := by
      cases hfba : (f b == a)
      · have hfbaNe : f b ≠ a := fun h => by rw [h, beq_refl_pure] at hfba; cases hfba
        have hfbNeB : f b ≠ b := fun h => hab (hBij.2.2 b hb a ha h).symm
        have hfbMem : f b ∈ L := hBij.2.1 b hb
        have hbEr : b ∈ eraseOne a L := eraseOne_mem_of_ne a b L hb hab.symm
        have hfbEr : f b ∈ eraseOne b (eraseOne a L) :=
          eraseOne_mem_of_ne b (f b) (eraseOne a L) (eraseOne_mem_of_ne a (f b) L hfbMem hfbaNe) hfbNeB
        have hSub : ∀ y ∈ R, y ∈ eraseOne (f b) (eraseOne b (eraseOne a L)) := by
          intro y hy
          have ⟨hyL, hnot⟩ := List.mem_filter.mp hy
          simp only [Bool.not_eq_true'] at hnot
          have h1 : y ≠ a := fun h => by
            subst h; rw [List.contains_iff_mem.mpr ((hOrb y).mpr (orbitReach_refl f y))] at hnot; cases hnot
          have h2 : y ≠ b := fun h => by
            subst h; rw [List.contains_iff_mem.mpr ((hOrb b).mpr ⟨1, rfl⟩)] at hnot; cases hnot
          have h3 : y ≠ f b := fun h => by
            subst h; rw [List.contains_iff_mem.mpr ((hOrb (f b)).mpr ⟨2, rfl⟩)] at hnot; cases hnot
          exact eraseOne_mem_of_ne (f b) y _ (eraseOne_mem_of_ne b y _ (eraseOne_mem_of_ne a y L hyL h1) h2) h3
        have hnd3 : NoDupList (eraseOne (f b) (eraseOne b (eraseOne a L))) :=
          eraseOne_nodup (f b) _ (eraseOne_nodup b _ (eraseOne_nodup a L hBij.1))
        have hLe := nodup_length_le R _ hRBij.1 hnd3 hSub
        have hL1 := eraseOne_length a L ha
        have hL2 := eraseOne_length b (eraseOne a L) hbEr
        have hL3 := eraseOne_length (f b) (eraseOne b (eraseOne a L)) hfbEr
        have hCycLe := cycCount_le_length R.length R (Nat.le_refl _) hRBij
        dsimp only [R, orb] at hPeel hLe hCycLe
        exact False.elim (by omega)
      · exact eq_of_beq hfba
    have hOrb2 : ∀ y, OrbitReach f a y ↔ y = a ∨ y = b := by
      intro y; constructor
      · rintro ⟨k, rfl⟩
        have aux : ∀ m, iter f m a = a ∨ iter f m a = b := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m' ihm =>
            rw [iter_succ_right]
            rcases ihm with h1 | h2
            · rw [h1]; exact Or.inr rfl
            · rw [h2, hfb]; exact Or.inl rfl
        exact aux k
      · rintro (rfl | rfl)
        · exact orbitReach_refl f _
        · exact ⟨1, rfl⟩
    have hbEr : b ∈ eraseOne a L := eraseOne_mem_of_ne a b L hb hab.symm
    have hSubR : ∀ y ∈ eraseOne b (eraseOne a L), y ∈ R := by
      intro y hy
      have hy1 : y ∈ eraseOne a L := eraseOne_sub b _ y hy
      have hyL : y ∈ L := eraseOne_sub a L y hy1
      have auxNotMem : ∀ (z : α) (xs : List α), NoDupList xs → z ∉ eraseOne z xs := by
        intro z xs; induction xs with
        | nil => intro _ hm; cases hm
        | cons u us ihu =>
          rintro ⟨hnu, hndu⟩ hm
          unfold eraseOne at hm
          cases huz : (u == z)
          · rw [huz] at hm; simp only [Bool.false_eq_true, ite_false] at hm
            rcases List.mem_cons.mp hm with rfl | hr
            · rw [beq_refl_pure] at huz; cases huz
            · exact ihu hndu hr
          · rw [huz] at hm; simp only [ite_true] at hm
            rw [eq_of_beq huz] at hnu; exact hnu hm
      have hyNeA : y ≠ a := fun h => auxNotMem a L hBij.1 (h ▸ hy1)
      have hyNeB : y ≠ b := fun h => auxNotMem b (eraseOne a L) (eraseOne_nodup a L hBij.1) (h ▸ hy)
      apply List.mem_filter.mpr
      refine ⟨hyL, ?_⟩
      cases hc : orb.contains y
      · rfl
      · rcases (hOrb2 y).mp ((hOrb y).mp (List.contains_iff_mem.mp hc)) with rfl | rfl
        · exact False.elim (hyNeA rfl)
        · exact False.elim (hyNeB rfl)
    have hSubBack : ∀ y ∈ R, y ∈ eraseOne b (eraseOne a L) := by
      intro y hy
      have ⟨hyL, hnot⟩ := List.mem_filter.mp hy
      simp only [Bool.not_eq_true'] at hnot
      have hyNeA : y ≠ a := fun h => by
        subst h; rw [List.contains_iff_mem.mpr ((hOrb y).mpr (orbitReach_refl f y))] at hnot; cases hnot
      have hyNeB : y ≠ b := fun h => by
        subst h; rw [List.contains_iff_mem.mpr ((hOrb b).mpr ⟨1, rfl⟩)] at hnot; cases hnot
      exact eraseOne_mem_of_ne b y _ (eraseOne_mem_of_ne a y L hyL hyNeA) hyNeB
    have hnd2 : NoDupList (eraseOne b (eraseOne a L)) :=
      eraseOne_nodup b _ (eraseOne_nodup a L hBij.1)
    have hLenGe := nodup_length_le _ R hnd2 hRBij.1 hSubR
    have hLenLe := nodup_length_le R _ hRBij.1 hnd2 hSubBack
    have hL1 := eraseOne_length a L ha
    have hL2 := eraseOne_length b (eraseOne a L) hbEr
    have hCycR : cycCount f R = R.length := by
      dsimp only [R, orb] at hPeel hLenGe hLenLe ⊢; omega
    have hIdR := cycCount_eq_length_imp_id hRBij hCycR
    refine ⟨a, ha, b, hb, hab, fun x hx => ?_⟩
    cases hxa : (x == a)
    · cases hxb : (x == b)
      · simp only [Bool.false_eq_true, ite_false]
        have hxR : x ∈ R := by
          apply List.mem_filter.mpr; refine ⟨hx, ?_⟩
          cases hc : orb.contains x
          · rfl
          · rcases (hOrb2 x).mp ((hOrb x).mp (List.contains_iff_mem.mp hc)) with rfl | rfl
            · rw [beq_refl_pure] at hxa; cases hxa
            · rw [beq_refl_pure] at hxb; cases hxb
        exact hIdR x hxR
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [eq_of_beq hxb]; exact hfb
    · simp only [ite_true]; rw [eq_of_beq hxa]

/-- Splitting `cycCount` across a `f`-invariant Boolean predicate `p`. -/
theorem cycCount_split_closed {f : α → α} {L : List α} (hBij : IsBijOn f L)
    (p : α → Bool) (hInv : ∀ x ∈ L, p (f x) = p x) :
    IsBijOn f (L.filter p) ∧ IsBijOn f (L.filter (fun x => !p x)) ∧
    cycCount f L = cycCount f (L.filter p) + cycCount f (L.filter (fun x => !p x)) := by
  let A := L.filter p
  let B := L.filter (fun x => !p x)
  have hInvIter : ∀ k x, x ∈ L → p (iter f k x) = p x := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
      intro x hx
      rw [iter_succ_right, hInv _ (iter_mem hBij k' hx), ih x hx]
  have hABij : IsBijOn f A := by
    refine ⟨noDupList_filter p L hBij.1, ?_, fun x hx y hy hEq =>
      hBij.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hEq⟩
    intro x hx
    have ⟨hxL, hpx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hBij.2.1 x hxL, (hInv x hxL).trans hpx⟩
  have hBBij : IsBijOn f B := by
    refine ⟨noDupList_filter _ L hBij.1, ?_, fun x hx y hy hEq =>
      hBij.2.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hEq⟩
    intro x hx
    have ⟨hxL, hpx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hBij.2.1 x hxL, by rw [hInv x hxL]; exact hpx⟩
  refine ⟨hABij, hBBij, ?_⟩
  have hPerm : ListPerm L (A ++ B) := listPerm_filter_split p L
  have hFuelL : L.length ≤ L.length + 1 := Nat.le_succ _
  have hALe : A.length ≤ L.length := nodup_length_le A L hABij.1 hBij.1 (fun x hx => (List.mem_filter.mp hx).1)
  have hBLe : B.length ≤ L.length := nodup_length_le B L hBBij.1 hBij.1 (fun x hx => (List.mem_filter.mp hx).1)
  have hDisj : ∀ b ∈ B, ∀ a ∈ A, ¬ OrbitReach f b a := by
    intro b hb a ha ⟨k, hk⟩
    have ⟨hbL, hpb⟩ := List.mem_filter.mp hb
    have ⟨_, hpa⟩ := List.mem_filter.mp ha
    have hEq := hInvIter k b hbL
    rw [hk, hpa] at hEq
    simp only [Bool.not_eq_true'] at hpb
    rw [hpb] at hEq; cases hEq
  have hWalk : ∀ (xs vis : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ vis, y ∈ A) →
      cycCountAux f (L.length + 1) (xs ++ B) vis cnt =
        cycCountAux f (L.length + 1) xs vis cnt + cycCountAux f (L.length + 1) B [] 0 := by
    intro xs; induction xs with
    | nil =>
      intro vis cnt _ hvis
      rw [List.nil_append]
      have h0 : cycCountAux f (L.length + 1) B ([] ++ vis) cnt = cycCountAux f (L.length + 1) B [] cnt :=
        cycCountAux_vis_disj hBij hFuelL B [] vis cnt (fun b hb => (List.mem_filter.mp hb).1)
          (fun b hb y hy => hDisj b hb y (hvis y hy))
      rw [List.nil_append] at h0
      rw [h0]
      have hAdd := cycCountAux_add f (L.length + 1) B [] 0 cnt
      rw [Nat.zero_add] at hAdd
      rw [hAdd]; exact Nat.add_comm _ _
    | cons x rest ih =>
      intro vis cnt hsub hvis
      rw [List.cons_append]
      change (if vis.contains x then cycCountAux f (L.length + 1) (rest ++ B) vis cnt
              else cycCountAux f (L.length + 1) (rest ++ B) (orbitList f x (L.length + 1) x [x] ++ vis) (cnt + 1)) =
             (if vis.contains x then cycCountAux f (L.length + 1) rest vis cnt
              else cycCountAux f (L.length + 1) rest (orbitList f x (L.length + 1) x [x] ++ vis) (cnt + 1)) +
             cycCountAux f (L.length + 1) B [] 0
      have hxA : x ∈ A := hsub x (List.mem_cons_self ..)
      have hxL : x ∈ L := (List.mem_filter.mp hxA).1
      have hsub' : ∀ y ∈ rest, y ∈ A := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      cases vis.contains x
      · simp only [Bool.false_eq_true, ite_false]
        apply ih _ (cnt + 1) hsub'
        intro y hy
        rcases List.mem_append.mp hy with h1 | h2
        · rcases (orbitList_mem_iff_reach hBij hFuelL hxL y).mp h1 with ⟨k, rfl⟩
          exact iter_mem hABij k hxA
        · exact hvis y h2
      · simp only [ite_true]
        exact ih vis cnt hsub' hvis
  calc cycCount f L
      = cycCountAux f (L.length + 1) (A ++ B) [] 0 :=
          cycCountAux_perm hBij hFuelL hPerm [] 0 (fun _ h => h)
    _ = cycCountAux f (L.length + 1) A [] 0 + cycCountAux f (L.length + 1) B [] 0 :=
          hWalk A [] 0 (fun _ h => h) (fun _ h => by cases h)
    _ = cycCount f A + cycCount f B := by
          unfold cycCount
          rw [cycCountAux_fuel_eq hABij (by omega : A.length ≤ L.length + 1) (Nat.le_succ A.length) A [] 0 (fun _ h => h),
              cycCountAux_fuel_eq hBBij (by omega : B.length ≤ L.length + 1) (Nat.le_succ B.length) B [] 0 (fun _ h => h)]

/-- Induced return-map cycle-count theorem (0 deleted pure cycles):
    every element of `L` is `f`-reachable from `A = L.filter p`, and `fA` matches `f`-reachability on `A`. -/
theorem cycCount_induce_0 {f fA : α → α} {L : List α} (p : α → Bool)
    (hBij : IsBijOn f L) (hBijA : IsBijOn fA (L.filter p))
    (hCover : ∀ x ∈ L, ∃ a ∈ L.filter p, OrbitReach f a x)
    (hOrbEq : ∀ a₁ ∈ L.filter p, ∀ a₂ ∈ L.filter p, OrbitReach f a₁ a₂ ↔ OrbitReach fA a₁ a₂) :
    cycCount f L = cycCount fA (L.filter p) := by
  let A := L.filter p
  let B := L.filter (fun x => !p x)
  have hPerm : ListPerm L (A ++ B) := listPerm_filter_split p L
  have hAMem : ∀ x ∈ A, x ∈ L := fun x hx => (List.mem_filter.mp hx).1
  have hDropB : ∀ (xs visF : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ L) →
      (∀ u ∈ visF, ∀ v, OrbitReach f u v → v ∈ visF) →
      (∀ b ∈ B, b ∈ visF ∨ ∃ x ∈ xs, OrbitReach f x b) →
      cycCountAux f (L.length + 1) (xs ++ B) visF cnt = cycCountAux f (L.length + 1) xs visF cnt := by
    intro xs; induction xs with
    | nil =>
      intro visF cnt _ _ hcov
      rw [List.nil_append]
      exact cycCountAux_all_vis f (L.length + 1) B visF cnt (fun b hb => by
        rcases hcov b hb with hv | ⟨x, hx, _⟩; exact hv; cases hx)
    | cons x rest ih =>
      intro visF cnt hsub hcl hcov
      rw [List.cons_append]
      change (if visF.contains x then cycCountAux f (L.length + 1) (rest ++ B) visF cnt else _) =
        (if visF.contains x then cycCountAux f (L.length + 1) rest visF cnt else _)
      have hxL : x ∈ L := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ y ∈ rest, y ∈ L := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      cases hvx : visF.contains x
      · simp only [Bool.false_eq_true, ite_false]
        have hOrbX := orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hxL
        apply ih (orbitList f x (L.length + 1) x [x] ++ visF) (cnt + 1) hsub'
        · intro u hu v huv
          rcases List.mem_append.mp hu with h1 | h2
          · exact List.mem_append_left _ ((hOrbX v).mpr (orbitReach_trans ((hOrbX u).mp h1) huv))
          · exact List.mem_append_right _ (hcl u h2 v huv)
        · intro b hb
          rcases hcov b hb with hv | ⟨y, hy, hry⟩
          · exact Or.inl (List.mem_append_right _ hv)
          · rcases List.mem_cons.mp hy with rfl | hyr
            · exact Or.inl (List.mem_append_left _ ((hOrbX b).mpr hry))
            · exact Or.inr ⟨y, hyr, hry⟩
      · simp only [ite_true]
        apply ih visF cnt hsub' hcl
        intro b hb
        rcases hcov b hb with hv | ⟨y, hy, hry⟩
        · exact Or.inl hv
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact Or.inl (hcl y (List.contains_iff_mem.mp hvx) b hry)
          · exact Or.inr ⟨y, hyr, hry⟩
  have hMatchA : ∀ (xs visF visA : List α) (cnt : Nat),
      (∀ x ∈ xs, x ∈ A) →
      (∀ a ∈ A, a ∈ visF ↔ a ∈ visA) →
      cycCountAux f (L.length + 1) xs visF cnt = cycCountAux fA (A.length + 1) xs visA cnt := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _; rfl
    | cons x rest ih =>
      intro visF visA cnt hsub heq
      unfold cycCountAux
      have hxA : x ∈ A := hsub x (List.mem_cons_self ..)
      have hxL : x ∈ L := hAMem x hxA
      have hcon : visF.contains x = visA.contains x := by
        cases h1 : visF.contains x <;> cases h2 : visA.contains x
        · rfl
        · rw [List.contains_iff_mem.mpr ((heq x hxA).mpr (List.contains_iff_mem.mp h2))] at h1; cases h1
        · rw [List.contains_iff_mem.mpr ((heq x hxA).mp (List.contains_iff_mem.mp h1))] at h2; cases h2
        · rfl
      rw [hcon]
      have hsub' : ∀ y ∈ rest, y ∈ A := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      cases visA.contains x
      · simp only [Bool.false_eq_true, ite_false]
        apply ih _ _ (cnt + 1) hsub'
        intro a ha
        simp only [List.mem_append, heq a ha,
          orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hxL a,
          orbitList_mem_iff_reach hBijA (by omega : A.length ≤ A.length + 1) hxA a,
          hOrbEq x hxA a ha]
      · simp only [ite_true]
        exact ih visF visA cnt hsub' heq
  calc cycCount f L
      = cycCountAux f (L.length + 1) (A ++ B) [] 0 :=
          cycCountAux_perm hBij (by omega : L.length ≤ L.length + 1) hPerm [] 0 (fun _ h => h)
    _ = cycCountAux f (L.length + 1) A [] 0 :=
          hDropB A [] 0 hAMem (fun _ h => by cases h) (fun b hb => Or.inr (hCover b (List.mem_filter.mp hb).1))
    _ = cycCount fA A :=
          hMatchA A [] [] 0 (fun _ h => h) (fun _ _ => Iff.rfl)

/-- Constructive first-hit-time of predicate `inP` starting from `cur` under `f`. -/
def firstHitTime (f : α → α) (inP : α → Bool) : Nat → α → Nat
  | 0, _ => 0
  | fuel + 1, cur =>
    if inP cur then 0
    else 1 + firstHitTime f inP fuel (f cur)

theorem firstHitTime_spec (f : α → α) (inP : α → Bool) :
    ∀ (fuel : Nat) (cur : α) (m : Nat), m < fuel → inP (iter f m cur) = true →
      let t := firstHitTime f inP fuel cur
      t ≤ m ∧ inP (iter f t cur) = true ∧ (∀ j, j < t → inP (iter f j cur) = false)
  | 0, _, m, hm, _ => False.elim (by omega)
  | fuel + 1, cur, m, hm, hhit => by
    unfold firstHitTime
    cases h0 : inP cur
    · simp only [Bool.false_eq_true, ite_false]
      cases m with
      | zero => change inP cur = true at hhit; rw [h0] at hhit; cases hhit
      | succ m' =>
        have ⟨hle, htrue, hmin⟩ := firstHitTime_spec f inP fuel (f cur) m' (by omega) hhit
        refine ⟨by omega, by rw [Nat.add_comm]; exact htrue, fun j hj => ?_⟩
        cases j with
        | zero => exact h0
        | succ j' => exact hmin j' (by omega)
    · simp only [ite_true]
      exact ⟨Nat.zero_le m, h0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩

/-- Constructive first-return time `≥ 1` to predicate `inP` starting from `a`. -/
def inducedTime (f : α → α) (inP : α → Bool) (fuel : Nat) (a : α) : Nat :=
  1 + firstHitTime f inP fuel (f a)

/-- Constructive induced return map on `{a ∈ L | inP a = true}`. -/
def inducedReturn (f : α → α) (inP : α → Bool) (fuel : Nat) (a : α) : α :=
  iter f (inducedTime f inP fuel a) a

theorem inducedReturn_spec {f : α → α} {L : List α} (hBij : IsBijOn f L) (inP : α → Bool)
    {a : α} (ha : a ∈ L) (hpa : inP a = true) :
    let k := inducedTime f inP (L.length + 1) a
    1 ≤ k ∧ k ≤ L.length ∧
    inducedReturn f inP (L.length + 1) a ∈ L.filter inP ∧
    (∀ j, 1 ≤ j → j < k → inP (iter f j a) = false) := by
  rcases bij_has_period hBij ha with ⟨p, hp1, hple, hper⟩
  have hhit : inP (iter f (p - 1) (f a)) = true := by
    have heq : iter f (p - 1) (f a) = iter f p a := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
      rw [← h1]; rfl
    rw [heq, hper]; exact hpa
  have ⟨hle, htrue, hmin⟩ := firstHitTime_spec f inP (L.length + 1) (f a) (p - 1) (by omega) hhit
  refine ⟨by unfold inducedTime; omega, by unfold inducedTime; omega, ?_, ?_⟩
  · apply List.mem_filter.mpr
    refine ⟨iter_mem hBij _ ha, ?_⟩
    unfold inducedReturn inducedTime
    rw [Nat.add_comm]; exact htrue
  · intro j hj1 hjl
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hj1)
    | succ j' => exact hmin j' (by unfold inducedTime at hjl; omega)

theorem inducedReturn_isBijOn {f : α → α} {L : List α} (hBij : IsBijOn f L) (inP : α → Bool) :
    IsBijOn (inducedReturn f inP (L.length + 1)) (L.filter inP) := by
  refine ⟨noDupList_filter inP L hBij.1, ?_, ?_⟩
  · intro a ha
    have ⟨haL, hpa⟩ := List.mem_filter.mp ha
    exact (inducedReturn_spec hBij inP haL hpa).2.2.1
  · intro a₁ ha₁ a₂ ha₂ hEq
    have ⟨ha1L, hpa1⟩ := List.mem_filter.mp ha₁
    have ⟨ha2L, hpa2⟩ := List.mem_filter.mp ha₂
    have ⟨hk1ge, _, _, hmin1⟩ := inducedReturn_spec hBij inP ha1L hpa1
    have ⟨hk2ge, _, _, hmin2⟩ := inducedReturn_spec hBij inP ha2L hpa2
    let k₁ := inducedTime f inP (L.length + 1) a₁
    let k₂ := inducedTime f inP (L.length + 1) a₂
    change iter f k₁ a₁ = iter f k₂ a₂ at hEq
    dby_cases hlt : k₁ < k₂
    · have hadd : iter f k₂ a₂ = iter f k₁ (iter f (k₂ - k₁) a₂) := by
        rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      rw [hadd] at hEq
      have hA1 := iter_inj hBij k₁ ha1L (iter_mem hBij (k₂ - k₁) ha2L) hEq
      have hF := hmin2 (k₂ - k₁) (by omega) (by omega)
      rw [← hA1, hpa1] at hF; cases hF
    · dby_cases hgt : k₂ < k₁
      · have hadd : iter f k₁ a₁ = iter f k₂ (iter f (k₁ - k₂) a₁) := by
          rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
        rw [hadd] at hEq
        have hA2 := iter_inj hBij k₂ (iter_mem hBij (k₁ - k₂) ha1L) ha2L hEq
        have hF := hmin1 (k₁ - k₂) (by omega) (by omega)
        rw [hA2, hpa2] at hF; cases hF
      · have hkEq : k₁ = k₂ := by omega
        rw [hkEq] at hEq
        exact iter_inj hBij k₂ ha1L ha2L hEq

theorem inducedReturn_orbitReach_iff {f : α → α} {L : List α} (hBij : IsBijOn f L) (inP : α → Bool)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ L.filter inP) (ha₂ : a₂ ∈ L.filter inP) :
    OrbitReach f a₁ a₂ ↔ OrbitReach (inducedReturn f inP (L.length + 1)) a₁ a₂ := by
  let g := inducedReturn f inP (L.length + 1)
  constructor
  · rintro ⟨m, hm⟩
    have aux : ∀ (n m : Nat) (x : α), m ≤ n → x ∈ L.filter inP → iter f m x = a₂ → OrbitReach g x a₂ := by
      intro n; induction n with
      | zero =>
        intro m x hle _ hEq
        have hm0 : m = 0 := by omega
        subst hm0; exact hEq ▸ orbitReach_refl g x
      | succ n' ih =>
        intro m x hle hx hEq
        cases m with
        | zero => exact hEq ▸ orbitReach_refl g x
        | succ m' =>
          have ⟨hxL, hpx⟩ := List.mem_filter.mp hx
          have ⟨hk1, _, hgxMem, hmin⟩ := inducedReturn_spec hBij inP hxL hpx
          let k := inducedTime f inP (L.length + 1) x
          have hkle : k ≤ m' + 1 := by
            dby_cases h : k ≤ m' + 1
            · exact h
            · have hF := hmin (m' + 1) (by omega) (by omega)
              rw [hEq, (List.mem_filter.mp ha₂).2] at hF; cases hF
          have hStep : iter f ((m' + 1) - k) (g x) = a₂ := by
            unfold g inducedReturn
            rw [← iter_add, Nat.add_sub_cancel' hkle]; exact hEq
          exact orbitReach_trans ⟨1, rfl⟩ (ih ((m' + 1) - k) (g x) (by omega) hgxMem hStep)
    exact aux m m a₁ (Nat.le_refl m) ha₁ hm
  · rintro ⟨m, rfl⟩
    have aux : ∀ (k : Nat) (x : α), OrbitReach f x (iter g k x) := by
      intro k; induction k with
      | zero => intro x; exact orbitReach_refl f x
      | succ k' ih =>
        intro x
        exact orbitReach_trans ⟨inducedTime f inP (L.length + 1) x, rfl⟩ (ih (g x))
    exact aux m a₁

/-- Deduplicate a list of `Nat`s (preserving membership). -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

theorem dedupNat_mem_iff : ∀ (xs : List Nat) (a : Nat), a ∈ dedupNat xs ↔ a ∈ xs
  | [], _ => Iff.rfl
  | x :: xs, a => by
    unfold dedupNat; dsimp only
    cases hc : (dedupNat xs).contains x
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, dedupNat_mem_iff xs a]
    · simp only [ite_true, List.mem_cons, dedupNat_mem_iff xs a]
      constructor
      · exact Or.inr
      · rintro (rfl | hr)
        · exact (dedupNat_mem_iff xs a).mp (List.contains_iff_mem.mp hc)
        · exact hr

theorem dedupNat_nodup : ∀ (xs : List Nat), NoDupList (dedupNat xs)
  | [] => True.intro
  | x :: xs => by
    unfold dedupNat; dsimp only
    cases hc : (dedupNat xs).contains x
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; cases hc), dedupNat_nodup xs⟩
    · simp only [ite_true]; exact dedupNat_nodup xs

/-- Number of distinct `Nat` labels taken by `comp` on `L`. -/
def numComps (comp : α → Nat) (L : List α) : Nat :=
  (dedupNat (L.map comp)).length

theorem numComps_le_of_sub {comp₁ : α → Nat} {L₁ : List α} {S : List Nat}
    (hSub : ∀ x ∈ L₁, comp₁ x ∈ S) : numComps comp₁ L₁ ≤ (dedupNat S).length := by
  unfold numComps
  apply nodup_length_le _ _ (dedupNat_nodup _) (dedupNat_nodup _)
  intro c hc
  rcases List.mem_map.mp ((dedupNat_mem_iff _ c).mp hc) with ⟨x, hx, rfl⟩
  exact (dedupNat_mem_iff S _).mpr (hSub x hx)

theorem numComps_le_list_len {comp : α → Nat} {L : List α} {S : List Nat}
    (hSub : ∀ x ∈ L, comp x ∈ S) : numComps comp L ≤ S.length := by
  have h1 := numComps_le_of_sub hSub
  have h2 : ∀ (ys : List Nat), (dedupNat ys).length ≤ ys.length := by
    intro ys; induction ys with
    | nil => exact Nat.le_refl 0
    | cons y rest ih =>
      unfold dedupNat; dsimp only
      cases (dedupNat rest).contains y
      · simp only [Bool.false_eq_true, ite_false, List.length_cons]; omega
      · simp only [ite_true, List.length_cons]; omega
  exact Nat.le_trans h1 (h2 S)

theorem numComps_eq_of_same_image {comp₁ comp₂ : α → Nat} {L₁ L₂ : List α}
    (h12 : ∀ c, c ∈ L₁.map comp₁ ↔ c ∈ L₂.map comp₂) :
    numComps comp₁ L₁ = numComps comp₂ L₂ := by
  unfold numComps
  have hle1 : (dedupNat (L₁.map comp₁)).length ≤ (dedupNat (L₂.map comp₂)).length :=
    nodup_length_le _ _ (dedupNat_nodup _) (dedupNat_nodup _)
      (fun c hc => (dedupNat_mem_iff _ c).mpr ((h12 c).mp ((dedupNat_mem_iff _ c).mp hc)))
  have hle2 : (dedupNat (L₂.map comp₂)).length ≤ (dedupNat (L₁.map comp₁)).length :=
    nodup_length_le _ _ (dedupNat_nodup _) (dedupNat_nodup _)
      (fun c hc => (dedupNat_mem_iff _ c).mpr ((h12 c).mpr ((dedupNat_mem_iff _ c).mp hc)))
  omega

/-- Component-count upper bound and exact-equality orbit separation:
    if `comp` is constant on `g`-orbits, then `numComps comp P ≤ cycCount g P`,
    AND when equality holds, `comp a = comp b → OrbitReach g a b` for all `a, b ∈ P`! -/
theorem numComps_le_cycCount_and_sep {g : α → α} (comp : α → Nat) :
    ∀ (n : Nat) (P : List α), P.length ≤ n → IsBijOn g P →
      (∀ x ∈ P, comp (g x) = comp x) →
      numComps comp P ≤ cycCount g P ∧
      (numComps comp P = cycCount g P → ∀ a ∈ P, ∀ b ∈ P, comp a = comp b → OrbitReach g a b)
  | 0, [], _, _, _ => ⟨Nat.le_refl 0, (fun _ _ ha => by cases ha)⟩
  | 0, _ :: _, hlen, _, _ => False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, [], _, _, _ => ⟨Nat.le_refl 0, (fun _ _ ha => by cases ha)⟩
  | n + 1, x :: rest, hlen, hBij, hConst => by
    have hIterConst : ∀ k u, u ∈ x :: rest → comp (iter g k u) = comp u := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
        intro u hu
        rw [iter_succ_right, hConst _ (iter_mem hBij k' hu), ih u hu]
    have ⟨hRBij, hPeel⟩ := cycCount_peel_orbit hBij (List.mem_cons_self ..)
    let orb := orbitList g x ((x :: rest).length + 1) x [x]
    let R := (x :: rest).filter (fun y => !orb.contains y)
    have hOrb := orbitList_mem_iff_reach hBij (by omega : (x :: rest).length ≤ (x :: rest).length + 1)
      (List.mem_cons_self ..)
    have hSubRest : ∀ y ∈ R, y ∈ rest := by
      intro y hy
      have ⟨hm, hnot⟩ := List.mem_filter.mp hy
      simp only [Bool.not_eq_true'] at hnot
      rcases List.mem_cons.mp hm with rfl | hr
      · rw [List.contains_iff_mem.mpr ((hOrb y).mpr (orbitReach_refl g y))] at hnot; cases hnot
      · exact hr
    have hRLen : R.length ≤ rest.length := nodup_length_le R rest hRBij.1 hBij.1.2 hSubRest
    have ⟨hIHLe, hIHSep⟩ := numComps_le_cycCount_and_sep comp n R
      (by simp only [List.length_cons] at hlen; omega) hRBij
      (fun u hu => hConst u (List.mem_filter.mp hu).1)
    have hMemImg : ∀ c, c ∈ (x :: rest).map comp ↔ c = comp x ∨ c ∈ R.map comp := by
      intro c; constructor
      · intro hc
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        cases hcu : orb.contains u
        · exact Or.inr (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by rw [hcu]; rfl⟩, rfl⟩)
        · rcases (hOrb u).mp (List.contains_iff_mem.mp hcu) with ⟨k, rfl⟩
          exact Or.inl (hIterConst k x (List.mem_cons_self ..))
      · rintro (rfl | hc)
        · exact List.mem_map.mpr ⟨x, List.mem_cons_self .., rfl⟩
        · rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
          exact List.mem_map.mpr ⟨u, (List.mem_filter.mp hu).1, rfl⟩
    cases hInR : (R.map comp).contains (comp x)
    ·
      have hNotInR : comp x ∉ dedupNat (R.map comp) := fun hm => by
        rw [List.contains_iff_mem.mpr ((dedupNat_mem_iff _ _).mp hm)] at hInR; cases hInR
      have hNumEq : numComps comp (x :: rest) = 1 + numComps comp R := by
        unfold numComps
        have hnd : NoDupList (comp x :: dedupNat (R.map comp)) := ⟨hNotInR, dedupNat_nodup _⟩
        have hle1 : (dedupNat ((x :: rest).map comp)).length ≤ (comp x :: dedupNat (R.map comp)).length :=
          nodup_length_le _ _ (dedupNat_nodup _) hnd (fun c hc => by
            rcases (hMemImg c).mp ((dedupNat_mem_iff _ c).mp hc) with rfl | hr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ ((dedupNat_mem_iff _ c).mpr hr))
        have hle2 : (comp x :: dedupNat (R.map comp)).length ≤ (dedupNat ((x :: rest).map comp)).length :=
          nodup_length_le _ _ hnd (dedupNat_nodup _) (fun c hc => by
            apply (dedupNat_mem_iff _ c).mpr
            rcases List.mem_cons.mp hc with rfl | hr
            · exact (hMemImg _).mpr (Or.inl rfl)
            · exact (hMemImg c).mpr (Or.inr ((dedupNat_mem_iff _ c).mp hr)))
        simp only [List.length_cons] at hle1 hle2; omega
      dsimp only [R, orb] at hPeel hIHLe hIHSep hNumEq hNotInR
      refine ⟨by omega, fun hEq a ha b hb hcab => ?_⟩
      cases hca : (orbitList g x ((x :: rest).length + 1) x [x]).contains a <;>
      cases hcb : (orbitList g x ((x :: rest).length + 1) x [x]).contains b
      · have haR : a ∈ R := List.mem_filter.mpr ⟨ha, by dsimp only [orb]; rw [hca]; rfl⟩
        have hbR : b ∈ R := List.mem_filter.mpr ⟨hb, by dsimp only [orb]; rw [hcb]; rfl⟩
        exact hIHSep (by omega) a haR b hbR hcab
      · rcases (hOrb b).mp (List.contains_iff_mem.mp hcb) with ⟨k, rfl⟩
        have hEqX : comp a = comp x := hcab.trans (hIterConst k x (List.mem_cons_self ..))
        have haR : a ∈ R := List.mem_filter.mpr ⟨ha, by dsimp only [orb]; rw [hca]; rfl⟩
        exact False.elim (hNotInR ((dedupNat_mem_iff _ _).mpr (List.mem_map.mpr ⟨a, haR, hEqX⟩)))
      · rcases (hOrb a).mp (List.contains_iff_mem.mp hca) with ⟨k, rfl⟩
        have hEqX : comp b = comp x := hcab.symm.trans (hIterConst k x (List.mem_cons_self ..))
        have hbR : b ∈ R := List.mem_filter.mpr ⟨hb, by dsimp only [orb]; rw [hcb]; rfl⟩
        exact False.elim (hNotInR ((dedupNat_mem_iff _ _).mpr (List.mem_map.mpr ⟨b, hbR, hEqX⟩)))
      · have hra := (hOrb a).mp (List.contains_iff_mem.mp hca)
        have hrb := (hOrb b).mp (List.contains_iff_mem.mp hcb)
        exact orbitReach_trans (orbitReach_symm hBij (List.mem_cons_self ..) hra) hrb
    ·
      have hNumEq : numComps comp (x :: rest) = numComps comp R := by
        apply numComps_eq_of_same_image
        intro c; rw [hMemImg c]
        exact ⟨fun h => by rcases h with rfl | hr; exact List.contains_iff_mem.mp hInR; exact hr, Or.inr⟩
      dsimp only [R, orb] at hPeel hIHLe hNumEq
      exact ⟨by omega, fun hEq => False.elim (by omega)⟩

end PermExt

/-! ## Section 2: Ribbon-Graph Euler Inequality (`V + F ≤ E + 2 * C`) via `swapOut` Induction -/

section RibbonEuler

set_option linter.unusedSectionVars false

variable {α : Type} [BEq α] [LawfulBEq α]

/-- Merge component label `c2` into `c1`. -/
def mergeComp (comp : α → Nat) (c1 c2 : Nat) (x : α) : Nat :=
  if comp x == c2 then c1 else comp x

/-- Fold `swapOut` over a list of edge pairs `(u, v)`. -/
def foldSwap (f : α → α) : List (α × α) → (α → α)
  | [] => f
  | (u, v) :: es => foldSwap (swapOut f u v) es

/-- Fold `mergeComp` over a list of edge pairs `(u, v)`. -/
def foldComp (comp : α → Nat) : List (α × α) → (α → Nat)
  | [] => comp
  | (u, v) :: es => foldComp (mergeComp comp (comp u) (comp v)) es

theorem mergeComp_eq_of_eq (comp : α → Nat) (c1 c2 : Nat) {a b : α} (h : comp a = comp b) :
    mergeComp comp c1 c2 a = mergeComp comp c1 c2 b := by
  unfold mergeComp; rw [h]

theorem mergeComp_same (comp : α → Nat) (c : Nat) (x : α) :
    mergeComp comp c c x = comp x := by
  unfold mergeComp
  cases hc : (comp x == c)
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true]; exact (eq_of_beq hc).symm

theorem mergeComp_uv (comp : α → Nat) (u v : α) :
    mergeComp comp (comp u) (comp v) u = comp u ∧
    mergeComp comp (comp u) (comp v) v = comp u := by
  unfold mergeComp
  refine ⟨?_, by rw [beq_refl_pure]; rfl⟩
  cases hc : (comp u == comp v)
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true]

/-- Merging two DISTINCT component labels `comp u ≠ comp v` (`u, v ∈ L`) drops `numComps` by `1`! -/
theorem numComps_merge_diff {comp : α → Nat} {L : List α} {u v : α}
    (hu : u ∈ L) (hv : v ∈ L) (hne : comp u ≠ comp v) :
    numComps (mergeComp comp (comp u) (comp v)) L + 1 = numComps comp L := by
  let D := dedupNat (L.map comp)
  let D' := dedupNat (L.map (mergeComp comp (comp u) (comp v)))
  have hvD : comp v ∈ D := (dedupNat_mem_iff _ _).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have huD : comp u ∈ D := (dedupNat_mem_iff _ _).mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
  let E := eraseOne (comp v) D
  have hELen : E.length + 1 = D.length := eraseOne_length (comp v) D hvD
  have hENoDup : NoDupList E := eraseOne_nodup (comp v) D (dedupNat_nodup _)
  have hNotV : comp v ∉ E := by
    have auxNot : ∀ (xs : List Nat), NoDupList xs → comp v ∉ eraseOne (comp v) xs := by
      intro xs; induction xs with
      | nil => intro _ hm; cases hm
      | cons a as iha =>
        rintro ⟨hna, hnda⟩ hm
        unfold eraseOne at hm
        cases hav : (a == comp v)
        · rw [hav] at hm; simp only [Bool.false_eq_true, ite_false] at hm
          rcases List.mem_cons.mp hm with rfl | hr
          · rw [beq_refl_pure] at hav; cases hav
          · exact iha hnda hr
        · rw [hav] at hm; simp only [ite_true] at hm
          rw [eq_of_beq hav] at hna; exact hna hm
    exact auxNot D (dedupNat_nodup _)
  have hSub1 : ∀ c ∈ D', c ∈ E := by
    intro c hc
    rcases List.mem_map.mp ((dedupNat_mem_iff _ c).mp hc) with ⟨x, hx, rfl⟩
    unfold mergeComp
    cases hxv : (comp x == comp v)
    · simp only [Bool.false_eq_true, ite_false]
      have hneX : comp x ≠ comp v := fun h => by rw [h, beq_refl_pure] at hxv; cases hxv
      exact eraseOne_mem_of_ne (comp v) (comp x) D
        ((dedupNat_mem_iff _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)) hneX
    · simp only [ite_true]
      exact eraseOne_mem_of_ne (comp v) (comp u) D huD hne
  have hSub2 : ∀ c ∈ E, c ∈ D' := by
    intro c hc
    have hcD : c ∈ D := eraseOne_sub (comp v) D c hc
    have hcNeV : c ≠ comp v := fun h => hNotV (h ▸ hc)
    rcases List.mem_map.mp ((dedupNat_mem_iff _ c).mp hcD) with ⟨x, hx, hcx⟩
    apply (dedupNat_mem_iff _ c).mpr
    refine List.mem_map.mpr ⟨x, hx, ?_⟩
    unfold mergeComp
    have hbf : (comp x == comp v) = false := by
      cases h : (comp x == comp v)
      · rfl
      · exact False.elim (hcNeV (hcx.symm.trans (eq_of_beq h)))
    rw [hbf]; exact hcx
  have hle1 := nodup_length_le D' E (dedupNat_nodup _) hENoDup hSub1
  have hle2 := nodup_length_le E D' hENoDup (dedupNat_nodup _) hSub2
  change D'.length + 1 = D.length
  omega

/-- Single-edge Euler step: `V + cycCount f L ≤ E + 2 * numComps comp L` is preserved by `(swapOut, mergeComp)`. -/
theorem euler_step {f : α → α} {comp : α → Nat} {L : List α} {V E : Nat}
    (hBij : IsBijOn f L) (hConst : ∀ x ∈ L, comp (f x) = comp x)
    {u v : α} (hu : u ∈ L) (hv : v ∈ L)
    (hEuler : V + cycCount f L ≤ E + 2 * numComps comp L) :
    let f' := swapOut f u v
    let comp' := mergeComp comp (comp u) (comp v)
    IsBijOn f' L ∧
    (∀ x ∈ L, comp' (f' x) = comp' x) ∧
    V + cycCount f' L ≤ (E + 1) + 2 * numComps comp' L := by
  intro f' comp'
  have hBij' : IsBijOn f' L := swapOut_isBijOn hBij hu hv
  have hConst' : ∀ x ∈ L, comp' (f' x) = comp' x := by
    intro x hx
    unfold f' swapOut
    cases hxu : (x == u)
    · cases hxv : (x == v)
      · simp only [Bool.false_eq_true, ite_false]
        exact mergeComp_eq_of_eq comp (comp u) (comp v) (hConst x hx)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [eq_of_beq hxv]
        have h1 := mergeComp_eq_of_eq comp (comp u) (comp v) (hConst u hu)
        exact h1.trans ((mergeComp_uv comp u v).1.trans (mergeComp_uv comp u v).2.symm)
    · simp only [ite_true]
      rw [eq_of_beq hxu]
      have h1 := mergeComp_eq_of_eq comp (comp u) (comp v) (hConst v hv)
      exact h1.trans ((mergeComp_uv comp u v).2.trans (mergeComp_uv comp u v).1.symm)
  refine ⟨hBij', hConst', ?_⟩
  dby_cases hEqC : comp u = comp v
  ·
    have hCompEq : numComps comp' L = numComps comp L := by
      apply numComps_eq_of_same_image
      intro c; simp only [List.mem_map]
      have hFun : ∀ x, comp' x = comp x := fun x => by
        dsimp only [comp']; rw [hEqC]; exact mergeComp_same comp (comp v) x
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hFun x).symm.trans h⟩,
             fun ⟨x, hx, h⟩ => ⟨x, hx, (hFun x).trans h⟩⟩
    have hFLe : cycCount f' L ≤ cycCount f L + 1 := by
      cases huv : (u == v)
      · have huvNe : u ≠ v := fun h => by rw [h, beq_refl_pure] at huv; cases huv
        cases hR : (orbitList f u (L.length + 1) u [u]).contains v
        · have hNotR : ¬ OrbitReach f u v := fun hr => by
            have := List.contains_iff_mem.mpr
              ((orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hu v).mpr hr)
            rw [this] at hR; cases hR
          have hDiff := cycCount_swapOut_diff hBij hu hv hNotR
          dsimp only [f']; omega
        · have hSame : OrbitReach f u v :=
            (orbitList_mem_iff_reach hBij (by omega : L.length ≤ L.length + 1) hu v).mp
              (List.contains_iff_mem.mp hR)
          have hS := cycCount_swapOut_same hBij hu hv huvNe hSame
          dsimp only [f']; omega
      · have hEqUV : u = v := eq_of_beq huv
        subst hEqUV
        have hCong : cycCount f' L = cycCount f L := by
          apply cycCount_congr_on hBij'
          intro x _; unfold f' swapOut; cases hx : (x == u)
          · simp only [Bool.false_eq_true, ite_false]
          · simp only [ite_true]; rw [eq_of_beq hx]
        omega
    omega
  ·
    have hNotR : ¬ OrbitReach f u v := by
      rintro ⟨k, hk⟩
      have hIter : ∀ m a, a ∈ L → comp (iter f m a) = comp a := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m' ih => intro a ha; rw [iter_succ_right, hConst _ (iter_mem hBij m' ha), ih a ha]
      have hC := hIter k u hu
      rw [hk] at hC
      exact hEqC hC.symm
    have hDiff := cycCount_swapOut_diff hBij hu hv hNotR
    have hCompDrop := numComps_merge_diff hu hv hEqC
    dsimp only [f', comp'] at hDiff hCompDrop ⊢
    omega

/-- **THEOREM (Pure Permutation Ribbon-Graph Euler Inequality):**
    Folding `swapOut` and `mergeComp` over `edges` preserves `V + F ≤ E + 2 * C`,
    component invariance on `f`-orbits, all prior component equalities, and merges every `(u, v) ∈ edges`. -/
theorem euler_foldSwap (L : List α) (V : Nat) :
    ∀ (edges : List (α × α)) (f : α → α) (comp : α → Nat) (E : Nat),
      IsBijOn f L →
      (∀ x ∈ L, comp (f x) = comp x) →
      (∀ p ∈ edges, p.1 ∈ L ∧ p.2 ∈ L) →
      V + cycCount f L ≤ E + 2 * numComps comp L →
      IsBijOn (foldSwap f edges) L ∧
      (∀ x ∈ L, foldComp comp edges (foldSwap f edges x) = foldComp comp edges x) ∧
      (∀ a b, comp a = comp b → foldComp comp edges a = foldComp comp edges b) ∧
      (∀ p ∈ edges, foldComp comp edges p.1 = foldComp comp edges p.2) ∧
      V + cycCount (foldSwap f edges) L ≤ (E + edges.length) + 2 * numComps (foldComp comp edges) L
  | [], f, comp, E, hBij, hConst, _, hEuler =>
    ⟨hBij, hConst, fun _ _ h => h, (fun _ hm => by cases hm), by simpa [foldSwap, foldComp] using hEuler⟩
  | (u, v) :: es, f, comp, E, hBij, hConst, hMem, hEuler => by
    have ⟨hu, hv⟩ := hMem (u, v) (List.mem_cons_self ..)
    have ⟨hBij1, hConst1, hEuler1⟩ := euler_step hBij hConst hu hv hEuler
    have ⟨hBijF, hConstF, hPresF, hEdgeF, hEulerF⟩ :=
      euler_foldSwap L V es (swapOut f u v) (mergeComp comp (comp u) (comp v)) (E + 1)
        hBij1 hConst1 (fun p hp => hMem p (List.mem_cons_of_mem _ hp)) hEuler1
    refine ⟨hBijF, hConstF, ?_, ?_, ?_⟩
    · intro a b hab
      exact hPresF a b (mergeComp_eq_of_eq comp (comp u) (comp v) hab)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact hPresF u v ((mergeComp_uv comp u v).1.trans (mergeComp_uv comp u v).2.symm)
      · exact hEdgeF p hr
    · simp only [List.length_cons]
      have hAr : E + 1 + es.length = E + (es.length + 1) := by omega
      rw [← hAr]; exact hEulerF

/-- Folding `swapOut` over pairwise-disjoint edge pairs `(e, false) ↔ (e, true)` applies `f (h.1, !h.2)`! -/
theorem foldSwap_arcPairs_eq (f : HalfEdge → HalfEdge) :
    ∀ (arcs : List Nat) (h : HalfEdge),
      nodupNat arcs = true →
      (if arcs.contains h.1 then f (h.1, !h.2) else f h) =
        foldSwap f (arcs.map (fun e => ((e, false), (e, true)))) h
  | [], _, _ => rfl
  | e :: es, h, hnd => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases hnd with ⟨heNot, hndEs⟩
    simp only [List.map_cons, foldSwap]
    rw [← foldSwap_arcPairs_eq (swapOut f (e, false) (e, true)) es h hndEs]
    rcases h with ⟨a, fl⟩
    dsimp only
    cases hEs : es.contains a
    · simp only [Bool.false_eq_true, ite_false]
      have hAE : (e :: es).contains a = (a == e) := by
        cases h1 : (a == e)
        · have hne : a ≠ e := fun heq => by rw [heq, beq_refl_pure] at h1; cases h1
          cases hc : (e :: es).contains a
          · rfl
          · rcases List.mem_cons.mp (List.contains_iff_mem.mp hc) with rfl | hr
            · exact False.elim (hne rfl)
            · rw [List.contains_iff_mem.mpr hr] at hEs; cases hEs
        · exact List.contains_iff_mem.mpr (eq_of_beq h1 ▸ List.mem_cons_self ..)
      rw [hAE]
      unfold swapOut
      cases hae : (a == e)
      · simp only [Bool.false_eq_true, ite_false]
        have h1 : (((a, fl) : HalfEdge) == (e, false)) = false := by
          show (a == e && fl == false) = false; rw [hae]; rfl
        have h2 : (((a, fl) : HalfEdge) == (e, true)) = false := by
          show (a == e && fl == true) = false; rw [hae]; rfl
        rw [h1, h2]; rfl
      · simp only [ite_true]
        have hEq : a = e := eq_of_beq hae
        subst hEq
        cases fl
        · rw [beq_refl_pure]; rfl
        · have h1 : (((a, true) : HalfEdge) == (a, false)) = false :=
            he_beq_false_of_snd (by decide)
          rw [h1, beq_refl_pure]; rfl
    · simp only [ite_true]
      have haIn : (e :: es).contains a = true :=
        List.contains_iff_mem.mpr (List.mem_cons_of_mem e (List.contains_iff_mem.mp hEs))
      rw [haIn]; simp only [ite_true]
      have hne : a ≠ e := fun heq => by
        subst heq; rw [hEs] at heNot; cases heNot
      unfold swapOut
      have h1 : (((a, !fl) : HalfEdge) == (e, false)) = false := he_beq_false_of_fst hne
      have h2 : (((a, !fl) : HalfEdge) == (e, true)) = false := he_beq_false_of_fst hne
      rw [h1, h2]; rfl

end RibbonEuler

/-! ## Section 3: Canonical Non-Planar Tangle, Relabeling Transport & `48 × 15` Kernel Theorem -/

section CanonNonPlanar

/-- Canonical port half-edge `i ∈ {0..5}` for `(tIn=0, tOut=1, mIn=2, mOut=3, bIn=4, bOut=5)`. -/
def canonPort : Nat → HalfEdge
  | 0 => (0, false)
  | 1 => (1, true)
  | 2 => (2, false)
  | 3 => (3, true)
  | 4 => (4, false)
  | _ => (5, true)

def idx6 : List Nat := [0, 1, 2, 3, 4, 5]

theorem nodup_idx6 : NoDupList idx6 := nodup_of_hasDup_false idx6 (by decide)

def canonPorts : List HalfEdge := idx6.map canonPort

def canonInts : List HalfEdge :=
  [(6, false), (6, true), (7, false), (7, true), (8, false), (8, true)]

def isCanonInt (h : HalfEdge) : Bool :=
  h.1 == 6 || h.1 == 7 || h.1 == 8

def canonPortIdx (h : HalfEdge) : Nat :=
  if h == (0, false) then 0
  else if h == (1, true) then 1
  else if h == (2, false) then 2
  else if h == (3, true) then 3
  else if h == (4, false) then 4
  else 5

/-- Canonical 3-crossing `X`-tangle with labels `tIn=0..bOut=5, topE=6, midE=7, botE=8`. -/
def canonX (tOrd mOrd bOrd pTM pTB pMB : Bool) : List Crossing :=
  let (tTM_in, tTM_out, tTB_in, tTB_out) := if tOrd then (0, 6, 6, 1) else (6, 1, 0, 6)
  let (mTM_in, mTM_out, mMB_in, mMB_out) := if mOrd then (2, 7, 7, 3) else (7, 3, 2, 7)
  let (bTB_in, bTB_out, bMB_in, bMB_out) := if bOrd then (4, 8, 8, 5) else (8, 5, 4, 8)
  [ Crossing.mkIO mTM_in mTM_out tTM_in tTM_out pTM,
    Crossing.mkIO bTB_in bTB_out tTB_in tTB_out pTB,
    Crossing.mkIO bMB_in bMB_out mMB_in mMB_out pMB ]

/-- Canonical 3-crossing `Y`-tangle (exact `(!tOrd, !mOrd, !bOrd)` involution of `canonX`). -/
def canonY (tOrd mOrd bOrd pTM pTB pMB : Bool) : List Crossing :=
  canonX (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB

/-- Trace internal steps through `xs` starting from `cur = cwNextInList xs (canonPort i)`:
    returns `(number of internal faceSteps taken, final port half-edge, visited internal half-edges)`. -/
def traceCanonFrom (xs : List Crossing) : Nat → HalfEdge → Nat × HalfEdge × List HalfEdge
  | 0, cur => (0, cur, [])
  | fuel + 1, cur =>
    if isCanonInt cur then
      match faceStep xs cur with
      | some nxt =>
        let (k, fin, vis) := traceCanonFrom xs fuel nxt
        (k + 1, fin, cur :: vis)
      | none => (0, cur, [cur])
    else
      (0, cur, [])

/-- Local port-to-port permutation `pX : {0..5} → {0..5}` of `canonX`. -/
def pXFn (tOrd mOrd bOrd pTM pTB pMB : Bool) (i : Nat) : Nat :=
  let xs := canonX tOrd mOrd bOrd pTM pTB pMB
  match cwNextInList xs (canonPort i) with
  | some h1 => canonPortIdx (traceCanonFrom xs 6 h1).2.1
  | none => i

def pYFn (tOrd mOrd bOrd pTM pTB pMB : Bool) (i : Nat) : Nat :=
  pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB i

def inv6 (f : Nat → Nat) (y : Nat) : Nat :=
  if f 0 == y then 0
  else if f 1 == y then 1
  else if f 2 == y then 2
  else if f 3 == y then 3
  else if f 4 == y then 4
  else 5

def swap6 (a b x : Nat) : Nat :=
  if x == a then b else if x == b then a else x

/-- Fast cycle counter on `{0..5}` (exact match to `cycCount f idx6`). -/
def checkTraceValid (xs : List Crossing) (i : Nat) (target : Nat) : Bool :=
  match cwNextInList xs (canonPort i) with
  | none => false
  | some h1 =>
    let res := traceCanonFrom xs 6 h1
    (res.1 ≤ 3) && (res.2.1 == canonPort target) && (!isCanonInt res.2.1)

def allVisitedInts (xs : List Crossing) : List HalfEdge :=
  idx6.foldr (fun i acc =>
    match cwNextInList xs (canonPort i) with
    | none => acc
    | some h1 => (traceCanonFrom xs 6 h1).2.2 ++ acc) []

def tab6 (v0 v1 v2 v3 v4 v5 : Nat) : Nat → Nat
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | _ => v5

/-- Complete Boolean certificate checked by the Lean kernel over all `2^6 = 64` tuples. -/
def checkOneTuple (tOrd mOrd bOrd pTM pTB pMB : Bool) : Bool :=
  if isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB then true
  else
    let xsX := canonX tOrd mOrd bOrd pTM pTB pMB
    let pX0 := pXFn tOrd mOrd bOrd pTM pTB pMB
    let pY0 := pYFn tOrd mOrd bOrd pTM pTB pMB
    let pX := tab6 (pX0 0) (pX0 1) (pX0 2) (pX0 3) (pX0 4) (pX0 5)
    let pY := tab6 (pY0 0) (pY0 1) (pY0 2) (pY0 3) (pY0 4) (pY0 5)
    let pXinv0 := inv6 pX
    let pXinv := tab6 (pXinv0 0) (pXinv0 1) (pXinv0 2) (pXinv0 3) (pXinv0 4) (pXinv0 5)
    let hMem := (canonPorts ++ canonInts).all (fun h => (allHalfEdges xsX).contains h)
    let hTraces := idx6.all (fun i => checkTraceValid xsX i (pX i))
    let vis := allVisitedInts xsX
    let hCov := canonInts.all (fun h => vis.contains h)
    let hBij := idx6.all (fun i => (pX i < 6) && (pXinv (pX i) == i) && (pX (pXinv i) == i))
    let hIdBad := cycCount (fun i => pY (pXinv i)) idx6 == 4
    let hPairs := idx6.all (fun a => idx6.all (fun b =>
      if a < b then
        let P := fun x => pXinv (swap6 a b x)
        if (cycCount P idx6 == 3) && (5 ≤ cycCount (fun x => pY (P x)) idx6) then
          (P 0 == 1 && P 1 == 0) || (P 2 == 3 && P 3 == 2) || (P 4 == 5 && P 5 == 4)
        else true
      else true))
    hMem && hTraces && hCov && hBij && hIdBad && hPairs

def checkAllTuples : Bool :=
  [false, true].all (fun tOrd =>
  [false, true].all (fun mOrd =>
  [false, true].all (fun bOrd =>
  [false, true].all (fun pTM =>
  [false, true].all (fun pTB =>
  [false, true].all (fun pMB =>
    checkOneTuple tOrd mOrd bOrd pTM pTB pMB))))))

theorem checkAllTuples_true : checkAllTuples = true := by decide

theorem checkOneTuple_true (tOrd mOrd bOrd pTM pTB pMB : Bool) :
    checkOneTuple tOrd mOrd bOrd pTM pTB pMB = true := by
  have h := checkAllTuples_true
  have hMem : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> decide
  unfold checkAllTuples at h
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h tOrd (hMem tOrd))
      mOrd (hMem mOrd)) bOrd (hMem bOrd)) pTM (hMem pTM)) pTB (hMem pTB)) pMB (hMem pMB)

theorem tab6_eq (f : Nat → Nat) : ∀ i ∈ idx6, tab6 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i = f i := by
  intro i hi
  simp only [idx6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### Exact Soundness of `traceCanonFrom` and Relabeling Transport via `dec` -/

theorem mkIO_mapLabels (f : Nat → Nat) (uIn uOut oIn oOut : Nat) (pos : Bool) :
    (Crossing.mkIO uIn uOut oIn oOut pos).mapLabels f =
      Crossing.mkIO (f uIn) (f uOut) (f oIn) (f oOut) pos := by
  cases pos <;> rfl

/-- Label decoding map from canonical `0..8` to the real R3 arc labels. -/
def r3CanonVal (tIn tOut mIn mOut bIn bOut topE midE botE : Nat) : Nat → Nat
  | 0 => tIn
  | 1 => tOut
  | 2 => mIn
  | 3 => mOut
  | 4 => bIn
  | 5 => bOut
  | 6 => topE
  | 7 => midE
  | 8 => botE
  | _ => 0

def decHE (f : Nat → Nat) (h : HalfEdge) : HalfEdge :=
  (f h.1, h.2)

theorem isR3Triangle_eq_map_canon
    {xTM xTB xMB yTM yTB yMB : Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB) :
    [xTM, xTB, xMB] =
      (canonX tOrd mOrd bOrd pTM pTB pMB).map
        (Crossing.mapLabels (r3CanonVal tIn tOut mIn mOut bIn bOut topE midE botE)) := by
  unfold IsR3Triangle at hR3
  unfold canonX
  cases tOrd <;> cases mOrd <;> cases bOrd <;> (
    simp only [Bool.false_eq_true, ite_false, ite_true] at hR3 ⊢
    rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩
    simp only [List.map_cons, List.map_nil, mkIO_mapLabels, r3CanonVal])

theorem ccwHalfEdges_mapLabels (f : Nat → Nat) (x : Crossing) :
    let (h0, h1, h2, h3) := ccwHalfEdges x
    ccwHalfEdges (x.mapLabels f) = (decHE f h0, decHE f h1, decHE f h2, decHE f h3) := by
  rcases x with ⟨a, b, c, d, pos⟩
  cases pos <;> rfl

theorem allHalfEdges_mapLabels (f : Nat → Nat) : ∀ (xs : List Crossing),
    allHalfEdges (xs.map (Crossing.mapLabels f)) = (allHalfEdges xs).map (decHE f)
  | [] => rfl
  | x :: rest => by
    have ih := allHalfEdges_mapLabels f rest
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos <;> (
      simp only [List.map_cons, allHalfEdges, List.foldr_cons, ccwHalfEdges, Crossing.mapLabels,
        decHE, Bool.false_eq_true, ite_false, ite_true] at ih ⊢
      rw [ih])

theorem inj_of_nodup_map {α β : Type} (g : α → β) :
    ∀ (L : List α), NoDupList (L.map g) → ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: rest, ⟨hnot, hnd⟩, x, hx, y, hy, hEq => by
    rcases List.mem_cons.mp hx with rfl | hxr <;> rcases List.mem_cons.mp hy with rfl | hyr
    · rfl
    · exact False.elim (hnot (List.mem_map.mpr ⟨y, hyr, hEq.symm⟩))
    · exact False.elim (hnot (List.mem_map.mpr ⟨x, hxr, hEq⟩))
    · exact inj_of_nodup_map g rest hnd x hxr y hyr hEq

theorem cwNextAtCrossing_mapLabels (f : Nat → Nat) (x : Crossing) (u : HalfEdge)
    (hInj : ∀ v ∈ allHalfEdges [x], decHE f u = decHE f v → u = v) :
    cwNextAtCrossing (x.mapLabels f) (decHE f u) = (cwNextAtCrossing x u).map (decHE f) := by
  have hc := ccwHalfEdges_mapLabels f x
  unfold cwNextAtCrossing
  rcases h : ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
  rw [h] at hc; dsimp only at hc
  rw [hc]; dsimp only
  have hMem : ∀ v, (v = h0 ∨ v = h1 ∨ v = h2 ∨ v = h3) → v ∈ allHalfEdges [x] := by
    intro v hv
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, h, List.mem_cons, List.not_mem_nil, or_false]
    exact hv
  have hBeq : ∀ v, v ∈ allHalfEdges [x] → (decHE f u == decHE f v) = (u == v) := by
    intro v hv
    cases h1 : (decHE f u == decHE f v) <;> cases h2 : (u == v)
    · rfl
    · rw [eq_of_beq h2, beq_refl_pure] at h1; cases h1
    · rw [hInj v hv (eq_of_beq h1), beq_refl_pure] at h2; cases h2
    · rfl
  rw [hBeq h0 (hMem h0 (Or.inl rfl)),
      hBeq h1 (hMem h1 (Or.inr (Or.inl rfl))),
      hBeq h2 (hMem h2 (Or.inr (Or.inr (Or.inl rfl)))),
      hBeq h3 (hMem h3 (Or.inr (Or.inr (Or.inr rfl))))]
  cases u == h0 <;> cases u == h1 <;> cases u == h2 <;> cases u == h3 <;> rfl

theorem cwNextInList_mapLabels (f : Nat → Nat) :
    ∀ (xs : List Crossing) (u : HalfEdge),
      (∀ v ∈ allHalfEdges xs, decHE f u = decHE f v → u = v) →
      cwNextInList (xs.map (Crossing.mapLabels f)) (decHE f u) = (cwNextInList xs u).map (decHE f)
  | [], _, _ => rfl
  | x :: rest, u, hInj => by
    simp only [List.map_cons, cwNextInList]
    have hInjX : ∀ v ∈ allHalfEdges [x], decHE f u = decHE f v → u = v := fun v hv =>
      hInj v (mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) v hv)
    have hInjR : ∀ v ∈ allHalfEdges rest, decHE f u = decHE f v → u = v := fun v hv => by
      apply hInj v
      simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr hv)))
    rw [cwNextAtCrossing_mapLabels f x u hInjX]
    cases cwNextAtCrossing x u with
    | some nxt => rfl
    | none => exact cwNextInList_mapLabels f rest u hInjR

/-- Exact soundness of `traceCanonFrom` transported to ANY real valid diagram `xsX = T_X ++ rest`! -/
theorem traceCanonFrom_sound
    (f : Nat → Nat) (xsC : List Crossing) (rest : List Crossing)
    (hNoDup : NoDupList (allHalfEdges (xsC.map (Crossing.mapLabels f))))
    (hIntIn : ∀ h, isCanonInt h = true → (h.1, !h.2) ∈ allHalfEdges xsC) :
    ∀ (fuel : Nat) (cur : HalfEdge) (k : Nat) (fin : HalfEdge) (vis : List HalfEdge),
      traceCanonFrom xsC fuel cur = (k, fin, vis) →
      isCanonInt fin = false →
      let xsReal := xsC.map (Crossing.mapLabels f) ++ rest
      iter (faceFn xsReal) k (decHE f cur) = decHE f fin ∧
      (∀ j, j < k → ∃ w, isCanonInt w = true ∧ iter (faceFn xsReal) j (decHE f cur) = decHE f w) ∧
      (∀ w ∈ vis, ∃ j, j < k ∧ iter (faceFn xsReal) j (decHE f cur) = decHE f w)
  | 0, cur, k, fin, vis, hTr, _ => by
    unfold traceCanonFrom at hTr
    simp only [Prod.mk.injEq] at hTr
    rcases hTr with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ hm => by cases hm⟩
  | fuel + 1, cur, k, fin, vis, hTr, hFinNot => by
    unfold traceCanonFrom at hTr
    cases hci : isCanonInt cur
    · rw [hci] at hTr
      simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hTr
      rcases hTr with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ hm => by cases hm⟩
    · rw [hci] at hTr
      simp only [ite_true] at hTr
      cases hfs : faceStep xsC cur with
      | none =>
        rw [hfs] at hTr
        simp only [Prod.mk.injEq] at hTr
        rcases hTr with ⟨_, rfl, _⟩
        rw [hci] at hFinNot; cases hFinNot
      | some nxt =>
        rw [hfs] at hTr
        dsimp only at hTr
        rcases hrec : traceCanonFrom xsC fuel nxt with ⟨k', fin', vis'⟩
        rw [hrec] at hTr
        simp only [Prod.mk.injEq] at hTr
        rcases hTr with ⟨rfl, rfl, rfl⟩
        have hStepReal : faceFn (xsC.map (Crossing.mapLabels f) ++ rest) (decHE f cur) = decHE f nxt := by
          have hOppMem : (cur.1, !cur.2) ∈ allHalfEdges xsC := hIntIn cur hci
          have hInj : ∀ v ∈ allHalfEdges xsC, decHE f (cur.1, !cur.2) = decHE f v → (cur.1, !cur.2) = v := by
            intro v hv
            have hnd' : NoDupList ((allHalfEdges xsC).map (decHE f)) := by
              rw [← allHalfEdges_mapLabels]; exact hNoDup
            exact inj_of_nodup_map (decHE f) (allHalfEdges xsC) hnd' (cur.1, !cur.2) hOppMem v hv
          have hCwC : cwNextInList (xsC.map (Crossing.mapLabels f)) (decHE f (cur.1, !cur.2)) = some (decHE f nxt) := by
            rw [cwNextInList_mapLabels f xsC (cur.1, !cur.2) hInj]
            unfold faceStep at hfs
            rw [hfs]; rfl
          have hCwApp : ∀ (A B : List Crossing) (u v : HalfEdge),
              cwNextInList A u = some v → cwNextInList (A ++ B) u = some v := by
            intro A B u v hA; induction A with
            | nil => cases hA
            | cons a as iha =>
              simp only [List.cons_append, cwNextInList] at hA ⊢
              cases hc : cwNextAtCrossing a u with
              | some w => rw [hc] at hA; exact hA
              | none => rw [hc] at hA; exact iha hA
          unfold faceFn faceStep
          have hOppDec : ((decHE f cur).1, !(decHE f cur).2) = decHE f (cur.1, !cur.2) := rfl
          rw [hOppDec, hCwApp _ rest _ _ hCwC]; rfl
        have ⟨hEnd, hIntJ, hVis⟩ := traceCanonFrom_sound f xsC rest hNoDup hIntIn fuel nxt k' fin' vis' hrec hFinNot
        refine ⟨?_, ?_, ?_⟩
        · change iter (faceFn (xsC.map (Crossing.mapLabels f) ++ rest)) k'
            (faceFn (xsC.map (Crossing.mapLabels f) ++ rest) (decHE f cur)) = decHE f fin'
          rw [hStepReal]; exact hEnd
        · intro j hj
          cases j with
          | zero => exact ⟨cur, hci, rfl⟩
          | succ j' =>
            change ∃ w, isCanonInt w = true ∧
              iter (faceFn (xsC.map (Crossing.mapLabels f) ++ rest)) j'
                (faceFn (xsC.map (Crossing.mapLabels f) ++ rest) (decHE f cur)) = decHE f w
            rw [hStepReal]
            exact hIntJ j' (by omega)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwr
          · exact ⟨0, Nat.zero_lt_succ k', rfl⟩
          · rcases hVis w hwr with ⟨j', hj', hjEq⟩
            refine ⟨j' + 1, Nat.succ_lt_succ hj', ?_⟩
            change iter (faceFn (xsC.map (Crossing.mapLabels f) ++ rest)) j'
              (faceFn (xsC.map (Crossing.mapLabels f) ++ rest) (decHE f cur)) = decHE f w
            rw [hStepReal]; exact hjEq

end CanonNonPlanar

/-! ## Section 4: Exterior Tangle `G_ext`, Port Return Map `P_rest`, `faceCount` Split & `nextArc` Connectivity -/

section ExtDecomp

set_option linter.unusedSectionVars false

theorem listPerm_nodup {α : Type} [BEq α] [LawfulBEq α] {A B : List α} (hp : ListPerm A B) :
    NoDupList A → NoDupList B := by
  induction hp with
  | nil => intro h; exact h
  | cons x hp' ih =>
    rintro ⟨hnot, hnd⟩
    exact ⟨fun hm => hnot ((listPerm_mem hp' x).mpr hm), ih hnd⟩
  | swap x y l =>
    rintro ⟨hny, hnx, hndl⟩
    refine ⟨fun hm => hnx (List.mem_cons.mp hm |>.elim (fun h => by subst h; exact False.elim (hny (List.mem_cons_self ..))) id),
            fun hm => hny (List.mem_cons_of_mem x hm), hndl⟩
  | trans _ _ ih1 ih2 => intro h; exact ih2 (ih1 h)

theorem listPerm_pull {α : Type} (a : α) : ∀ (L : List α), a ∈ L → ∃ L', ListPerm L (a :: L')
  | [], ha => by cases ha
  | x :: xs, ha => by
    rcases List.mem_cons.mp ha with rfl | hr
    · exact ⟨xs, ListPerm.refl _⟩
    · rcases listPerm_pull a xs hr with ⟨xs', hp⟩
      exact ⟨x :: xs', ListPerm.trans (ListPerm.cons x hp) (ListPerm.swap a x xs')⟩

/-- Any two duplicate-free lists with identical membership are `ListPerm`-equivalent. -/
theorem listPerm_of_nodup_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (A B : List α), NoDupList A → NoDupList B → (∀ x, x ∈ A ↔ x ∈ B) → ListPerm A B
  | [], [], _, _, _ => ListPerm.nil
  | [], b :: _, _, _, hiff => False.elim (by cases (hiff b).mpr (List.mem_cons_self ..))
  | a :: as, B, ⟨hnotA, hndA⟩, hndB, hiff => by
    have haB : a ∈ B := (hiff a).mp (List.mem_cons_self ..)
    rcases listPerm_pull a B haB with ⟨B', hpB⟩
    have hndAB' := listPerm_nodup hpB hndB
    have hiff' : ∀ x, x ∈ as ↔ x ∈ B' := by
      intro x; constructor
      · intro hx
        have hxB : x ∈ a :: B' := (listPerm_mem hpB x).mp ((hiff x).mp (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp hxB with rfl | hr
        · exact False.elim (hnotA hx)
        · exact hr
      · intro hx
        have hxA : x ∈ a :: as := (hiff x).mpr ((listPerm_mem hpB x).mpr (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp hxA with rfl | hr
        · exact False.elim (hndAB'.1 hx)
        · exact hr
    exact ListPerm.trans (ListPerm.cons a (listPerm_of_nodup_iff as B' hndA hndAB'.2 hiff')) hpB.symm

theorem allHalfEdges_append : ∀ (xs ys : List Crossing),
    allHalfEdges (xs ++ ys) = allHalfEdges xs ++ allHalfEdges ys
  | [], _ => rfl
  | x :: rest, ys => by
    simp only [List.cons_append, allHalfEdges, List.foldr_cons]
    have ih := allHalfEdges_append rest ys
    unfold allHalfEdges at ih
    rw [ih]

theorem nodup_append_split {α : Type} : ∀ (A B : List α),
    NoDupList (A ++ B) → NoDupList A ∧ NoDupList B ∧ (∀ x, x ∈ A → x ∉ B)
  | [], B, h => ⟨True.intro, h, fun _ hm => by cases hm⟩
  | a :: as, B, ⟨hnot, hnd⟩ => by
    have ⟨hA, hB, hDisj⟩ := nodup_append_split as B hnd
    refine ⟨⟨fun hm => hnot (List.mem_append_left B hm), hA⟩, hB, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hr
    · exact fun hm => hnot (List.mem_append_right as hm)
    · exact hDisj x hr

theorem nodup_append_mk {α : Type} : ∀ (A B : List α),
    NoDupList A → NoDupList B → (∀ x, x ∈ A → x ∉ B) → NoDupList (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: as, B, ⟨hnot, hndA⟩, hB, hDisj =>
    ⟨fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hnot h1; exact hDisj a (List.mem_cons_self ..) h2,
     nodup_append_mk as B hndA hB (fun x hx => hDisj x (List.mem_cons_of_mem a hx))⟩

/-- 0-based index of `x` in list `L` (offset `k`). -/
def idxInList {α : Type} [BEq α] : List α → Nat → α → Nat
  | [], k, _ => k
  | a :: as, k, x => if x == a then k else idxInList as (k + 1) x

theorem idxInList_mem_bounds {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (L : List α) (k : Nat) (x : α), x ∈ L → k ≤ idxInList L k x ∧ idxInList L k x < k + L.length
  | [], _, _, hx => by cases hx
  | a :: as, k, x, hx => by
    unfold idxInList
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hr
      · rw [beq_refl_pure] at hxa; cases hxa
      · have ⟨h1, h2⟩ := idxInList_mem_bounds as (k + 1) x hr; exact ⟨by omega, by omega⟩
    · simp only [ite_true, List.length_cons]; exact ⟨by omega, by omega⟩

theorem idxInList_surj {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (L : List α) (k c : Nat), NoDupList L → k ≤ c → c < k + L.length →
      ∃ x ∈ L, idxInList L k x = c
  | [], _, _, _, h1, h2 => False.elim (by simp at h2; omega)
  | a :: as, k, c, ⟨hnot, hnd⟩, h1, h2 => by
    dby_cases hck : c = k
    · subst hck
      exact ⟨a, List.mem_cons_self .., by unfold idxInList; rw [beq_refl_pure]; rfl⟩
    · simp only [List.length_cons] at h2
      rcases idxInList_surj as (k + 1) c hnd (by omega) (by omega) with ⟨x, hx, hEq⟩
      refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      unfold idxInList
      have hne : (x == a) = false := by
        cases h : (x == a); rfl; exact False.elim (hnot (eq_of_beq h ▸ hx))
      rw [hne]; exact hEq

theorem cwNextInList_cons_none (z : Crossing) (zs : List Crossing) (h : HalfEdge)
    (hnone : cwNextAtCrossing z h = none) :
    cwNextInList (z :: zs) h = cwNextInList zs h := by
  show (match cwNextAtCrossing z h with | some nxt => some nxt | none => cwNextInList zs h) = cwNextInList zs h
  rw [hnone]

/-- Base rotation `σ_ext` on `allHalfEdges rest ++ P`: CW turn on `rest`, identity on `P`. -/
def sigmaOf (rs : List Crossing) (h : HalfEdge) : HalfEdge :=
  (cwNextInList rs h).getD h

/-- Base component labeling: crossing `j` in `rs` gets `k + j`, port `i` in `P` gets `i`. -/
def comp0Aux (P : List HalfEdge) : List Crossing → Nat → HalfEdge → Nat
  | [], _, h => idxInList P 0 h
  | z :: zs, k, h => if (cwNextAtCrossing z h).isSome then k else comp0Aux P zs (k + 1) h

theorem cwNextAtCrossing_isSome_iff (z : Crossing) (h : HalfEdge) :
    (cwNextAtCrossing z h).isSome = true ↔ h ∈ allHalfEdges [z] := by
  unfold cwNextAtCrossing allHalfEdges
  simp only [List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases ccwHalfEdges z with ⟨h0, h1, h2, h3⟩
  dsimp only
  cases h0b : (h == h0) <;> cases h1b : (h == h1) <;> cases h2b : (h == h2) <;> cases h3b : (h == h3) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Option.isSome_some, Option.isSome_none]
  all_goals
    constructor
    · intro ht
      first | exact Or.inl (eq_of_beq h0b)
            | exact Or.inr (Or.inl (eq_of_beq h1b))
            | exact Or.inr (Or.inr (Or.inl (eq_of_beq h2b)))
            | exact Or.inr (Or.inr (Or.inr (eq_of_beq h3b)))
            | cases ht
    · rintro (rfl | rfl | rfl | rfl) <;>
      first | exact True.intro | rfl
            | (rw [he_beq_refl] at h0b; cases h0b)
            | (rw [he_beq_refl] at h1b; cases h1b)
            | (rw [he_beq_refl] at h2b; cases h2b)
            | (rw [he_beq_refl] at h3b; cases h3b)

theorem cwNextInList_some_of_mem : ∀ (rs : List Crossing) (h : HalfEdge),
    h ∈ allHalfEdges rs → ∃ v, cwNextInList rs h = some v
  | [], _, hm => by cases hm
  | z :: zs, h, hm => by
    unfold cwNextInList
    cases hc : cwNextAtCrossing z h with
    | some v => exact ⟨v, rfl⟩
    | none =>
      have hApp : allHalfEdges (z :: zs) = allHalfEdges [z] ++ allHalfEdges zs := by
        have h1 : z :: zs = [z] ++ zs := rfl; rw [h1, allHalfEdges_append]
      rcases List.mem_append.mp (hApp ▸ hm) with hZ | hR
      · have ht := (cwNextAtCrossing_isSome_iff z h).mpr hZ; rw [hc] at ht; cases ht
      · exact cwNextInList_some_of_mem zs h hR

theorem cwNextInList_none_of_not_mem : ∀ (rs : List Crossing) (h : HalfEdge),
    h ∉ allHalfEdges rs → cwNextInList rs h = none
  | [], _, _ => rfl
  | z :: zs, h, hnot => by
    unfold cwNextInList
    have hnotZ : h ∉ allHalfEdges [z] := fun hm =>
      hnot (mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) h hm)
    have hnotZs : h ∉ allHalfEdges zs := fun hm => by
      apply hnot
      change h ∈ allHalfEdges ([z] ++ zs)
      rw [allHalfEdges_append]; exact List.mem_append_right _ hm
    cases hc : cwNextAtCrossing z h with
    | none => exact cwNextInList_none_of_not_mem zs h hnotZs
    | some nxt =>
      have ht : (cwNextAtCrossing z h).isSome = true := by rw [hc]; rfl
      exact False.elim (hnotZ ((cwNextAtCrossing_isSome_iff z h).mp ht))

/-- Exact base properties of `sigmaOf rs` and `comp0Aux P rs k` on `allHalfEdges rs ++ P`! -/
theorem sigmaOf_base (P : List HalfEdge) :
    ∀ (rs : List Crossing) (k : Nat),
      NoDupList (allHalfEdges rs ++ P) → P.length ≤ k →
      IsBijOn (sigmaOf rs) (allHalfEdges rs ++ P) ∧
      cycCount (sigmaOf rs) (allHalfEdges rs ++ P) = rs.length + P.length ∧
      (∀ h ∈ allHalfEdges rs ++ P, comp0Aux P rs k (sigmaOf rs h) = comp0Aux P rs k h) ∧
      (∀ c, c ∈ (allHalfEdges rs ++ P).map (comp0Aux P rs k) ↔
        c < P.length ∨ (k ≤ c ∧ c < k + rs.length))
  | [], k, hnd, _ => by
    simp only [allHalfEdges, List.foldr_nil, List.nil_append, List.length_nil, Nat.zero_add, Nat.add_zero] at hnd ⊢
    have hId : ∀ h, sigmaOf [] h = h := fun _ => rfl
    have hBij : IsBijOn (sigmaOf []) P := ⟨hnd, fun x hx => hx, fun _ _ _ _ h => h⟩
    have hCyc : cycCount (sigmaOf []) P = P.length := by
      have aux : ∀ (xs : List HalfEdge), NoDupList xs → cycCount (sigmaOf []) xs = xs.length := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
          rintro ⟨hnot, hnd'⟩
          have hB : IsBijOn (sigmaOf []) (x :: rest) := ⟨⟨hnot, hnd'⟩, fun _ h => h, fun _ _ _ _ h => h⟩
          have ⟨_, hPeel⟩ := cycCount_peel_orbit hB (List.mem_cons_self ..)
          have hOrb := orbitList_mem_iff_reach hB (Nat.le_succ _) (List.mem_cons_self ..)
          have hFilt : (x :: rest).filter (fun y => !(orbitList (sigmaOf []) x ((x :: rest).length + 1) x [x]).contains y) = rest := by
            simp only [List.filter_cons]
            rw [List.contains_iff_mem.mpr ((hOrb x).mpr (orbitReach_refl _ x))]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have auxAll : ∀ (ys : List HalfEdge) (q : HalfEdge → Bool), (∀ y ∈ ys, q y = true) → ys.filter q = ys := by
              intro ys q hq; induction ys with
              | nil => rfl
              | cons u us ihu =>
                simp only [List.filter_cons, hq u (List.mem_cons_self ..), ite_true]
                exact congrArg (u :: ·) (ihu (fun w hw => hq w (List.mem_cons_of_mem u hw)))
            apply auxAll; intro y hy
            cases hc : (orbitList (sigmaOf []) x ((x :: rest).length + 1) x [x]).contains y
            · rfl
            · rcases (hOrb y).mp (List.contains_iff_mem.mp hc) with ⟨m, hm⟩
              have hIt : ∀ t, iter (sigmaOf []) t x = x := by
                intro t; induction t with | zero => rfl | succ t' iht => exact iht
              rw [hIt m] at hm; exact False.elim (hnot (hm ▸ hy))
          rw [hFilt] at hPeel
          rw [hPeel, ih hnd', List.length_cons]; omega
      exact aux P hnd
    refine ⟨hBij, hCyc, fun _ _ => rfl, fun c => ?_⟩
    constructor
    · intro hc
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      exact Or.inl (by have := idxInList_mem_bounds P 0 x hx; unfold comp0Aux; omega)
    · rintro (hlt | ⟨h1, h2⟩)
      · rcases idxInList_surj P 0 c hnd (Nat.zero_le c) (by omega) with ⟨x, hx, hEq⟩
        exact List.mem_map.mpr ⟨x, hx, hEq⟩
      · exact False.elim (by omega)
  | z :: zs, k, hnd, hPk => by
    have hApp : allHalfEdges (z :: zs) ++ P = allHalfEdges [z] ++ (allHalfEdges zs ++ P) := by
      have h1 : z :: zs = [z] ++ zs := rfl
      rw [h1, allHalfEdges_append, List.append_assoc]
    have hndSplit := nodup_append_split (allHalfEdges [z]) (allHalfEdges zs ++ P) (hApp ▸ hnd)
    rcases hndSplit with ⟨hndZ, hndRest, hDisjZ⟩
    have ⟨hBijR, hCycR, hConstR, hImgR⟩ := sigmaOf_base P zs (k + 1) hndRest (by omega)
    rcases hccw : ccwHalfEdges z with ⟨h0, h1, h2, h3⟩
    have hZList : allHalfEdges [z] = [h0, h1, h2, h3] := by
      unfold allHalfEdges; simp only [List.foldr_cons, List.foldr_nil, hccw]
    rw [hZList] at hndZ hDisjZ
    rcases hndZ with ⟨h0not, h1not, h2not, _, _⟩
    have h01 : h0 ≠ h1 := fun h => h0not (h ▸ List.mem_cons_self ..)
    have h02 : h0 ≠ h2 := fun h => h0not (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h03 : h0 ≠ h3 := fun h => h0not (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h12 : h1 ≠ h2 := fun h => h1not (h ▸ List.mem_cons_self ..)
    have h13 : h1 ≠ h3 := fun h => h1not (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h23 : h2 ≠ h3 := fun h => h2not (h ▸ List.mem_cons_self ..)
    have hNeBeq : ∀ u v : HalfEdge, u ≠ v → (u == v) = false := fun u v hne => by
      cases h : (u == v); rfl; exact False.elim (hne (eq_of_beq h))
    have hCw0 : cwNextAtCrossing z h0 = some h3 := by
      unfold cwNextAtCrossing; rw [hccw]; dsimp only; rw [beq_refl_pure]; rfl
    have hCw1 : cwNextAtCrossing z h1 = some h0 := by
      unfold cwNextAtCrossing; rw [hccw]; dsimp only; rw [hNeBeq h1 h0 h01.symm, beq_refl_pure]; rfl
    have hCw2 : cwNextAtCrossing z h2 = some h1 := by
      unfold cwNextAtCrossing; rw [hccw]; dsimp only
      rw [hNeBeq h2 h0 h02.symm, hNeBeq h2 h1 h12.symm, beq_refl_pure]; rfl
    have hCw3 : cwNextAtCrossing z h3 = some h2 := by
      unfold cwNextAtCrossing; rw [hccw]; dsimp only
      rw [hNeBeq h3 h0 h03.symm, hNeBeq h3 h1 h13.symm, hNeBeq h3 h2 h23.symm, beq_refl_pure]; rfl
    have hCwNone : ∀ u ∈ allHalfEdges zs ++ P, cwNextAtCrossing z u = none := by
      intro u hu
      cases hc : cwNextAtCrossing z u with
      | none => rfl
      | some w =>
        have ht : (cwNextAtCrossing z u).isSome = true := by rw [hc]; rfl
        have hm := (cwNextAtCrossing_isSome_iff z u).mp ht
        rw [hZList] at hm
        exact False.elim (hDisjZ u hm hu)
    have hSig0 : sigmaOf (z :: zs) h0 = h3 := by unfold sigmaOf cwNextInList; rw [hCw0]; rfl
    have hSig3 : sigmaOf (z :: zs) h3 = h2 := by unfold sigmaOf cwNextInList; rw [hCw3]; rfl
    have hSig2 : sigmaOf (z :: zs) h2 = h1 := by unfold sigmaOf cwNextInList; rw [hCw2]; rfl
    have hSig1 : sigmaOf (z :: zs) h1 = h0 := by unfold sigmaOf cwNextInList; rw [hCw1]; rfl
    have hSigRest : ∀ u ∈ allHalfEdges zs ++ P, sigmaOf (z :: zs) u = sigmaOf zs u := by
      intro u hu
      unfold sigmaOf; rw [cwNextInList_cons_none z zs u (hCwNone u hu)]
    have hBijAll : IsBijOn (sigmaOf (z :: zs)) (allHalfEdges (z :: zs) ++ P) := by
      refine ⟨hnd, ?_, ?_⟩
      · intro u hu
        rw [hApp, hZList] at hu ⊢
        rcases List.mem_append.mp hu with hZ | hR
        · rcases List.mem_cons.mp hZ with rfl | hZ'
          · rw [hSig0]; exact List.mem_append_left _ (by simp)
          · rcases List.mem_cons.mp hZ' with rfl | hZ''
            · rw [hSig1]; exact List.mem_append_left _ (by simp)
            · rcases List.mem_cons.mp hZ'' with rfl | hZ'''
              · rw [hSig2]; exact List.mem_append_left _ (by simp)
              · rcases List.mem_cons.mp hZ''' with rfl | hnil
                · rw [hSig3]; exact List.mem_append_left _ (by simp)
                · cases hnil
        · rw [hSigRest u hR]; exact List.mem_append_right _ (hBijR.2.1 u hR)
      · intro u hu v hv hEq
        rw [hApp, hZList] at hu hv
        have hNotInR : ∀ w ∈ ([h0, h1, h2, h3] : List HalfEdge), w ∉ allHalfEdges zs ++ P := hDisjZ
        rcases List.mem_append.mp hu with huZ | huR <;> rcases List.mem_append.mp hv with hvZ | hvR
        · rcases List.mem_cons.mp huZ with rfl | hu1 <;> rcases List.mem_cons.mp hvZ with rfl | hv1
          · rfl
          · rcases List.mem_cons.mp hv1 with rfl | hv2
            · rw [hSig0, hSig1] at hEq; exact False.elim (h03 hEq.symm)
            · rcases List.mem_cons.mp hv2 with rfl | hv3
              · rw [hSig0, hSig2] at hEq; exact False.elim (h13 hEq.symm)
              · rcases List.mem_cons.mp hv3 with rfl | hn
                · rw [hSig0, hSig3] at hEq; exact False.elim (h23 hEq.symm)
                · cases hn
          · rcases List.mem_cons.mp hu1 with rfl | hu2
            · rw [hSig1, hSig0] at hEq; exact False.elim (h03 hEq)
            · rcases List.mem_cons.mp hu2 with rfl | hu3
              · rw [hSig2, hSig0] at hEq; exact False.elim (h13 hEq)
              · rcases List.mem_cons.mp hu3 with rfl | hn
                · rw [hSig3, hSig0] at hEq; exact False.elim (h23 hEq)
                · cases hn
          · rcases List.mem_cons.mp hu1 with rfl | hu2 <;> rcases List.mem_cons.mp hv1 with rfl | hv2
            · rfl
            · rcases List.mem_cons.mp hv2 with rfl | hv3
              · rw [hSig1, hSig2] at hEq; exact False.elim (h01 hEq)
              · rcases List.mem_cons.mp hv3 with rfl | hn
                · rw [hSig1, hSig3] at hEq; exact False.elim (h02 hEq)
                · cases hn
            · rcases List.mem_cons.mp hu2 with rfl | hu3
              · rw [hSig2, hSig1] at hEq; exact False.elim (h01 hEq.symm)
              · rcases List.mem_cons.mp hu3 with rfl | hn
                · rw [hSig3, hSig1] at hEq; exact False.elim (h02 hEq.symm)
                · cases hn
            · rcases List.mem_cons.mp hu2 with rfl | hu3 <;> rcases List.mem_cons.mp hv2 with rfl | hv3
              · rfl
              · rcases List.mem_cons.mp hv3 with rfl | hn
                · rw [hSig2, hSig3] at hEq; exact False.elim (h12 hEq)
                · cases hn
              · rcases List.mem_cons.mp hu3 with rfl | hn
                · rw [hSig3, hSig2] at hEq; exact False.elim (h12 hEq.symm)
                · cases hn
              · rcases List.mem_cons.mp hu3 with rfl | hn1
                · rcases List.mem_cons.mp hv3 with rfl | hn2; rfl; cases hn2
                · cases hn1
        · rw [hSigRest v hvR] at hEq
          have hvImg := hBijR.2.1 v hvR
          have huImg : sigmaOf (z :: zs) u ∈ ([h0, h1, h2, h3] : List HalfEdge) := by
            rcases List.mem_cons.mp huZ with rfl | hu1
            · rw [hSig0]; simp
            · rcases List.mem_cons.mp hu1 with rfl | hu2
              · rw [hSig1]; simp
              · rcases List.mem_cons.mp hu2 with rfl | hu3
                · rw [hSig2]; simp
                · rcases List.mem_cons.mp hu3 with rfl | hn
                  · rw [hSig3]; simp
                  · cases hn
          exact False.elim (hNotInR _ huImg (hEq ▸ hvImg))
        · rw [hSigRest u huR] at hEq
          have huImg := hBijR.2.1 u huR
          have hvImg : sigmaOf (z :: zs) v ∈ ([h0, h1, h2, h3] : List HalfEdge) := by
            rcases List.mem_cons.mp hvZ with rfl | hv1
            · rw [hSig0]; simp
            · rcases List.mem_cons.mp hv1 with rfl | hv2
              · rw [hSig1]; simp
              · rcases List.mem_cons.mp hv2 with rfl | hv3
                · rw [hSig2]; simp
                · rcases List.mem_cons.mp hv3 with rfl | hn
                  · rw [hSig3]; simp
                  · cases hn
          exact False.elim (hNotInR _ hvImg (hEq.symm ▸ huImg))
        · rw [hSigRest u huR, hSigRest v hvR] at hEq
          exact hBijR.2.2 u huR v hvR hEq
    have h0Mem : h0 ∈ allHalfEdges (z :: zs) ++ P := by rw [hApp, hZList]; exact List.mem_append_left _ (List.mem_cons_self ..)
    have ⟨_, hPeel⟩ := cycCount_peel_orbit hBijAll h0Mem
    have hOrb0 := orbitList_mem_iff_reach hBijAll (Nat.le_succ _) h0Mem
    have hOrb0Iff : ∀ u, OrbitReach (sigmaOf (z :: zs)) h0 u ↔ u ∈ ([h0, h1, h2, h3] : List HalfEdge) := by
      intro u; constructor
      · rintro ⟨m, rfl⟩
        have aux : ∀ t, iter (sigmaOf (z :: zs)) t h0 ∈ ([h0, h1, h2, h3] : List HalfEdge) := by
          intro t; induction t with
          | zero => exact List.mem_cons_self ..
          | succ t' iht =>
            rw [iter_succ_right]
            rcases List.mem_cons.mp iht with h | hr
            · rw [h, hSig0]; simp
            · rcases List.mem_cons.mp hr with h | hr2
              · rw [h, hSig1]; simp
              · rcases List.mem_cons.mp hr2 with h | hr3
                · rw [h, hSig2]; simp
                · rcases List.mem_cons.mp hr3 with h | hn
                  · rw [h, hSig3]; simp
                  · cases hn
        exact aux m
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact orbitReach_refl _ _
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact ⟨3, by change sigmaOf (z :: zs) (sigmaOf (z :: zs) (sigmaOf (z :: zs) h0)) = _; rw [hSig0, hSig3, hSig2]⟩
          · rcases List.mem_cons.mp hm2 with rfl | hm3
            · exact ⟨2, by change sigmaOf (z :: zs) (sigmaOf (z :: zs) h0) = _; rw [hSig0, hSig3]⟩
            · rcases List.mem_cons.mp hm3 with rfl | hn
              · exact ⟨1, hSig0⟩
              · cases hn
    let orb0 := orbitList (sigmaOf (z :: zs)) h0 ((allHalfEdges (z :: zs) ++ P).length + 1) h0 [h0]
    have hFiltEq : (allHalfEdges (z :: zs) ++ P).filter (fun x => !orb0.contains x) =
        allHalfEdges zs ++ P := by
      rw [hApp, hZList, List.filter_append]
      have hLeft : ([h0, h1, h2, h3] : List HalfEdge).filter (fun x => !orb0.contains x) = [] := by
        have hIn : ∀ u ∈ ([h0, h1, h2, h3] : List HalfEdge), orb0.contains u = true :=
          fun u hu => List.contains_iff_mem.mpr ((hOrb0 u).mpr ((hOrb0Iff u).mpr hu))
        simp only [List.filter_cons, List.filter_nil, hIn h0 (by simp), hIn h1 (by simp),
          hIn h2 (by simp), hIn h3 (by simp), Bool.not_true, Bool.false_eq_true, ite_false]
      have hRight : (allHalfEdges zs ++ P).filter (fun x => !orb0.contains x) =
          allHalfEdges zs ++ P := by
        have auxAll : ∀ (ys : List HalfEdge) (q : HalfEdge → Bool), (∀ y ∈ ys, q y = true) → ys.filter q = ys := by
          intro ys q hq; induction ys with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.filter_cons, hq u (List.mem_cons_self ..), ite_true]
            exact congrArg (u :: ·) (ihu (fun w hw => hq w (List.mem_cons_of_mem u hw)))
        apply auxAll; intro u hu
        cases hc : orb0.contains u
        · rfl
        · exact False.elim (hDisjZ u ((hOrb0Iff u).mp ((hOrb0 u).mp (List.contains_iff_mem.mp hc))) hu)
      rw [hLeft, hRight, List.nil_append]
    have hCycAll : cycCount (sigmaOf (z :: zs)) (allHalfEdges (z :: zs) ++ P) = (z :: zs).length + P.length := by
      dsimp only [orb0] at hFiltEq
      rw [hPeel, hFiltEq, cycCount_congr_on (hFiltEq ▸ (cycCount_peel_orbit hBijAll h0Mem).1) hSigRest, hCycR]
      simp only [List.length_cons]; omega
    have hCompZ : ∀ u ∈ ([h0, h1, h2, h3] : List HalfEdge), comp0Aux P (z :: zs) k u = k := by
      intro u hu; unfold comp0Aux
      have ht : (cwNextAtCrossing z u).isSome = true := (cwNextAtCrossing_isSome_iff z u).mpr (hZList ▸ hu)
      rw [ht]; rfl
    have hCompR : ∀ u ∈ allHalfEdges zs ++ P, comp0Aux P (z :: zs) k u = comp0Aux P zs (k + 1) u := by
      intro u hu
      change (if (cwNextAtCrossing z u).isSome then k else comp0Aux P zs (k + 1) u) = comp0Aux P zs (k + 1) u
      rw [hCwNone u hu]; rfl
    refine ⟨hBijAll, hCycAll, ?_, ?_⟩
    · intro u hu
      rw [hApp, hZList] at hu
      rcases List.mem_append.mp hu with hZ | hR
      · rw [hCompZ u hZ]
        have huImg : sigmaOf (z :: zs) u ∈ ([h0, h1, h2, h3] : List HalfEdge) := by
          rcases List.mem_cons.mp hZ with rfl | h1'
          · rw [hSig0]; simp
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · rw [hSig1]; simp
            · rcases List.mem_cons.mp h2' with rfl | h3'
              · rw [hSig2]; simp
              · rcases List.mem_cons.mp h3' with rfl | hn
                · rw [hSig3]; simp
                · cases hn
        exact hCompZ _ huImg
      · rw [hSigRest u hR, hCompR u hR, hCompR _ (hBijR.2.1 u hR)]
        exact hConstR u hR
    · intro c; rw [hApp, hZList, List.map_append, List.mem_append]
      simp only [List.length_cons]
      constructor
      · rintro (hZ | hR)
        · rcases List.mem_map.mp hZ with ⟨u, hu, rfl⟩
          rw [hCompZ u hu]; exact Or.inr ⟨Nat.le_refl k, by omega⟩
        · rcases List.mem_map.mp hR with ⟨u, hu, rfl⟩
          rw [hCompR u hu]
          rcases (hImgR _).mp (List.mem_map.mpr ⟨u, hu, rfl⟩) with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨by omega, by omega⟩
      · rintro (hlt | ⟨h1, h2⟩)
        · rcases List.mem_map.mp ((hImgR c).mpr (Or.inl hlt)) with ⟨u, hu, hEq⟩
          exact Or.inr (List.mem_map.mpr ⟨u, hu, (hCompR u hu).trans hEq⟩)
        · dby_cases hck : c = k
          · subst hck
            exact Or.inl (List.mem_map.mpr ⟨h0, List.mem_cons_self .., hCompZ h0 (List.mem_cons_self ..)⟩)
          · rcases List.mem_map.mp ((hImgR c).mpr (Or.inr ⟨by omega, by omega⟩)) with ⟨u, hu, hEq⟩
            exact Or.inr (List.mem_map.mpr ⟨u, hu, (hCompR u hu).trans hEq⟩)

def rangeNat : Nat → List Nat
  | 0 => []
  | m + 1 => m :: rangeNat m

/-- Exact base component count: `numComps (comp0Aux P rs P.length) (allHalfEdges rs ++ P) = rs.length + P.length`. -/
theorem numComps_comp0Aux (P : List HalfEdge) (rs : List Crossing)
    (hnd : NoDupList (allHalfEdges rs ++ P)) :
    numComps (comp0Aux P rs P.length) (allHalfEdges rs ++ P) = rs.length + P.length := by
  have hImg := (sigmaOf_base P rs P.length hnd (Nat.le_refl _)).2.2.2
  have hImgSimple : ∀ c, c ∈ (allHalfEdges rs ++ P).map (comp0Aux P rs P.length) ↔ c < rs.length + P.length := by
    intro c; rw [hImg c]
    constructor
    · rintro (h1 | ⟨_, h2⟩) <;> omega
    · intro hlt
      dby_cases h : c < P.length
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩
  have hRangeSpec : ∀ n, NoDupList (rangeNat n) ∧ (rangeNat n).length = n ∧ (∀ c, c ∈ rangeNat n ↔ c < n) := by
    intro n; induction n with
    | zero => exact ⟨True.intro, rfl, fun c => ⟨(fun h => by cases h), (fun h => False.elim (Nat.not_lt_zero c h))⟩⟩
    | succ m ih =>
      rcases ih with ⟨hndM, hlenM, hmemM⟩
      refine ⟨⟨fun hm => Nat.lt_irrefl m ((hmemM m).mp hm), hndM⟩,
              by simp only [rangeNat, List.length_cons, hlenM],
              fun c => ?_⟩
      simp only [rangeNat, List.mem_cons, hmemM c]
      constructor
      · rintro (rfl | hlt) <;> omega
      · intro hlt
        dby_cases hcm : c = m
        · exact Or.inl hcm
        · exact Or.inr (by omega)
  rcases hRangeSpec (rs.length + P.length) with ⟨hndR, hlenR, hmemR⟩
  unfold numComps
  have hle1 : (dedupNat ((allHalfEdges rs ++ P).map (comp0Aux P rs P.length))).length ≤ (rangeNat (rs.length + P.length)).length :=
    nodup_length_le _ _ (dedupNat_nodup _) hndR (fun c hc => (hmemR c).mpr ((hImgSimple c).mp ((dedupNat_mem_iff _ c).mp hc)))
  have hle2 : (rangeNat (rs.length + P.length)).length ≤ (dedupNat ((allHalfEdges rs ++ P).map (comp0Aux P rs P.length))).length :=
    nodup_length_le _ _ hndR (dedupNat_nodup _) (fun c hc => (dedupNat_mem_iff _ c).mpr ((hImgSimple c).mpr ((hmemR c).mp hc)))
  omega

/-! ### 4.1 1-Component `nextArc` Bijection & Full Reachability -/

def nextArcFn (xs : List Crossing) (e : Nat) : Nat :=
  (nextArc xs e).getD e

theorem nextArc_total_of_mem : ∀ (xs : List Crossing) (e : Nat),
    e ∈ inArcs xs → ∃ e', nextArc xs e = some e' ∧ e' ∈ outArcs xs
  | [], _, hm => by cases hm
  | x :: rest, e, hm => by
    simp only [inArcs, outArcs, List.foldr_cons, List.mem_cons] at hm ⊢
    unfold nextArc
    cases h1 : (x.inUnder == e)
    · cases h2 : (x.inOver == e)
      · simp only [Bool.false_eq_true, ite_false]
        rcases hm with rfl | rfl | hr
        · rw [beq_refl_pure] at h1; cases h1
        · rw [beq_refl_pure] at h2; cases h2
        · rcases nextArc_total_of_mem rest e hr with ⟨e', hne, hout⟩
          exact ⟨e', hne, Or.inr (Or.inr hout)⟩
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact ⟨x.outOver, rfl, Or.inr (Or.inl rfl)⟩
    · simp only [ite_true]
      exact ⟨x.outUnder, rfl, Or.inl rfl⟩

theorem nextArc_inj_of_nodup : ∀ (xs : List Crossing),
    nodupNat (inArcs xs) = true → nodupNat (outArcs xs) = true →
    ∀ e₁ e₂ e', nextArc xs e₁ = some e' → nextArc xs e₂ = some e' → e₁ = e₂
  | [], _, _, _, _, _, h1, _ => by cases h1
  | x :: rest, hni, hno, e₁, e₂, e', h1, h2 => by
    simp only [inArcs, outArcs, List.foldr_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hni hno
    rcases hno with ⟨hno1, hno2, hnoR⟩
    rcases hni with ⟨_, _, hniR⟩
    have hOutNe : x.outUnder ≠ x.outOver := fun heq => by
      have hm : x.outUnder ∈ x.outOver :: outArcs rest := heq ▸ List.mem_cons_self ..
      have hc := List.contains_iff_mem.mpr hm; dsimp only [outArcs] at hc; rw [hc] at hno1; cases hno1
    have hNotR1 : x.outUnder ∉ outArcs rest := fun hm => by
      have hc := List.contains_iff_mem.mpr (List.mem_cons_of_mem x.outOver hm)
      dsimp only [outArcs] at hc; rw [hc] at hno1; cases hno1
    have hNotR2 : x.outOver ∉ outArcs rest := fun hm => by
      have hc := List.contains_iff_mem.mpr hm; dsimp only [outArcs] at hc; rw [hc] at hno2; cases hno2
    have hMemOut : ∀ u v, nextArc rest u = some v → v ∈ outArcs rest := by
      have aux : ∀ (zs : List Crossing) (u v : Nat), nextArc zs u = some v → v ∈ outArcs zs := by
        intro zs u v; induction zs with
        | nil => intro h; cases h
        | cons z zr ih =>
          intro h; unfold nextArc at h
          cases hu1 : (z.inUnder == u)
          · rw [hu1] at h; simp only [Bool.false_eq_true, ite_false] at h
            cases hu2 : (z.inOver == u)
            · rw [hu2] at h; simp only [Bool.false_eq_true, ite_false] at h
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))
            · rw [hu2] at h; simp only [ite_true, Option.some.injEq] at h
              subst h; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [hu1] at h; simp only [ite_true, Option.some.injEq] at h
            subst h; exact List.mem_cons_self ..
      exact aux rest
    unfold nextArc at h1 h2
    cases a1 : (x.inUnder == e₁) <;> cases b1 : (x.inOver == e₁) <;>
    cases a2 : (x.inUnder == e₂) <;> cases b2 : (x.inOver == e₂) <;>
      simp only [a1, b1, a2, b2, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h1 h2
    all_goals
      first
      | exact (eq_of_beq a1).symm.trans (eq_of_beq a2)
      | exact (eq_of_beq b1).symm.trans (eq_of_beq b2)
      | (subst h1; exact False.elim (hOutNe h2))
      | (subst h1; exact False.elim (hOutNe h2.symm))
      | (subst h1; exact False.elim (hNotR1 (hMemOut _ _ h2)))
      | (subst h1; exact False.elim (hNotR2 (hMemOut _ _ h2)))
      | (subst h2; exact False.elim (hNotR1 (hMemOut _ _ h1)))
      | (subst h2; exact False.elim (hNotR2 (hMemOut _ _ h1)))
      | exact nextArc_inj_of_nodup rest hniR hnoR e₁ e₂ e' h1 h2

theorem nodupList_of_nodupNat : ∀ (l : List Nat), nodupNat l = true → NoDupList l
  | [], _ => True.intro
  | a :: as, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1,
      nodupList_of_nodupNat as h.2⟩

theorem valid_nextArcFn_isBijOn (D : Diagram) (hV : D.Valid) :
    IsBijOn (nextArcFn D.xs) (inArcs D.xs) := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil => exact ⟨True.intro, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons x0 rest =>
    have hV' := hV
    simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true] at hV'
    have hni := hV'.1.1.1.1
    have hno := hV'.1.1.1.2
    refine ⟨nodupList_of_nodupNat _ hni, ?_, ?_⟩
    · intro e he
      rcases nextArc_total_of_mem (x0 :: rest) e he with ⟨e', hne, hout⟩
      unfold nextArcFn; rw [hne]
      exact (valid_in_iff_out ⟨x0 :: rest⟩ hV e').mpr hout
    · intro e₁ he₁ e₂ he₂ hEq
      rcases nextArc_total_of_mem (x0 :: rest) e₁ he₁ with ⟨e1', hne1, _⟩
      rcases nextArc_total_of_mem (x0 :: rest) e₂ he₂ with ⟨e2', hne2, _⟩
      unfold nextArcFn at hEq; rw [hne1, hne2] at hEq
      dsimp only [Option.getD] at hEq
      exact nextArc_inj_of_nodup (x0 :: rest) hni hno e₁ e₂ e1' hne1 (hEq ▸ hne2)

theorem traceComponentLen_no_early_hit (xs : List Crossing) (start : Nat)
    (hTot : ∀ e ∈ inArcs xs, ∃ e', nextArc xs e = some e' ∧ e' ∈ inArcs xs) :
    ∀ (fuel : Nat) (cur : Nat) (steps m : Nat),
      cur ∈ inArcs xs →
      traceComponentLen xs start fuel cur steps = m →
      steps < m →
      ∀ j, 1 ≤ j → j < m - steps → iter (nextArcFn xs) j cur ≠ start
  | 0, _, steps, m, _, htr, hlt => by
    unfold traceComponentLen at htr; exact False.elim (by omega)
  | fuel + 1, cur, steps, m, hcur, htr, hlt => by
    unfold traceComponentLen at htr
    rcases hTot cur hcur with ⟨nxt, hnx, hnxtIn⟩
    rw [hnx] at htr; dsimp only at htr
    have hFn : nextArcFn xs cur = nxt := by unfold nextArcFn; rw [hnx]; rfl
    cases hEqS : (nxt == start)
    · rw [hEqS] at htr; simp only [Bool.false_eq_true, ite_false] at htr
      have hne1 : nxt ≠ start := fun h => by rw [h, beq_refl_pure] at hEqS; cases hEqS
      intro j hj1 hjl
      cases j with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hj1)
      | succ j' =>
        change iter (nextArcFn xs) j' (nextArcFn xs cur) ≠ start
        rw [hFn]
        cases j' with
        | zero => exact hne1
        | succ j'' =>
          exact traceComponentLen_no_early_hit xs start hTot fuel nxt (steps + 1) m hnxtIn htr
            (by omega) (j'' + 1) (Nat.succ_le_succ (Nat.zero_le j'')) (by omega)
    · rw [hEqS] at htr; simp only [ite_true] at htr
      intro j hj1 hjl; exact False.elim (by omega)

theorem inArcs_length : ∀ (xs : List Crossing), (inArcs xs).length = 2 * xs.length
  | [] => rfl
  | x :: rest => by
    have ih := inArcs_length rest
    simp only [inArcs, List.foldr_cons, List.length_cons] at ih ⊢; omega

/-- **1-Component Full Reachability:** in ANY valid nonempty diagram `D`, every arc in `inArcs D.xs`
    is `nextArcFn`-reachable from every other arc in `inArcs D.xs`! -/
theorem valid_nextArc_all_reach (x0 : Crossing) (rest : List Crossing)
    (hV : (⟨x0 :: rest⟩ : Diagram).Valid) :
    ∀ e₁ ∈ inArcs (x0 :: rest), ∀ e₂ ∈ inArcs (x0 :: rest), OrbitReach (nextArcFn (x0 :: rest)) e₁ e₂ := by
  let xs := x0 :: rest
  have hBij := valid_nextArcFn_isBijOn ⟨xs⟩ hV
  have hV' := hV
  simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true, beq_iff_eq] at hV'
  have hTrace : traceComponentLen xs x0.a (2 * xs.length + 1) x0.a 0 = 2 * xs.length := hV'.1.2
  have hStart : x0.a ∈ inArcs xs := List.mem_cons_self ..
  have hTot : ∀ e ∈ inArcs xs, ∃ e', nextArc xs e = some e' ∧ e' ∈ inArcs xs := fun e he => by
    rcases nextArc_total_of_mem xs e he with ⟨e', hne, hout⟩
    exact ⟨e', hne, (valid_in_iff_out ⟨xs⟩ hV e').mpr hout⟩
  have hNoEarly := traceComponentLen_no_early_hit xs x0.a hTot (2 * xs.length + 1) x0.a 0 (2 * xs.length)
    hStart hTrace (by simp [xs])
  have hNoDupIter : NoDupList (iterList (nextArcFn xs) x0.a (2 * xs.length)) := by
    cases hd : hasDup (iterList (nextArcFn xs) x0.a (2 * xs.length))
    · exact nodup_of_hasDup_false _ hd
    · rcases iterList_hasDup_true (nextArcFn xs) (2 * xs.length) x0.a hd with ⟨i, j, hij, hjk, hEq⟩
      have hadd : iter (nextArcFn xs) j x0.a = iter (nextArcFn xs) i (iter (nextArcFn xs) (j - i) x0.a) := by
        rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hij)]
      rw [hadd] at hEq
      have hRet := (iter_inj hBij i hStart (iter_mem hBij (j - i) hStart) hEq).symm
      exact False.elim (hNoEarly (j - i) (by omega) (by omega) hRet)
  have hReachFromStart : ∀ e ∈ inArcs xs, OrbitReach (nextArcFn xs) x0.a e := by
    intro e he
    cases hc : (iterList (nextArcFn xs) x0.a (2 * xs.length)).contains e
    · have hndE : NoDupList (e :: iterList (nextArcFn xs) x0.a (2 * xs.length)) :=
        ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; cases hc), hNoDupIter⟩
      have hSub : ∀ u ∈ e :: iterList (nextArcFn xs) x0.a (2 * xs.length), u ∈ inArcs xs := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hr
        · exact he
        · rcases (iterList_mem_iff _ _ _ _).mp hr with ⟨i, _, rfl⟩
          exact iter_mem hBij i hStart
      have hLe := nodup_length_le _ (inArcs xs) hndE hBij.1 hSub
      rw [List.length_cons, iterList_length, inArcs_length] at hLe
      exact False.elim (by omega)
    · rcases (iterList_mem_iff _ _ _ _).mp (List.contains_iff_mem.mp hc) with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  intro e₁ he₁ e₂ he₂
  exact orbitReach_trans (orbitReach_symm hBij hStart (hReachFromStart e₁ he₁)) (hReachFromStart e₂ he₂)

/-- Helper: if `e ∈ inArcs rest` and `nextArc rest e = some e'`, then `(e, false)` and `(e', true)`
    lie in the SAME `sigmaOf rest`-orbit (belong to the same crossing `z ∈ rest`)! -/
theorem nextArc_same_crossing_orbit :
    ∀ (rs : List Crossing) (e e' : Nat),
      NoDupList (allHalfEdges rs) →
      nextArc rs e = some e' →
      OrbitReach (sigmaOf rs) (e, false) (e', true)
  | [], _, _, _, h => by cases h
  | z :: zs, e, e', hnd, h => by
    have hApp : allHalfEdges (z :: zs) = allHalfEdges [z] ++ allHalfEdges zs := by
      have h1 : z :: zs = [z] ++ zs := rfl; rw [h1, allHalfEdges_append]
    have ⟨hndZ, hndZs, hDisj⟩ := nodup_append_split (allHalfEdges [z]) (allHalfEdges zs) (hApp ▸ hnd)
    rcases z with ⟨a, b, c, d, pos⟩
    unfold nextArc at h
    have hStepZ : ∀ u v, cwNextAtCrossing ⟨a, b, c, d, pos⟩ u = some v →
        sigmaOf (⟨a, b, c, d, pos⟩ :: zs) u = v := fun u v hc => by
      unfold sigmaOf cwNextInList; rw [hc]; rfl
    have hNe : ∀ u v : HalfEdge, u ≠ v → (u == v) = false := fun u v hne => by
      cases hq : (u == v); rfl; exact False.elim (hne (eq_of_beq hq))
    cases hu1 : ((⟨a, b, c, d, pos⟩ : Crossing).inUnder == e)
    · rw [hu1] at h; simp only [Bool.false_eq_true, ite_false] at h
      cases hu2 : ((⟨a, b, c, d, pos⟩ : Crossing).inOver == e)
      · rw [hu2] at h; simp only [Bool.false_eq_true, ite_false] at h
        have ih := nextArc_same_crossing_orbit zs e e' hndZs h
        have hMemZs : (e, false) ∈ allHalfEdges zs := by
          have aux : ∀ (ws : List Crossing) (u v : Nat), nextArc ws u = some v → (u, false) ∈ allHalfEdges ws := by
            intro ws u v; induction ws with
            | nil => intro hn; cases hn
            | cons w wr ihw =>
              intro hn; unfold nextArc at hn
              rcases w with ⟨wa, wb, wc, wd, wpos⟩
              cases wpos <;> simp only [Crossing.inUnder, Crossing.inOver, Bool.false_eq_true, ite_false, ite_true] at hn
              · cases h1' : (wa == u)
                · rw [h1'] at hn; simp only [Bool.false_eq_true, ite_false] at hn
                  cases h2' : (wb == u)
                  · rw [h2'] at hn; simp only [Bool.false_eq_true, ite_false] at hn
                    have := ihw hn; simp only [allHalfEdges, List.foldr_cons, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr this)))
                  · rw [← eq_of_beq h2']; simp [allHalfEdges, ccwHalfEdges]
                · rw [← eq_of_beq h1']; simp [allHalfEdges, ccwHalfEdges]
              · cases h1' : (wa == u)
                · rw [h1'] at hn; simp only [Bool.false_eq_true, ite_false] at hn
                  cases h2' : (wd == u)
                  · rw [h2'] at hn; simp only [Bool.false_eq_true, ite_false] at hn
                    have := ihw hn; simp only [allHalfEdges, List.foldr_cons, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr this)))
                  · rw [← eq_of_beq h2']; simp [allHalfEdges, ccwHalfEdges]
                · rw [← eq_of_beq h1']; simp [allHalfEdges, ccwHalfEdges]
          exact aux zs e e' h
        have hBijZs := (sigmaOf_base [] zs 0 (by simpa using hndZs) (Nat.zero_le 0)).1
        rw [List.append_nil] at hBijZs
        rcases ih with ⟨k, hk⟩
        have hAgree : ∀ m u, u ∈ allHalfEdges zs →
            iter (sigmaOf (⟨a, b, c, d, pos⟩ :: zs)) m u = iter (sigmaOf zs) m u := by
          intro m; induction m with
          | zero => intro _ _; rfl
          | succ m' ihm =>
            intro u hu
            change iter (sigmaOf (⟨a, b, c, d, pos⟩ :: zs)) m' (sigmaOf (⟨a, b, c, d, pos⟩ :: zs) u) =
              iter (sigmaOf zs) m' (sigmaOf zs u)
            have hNone : cwNextAtCrossing ⟨a, b, c, d, pos⟩ u = none := by
              cases hc : cwNextAtCrossing ⟨a, b, c, d, pos⟩ u with
              | none => rfl
              | some _ =>
                have ht : (cwNextAtCrossing ⟨a, b, c, d, pos⟩ u).isSome = true := by rw [hc]; rfl
                exact False.elim (hDisj u ((cwNextAtCrossing_isSome_iff _ u).mp ht) hu)
            have hEq1 : sigmaOf (⟨a, b, c, d, pos⟩ :: zs) u = sigmaOf zs u := by
              unfold sigmaOf; rw [cwNextInList_cons_none _ zs u hNone]
            rw [hEq1]
            exact ihm (sigmaOf zs u) (hBijZs.2.1 u hu)
        exact ⟨k, (hAgree k (e, false) hMemZs).trans hk⟩
      · rw [hu2] at h; simp only [ite_true, Option.some.injEq] at h
        subst h
        have hEqE := eq_of_beq hu2
        cases pos <;> (
          simp only [Crossing.inOver, Crossing.outOver, Bool.false_eq_true, ite_false, ite_true] at hEqE ⊢
          subst hEqE
          simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hndZ
          rcases hndZ with ⟨h0n, h1n, h2n, _, _⟩)
        ·
          have hba : (b, false) ≠ (a, false) := fun heq => h0n (heq.symm ▸ List.mem_cons_self ..)
          have hs1 : sigmaOf (⟨a, b, c, d, false⟩ :: zs) (b, false) = (a, false) :=
            hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [Bool.false_eq_true, ite_false, hNe _ _ hba, beq_refl_pure]; rfl)
          have hs2 : sigmaOf (⟨a, b, c, d, false⟩ :: zs) (a, false) = (d, true) :=
            hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [Bool.false_eq_true, ite_false, beq_refl_pure]; rfl)
          exact ⟨2, by change sigmaOf _ (sigmaOf _ (b, false)) = (d, true); rw [hs1, hs2]⟩
        ·
          have hda : (d, false) ≠ (a, false) := fun heq => h0n (heq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          have hdb : (d, false) ≠ (b, true) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
          have hdc : (d, false) ≠ (c, true) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
          have hca : (c, true) ≠ (a, false) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
          have hcb : (c, true) ≠ (b, true) := fun heq => h1n (heq.symm ▸ List.mem_cons_self ..)
          have hs1 : sigmaOf (⟨a, b, c, d, true⟩ :: zs) (d, false) = (c, true) :=
            hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [ite_true, hNe _ _ hda, hNe _ _ hdb, hNe _ _ hdc, beq_refl_pure]; rfl)
          have hs2 : sigmaOf (⟨a, b, c, d, true⟩ :: zs) (c, true) = (b, true) :=
            hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [ite_true, hNe _ _ hca, hNe _ _ hcb, beq_refl_pure]; rfl)
          exact ⟨2, by change sigmaOf _ (sigmaOf _ (d, false)) = (b, true); rw [hs1, hs2]⟩
    · rw [hu1] at h; simp only [ite_true, Option.some.injEq] at h
      subst h
      have hEqE := eq_of_beq hu1
      simp only [Crossing.inUnder, Crossing.outUnder] at hEqE ⊢
      subst hEqE
      cases pos <;> (
        simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hndZ
        rcases hndZ with ⟨h0n, h1n, h2n, _, _⟩)
      ·
        have hda : (d, true) ≠ (a, false) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
        have hdb : (d, true) ≠ (b, false) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
        have hdc : (d, true) ≠ (c, true) := fun heq => h2n (heq.symm ▸ List.mem_cons_self ..)
        have hs1 : sigmaOf (⟨a, b, c, d, false⟩ :: zs) (a, false) = (d, true) :=
          hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [Bool.false_eq_true, ite_false, beq_refl_pure]; rfl)
        have hs2 : sigmaOf (⟨a, b, c, d, false⟩ :: zs) (d, true) = (c, true) :=
          hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [Bool.false_eq_true, ite_false, hNe _ _ hda, hNe _ _ hdb, hNe _ _ hdc, beq_refl_pure]; rfl)
        exact ⟨2, by change sigmaOf _ (sigmaOf _ (a, false)) = (c, true); rw [hs1, hs2]⟩
      ·
        have hda : (d, false) ≠ (a, false) := fun heq => h0n (heq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hdb : (d, false) ≠ (b, true) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
        have hdc : (d, false) ≠ (c, true) := fun heq => Bool.noConfusion (Prod.mk.inj heq).2
        have hs1 : sigmaOf (⟨a, b, c, d, true⟩ :: zs) (a, false) = (d, false) :=
          hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [ite_true, he_beq_refl])
        have hs2 : sigmaOf (⟨a, b, c, d, true⟩ :: zs) (d, false) = (c, true) :=
          hStepZ _ _ (by unfold cwNextAtCrossing ccwHalfEdges; simp only [ite_true, hNe _ _ hda, hNe _ _ hdb, hNe _ _ hdc, beq_refl_pure]; rfl)
        exact ⟨2, by change sigmaOf _ (sigmaOf _ (a, false)) = (c, true); rw [hs1, hs2]⟩

end ExtDecomp

/-! ## Section 5: Main Theorem `r3_valid_implies_planar` (Zero Choice, Zero Sorry, Zero Mathlib!) -/

section MainTheorem

/-- Helper: exact `faceCount` decomposition of a non-planar R3 tangle `xs = x1 :: x2 :: x3 :: rest`
    into `F_int + cycCount (pT ∘ P_rest_nat) idx6`! -/
theorem r3_nonplanar_faceCount_split
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    {topE midE botE tIn tOut mIn mOut bIn bOut : Nat}
    {tOrd mOrd bOrd pTM pTB pMB : Bool}
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (_hFT : freshIn topE rest = true) (_hFM : freshIn midE rest = true) (_hFB : freshIn botE rest = true)
    (hNP : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = false) :
    let xsX := xTM :: xTB :: xMB :: rest
    let cVal := r3CanonVal tIn tOut mIn mOut bIn bOut topE midE botE
    let dec := decHE cVal
    let P6 := canonPorts.map dec
    let L_ext := allHalfEdges rest ++ P6
    let f_ext : HalfEdge → HalfEdge := fun h => sigmaOf rest (h.1, !h.2)
    let inP6 : HalfEdge → Bool := fun h => P6.contains h
    let P_rest := inducedReturn f_ext inP6 (L_ext.length + 1)
    let P_nat : Nat → Nat := fun i => idxInList P6 0 (P_rest (dec (canonPort i)))
    let reachesP6 : HalfEdge → Bool := fun h => (orbitList f_ext h (L_ext.length + 1) h [h]).any inP6
    let B_ext := L_ext.filter (fun h => !reachesP6 h)
    IsBijOn f_ext L_ext →
    (∀ h ∈ L_ext, (h.1, !h.2) ∈ L_ext) →
    NoDupList (allHalfEdges rest ++ P6) →
    (∀ h, h ∈ allHalfEdges xsX ↔ h ∈ L_ext ∨ h ∈ canonInts.map dec) →
    (∀ h ∈ L_ext, h ∉ canonInts.map dec) →
    faceCount ⟨xsX⟩ = cycCount f_ext B_ext + cycCount (fun i => pXFn tOrd mOrd bOrd pTM pTB pMB (P_nat i)) idx6 := by
  intro xsX cVal dec P6 L_ext f_ext inP6 P_rest P_nat reachesP6 B_ext
    hBijExt hOppExt hndExt hMemX hDisjInt
  have hChk := checkOneTuple_true tOrd mOrd bOrd pTM pTB pMB
  unfold checkOneTuple at hChk
  rw [hNP] at hChk; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hMemC, hTracesC⟩, hCovC⟩, hBijC⟩, _⟩, _⟩
  have hxsC := isR3Triangle_eq_map_canon hR3
  have hxsXApp : xsX = (canonX tOrd mOrd bOrd pTM pTB pMB).map (Crossing.mapLabels cVal) ++ rest := by
    change [xTM, xTB, xMB] ++ rest = _; rw [hxsC]
  have hndX := nodup_allHalfEdges_of_valid ⟨xsX⟩ hVX
  have hndT : NoDupList (allHalfEdges ((canonX tOrd mOrd bOrd pTM pTB pMB).map (Crossing.mapLabels cVal))) := by
    have h1 := hndX
    rw [hxsXApp, allHalfEdges_append] at h1
    exact (nodup_append_split _ _ h1).1
  have hndRestP6 := nodup_append_split (allHalfEdges rest) P6 hndExt
  have hndP6 : NoDupList P6 := hndRestP6.2.1
  have hDisjRestP6 : ∀ h, h ∈ allHalfEdges rest → h ∉ P6 := hndRestP6.2.2
  have hDecInjC : ∀ u ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB),
      ∀ v ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB), dec u = dec v → u = v := by
    have hnd' : NoDupList ((allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB)).map dec) := by
      rw [← allHalfEdges_mapLabels]; exact hndT
    exact inj_of_nodup_map dec _ hnd'
  have hAllCanonMem : ∀ h ∈ canonPorts ++ canonInts, h ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB) :=
    fun h hm => List.contains_iff_mem.mp (List.all_eq_true.mp hMemC h hm)
  have hIntInC : ∀ h, isCanonInt h = true → (h.1, !h.2) ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB) := by
    intro h hci
    have hmem : (h.1, !h.2) ∈ canonInts := by
      rcases h with ⟨e, fl⟩; unfold isCanonInt at hci; dsimp only at hci
      simp only [Bool.or_eq_true, beq_iff_eq] at hci
      rcases hci with (rfl | rfl) | rfl <;> cases fl <;> simp [canonInts]
    exact hAllCanonMem _ (List.mem_append_right _ hmem)
  have hPortInj : ∀ i ∈ idx6, ∀ j ∈ idx6, dec (canonPort i) = dec (canonPort j) → i = j := by
    intro i hi j hj hEq
    have hCEq := hDecInjC (canonPort i) (hAllCanonMem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
      (canonPort j) (hAllCanonMem _ (List.mem_append_left _ (List.mem_map_of_mem hj))) hEq
    simp only [idx6, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hCEq
  have hIdxPort : ∀ i ∈ idx6, idxInList P6 0 (dec (canonPort i)) = i := by
    intro i hi
    have hNe : ∀ a b, a ∈ idx6 → b ∈ idx6 → a ≠ b → (dec (canonPort a) == dec (canonPort b)) = false :=
      fun a b ha hb hne => by cases h : (dec (canonPort a) == dec (canonPort b)); rfl; exact False.elim (hne (hPortInj a ha b hb (eq_of_beq h)))
    simp only [idx6, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (
      unfold P6 canonPorts idx6
      simp only [List.map_cons, List.map_nil, idxInList]
      repeat first
        | rw [beq_refl_pure]; simp only [ite_true]
        | (rw [hNe _ _ (by decide) (by decide) (by decide)]; simp only [Bool.false_eq_true, ite_false]))
  have hPortOfIdx : ∀ p ∈ P6, ∃ i ∈ idx6, p = dec (canonPort i) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  have hAgreeStep : ∀ u ∈ L_ext, f_ext u ∉ P6 → faceFn xsX u = f_ext u := by
    intro u hu hfNotP
    have hopp : (u.1, !u.2) ∈ L_ext := hOppExt u hu
    have hoppRest : (u.1, !u.2) ∈ allHalfEdges rest := by
      rcases List.mem_append.mp hopp with hR | hP
      · exact hR
      · have hNone := cwNextInList_none_of_not_mem rest (u.1, !u.2) (fun hm => hDisjRestP6 _ hm hP)
        have hEq : f_ext u = (u.1, !u.2) := by unfold f_ext sigmaOf; rw [hNone]; rfl
        exact False.elim (hfNotP (hEq ▸ hP))
    have hNotT : (u.1, !u.2) ∉ allHalfEdges [xTM, xTB, xMB] := by
      have h1 := hndX
      change NoDupList (allHalfEdges ([xTM, xTB, xMB] ++ rest)) at h1
      rw [allHalfEdges_append] at h1
      exact fun hm => (nodup_append_split _ _ h1).2.2 _ hm hoppRest
    have hNoneC : ∀ z, z ∈ ([xTM, xTB, xMB] : List Crossing) → cwNextAtCrossing z (u.1, !u.2) = none := by
      intro z hz
      cases hc : cwNextAtCrossing z (u.1, !u.2) with
      | none => rfl
      | some _ =>
        have ht : (cwNextAtCrossing z (u.1, !u.2)).isSome = true := by rw [hc]; rfl
        exact False.elim (hNotT (mem_allHalfEdges_of_mem_xs hz _ ((cwNextAtCrossing_isSome_iff z _).mp ht)))
    have hCwEq : cwNextInList xsX (u.1, !u.2) = cwNextInList rest (u.1, !u.2) := by
      change cwNextInList (xTM :: xTB :: xMB :: rest) (u.1, !u.2) = _
      rw [cwNextInList_cons_none xTM _ _ (hNoneC xTM (by simp)),
          cwNextInList_cons_none xTB _ _ (hNoneC xTB (by simp)),
          cwNextInList_cons_none xMB _ _ (hNoneC xMB (by simp))]
    rcases cwNextInList_some_of_mem rest (u.1, !u.2) hoppRest with ⟨v, hv⟩
    unfold faceFn faceStep f_ext sigmaOf
    rw [hCwEq, hv]; rfl
  have hReachesIff : ∀ h ∈ L_ext, reachesP6 h = true ↔ ∃ p ∈ P6, OrbitReach f_ext p h := by
    intro h hh
    unfold reachesP6
    rw [List.any_eq_true]
    have hOrb := orbitList_mem_iff_reach hBijExt (Nat.le_succ _) hh
    constructor
    · rintro ⟨p, hpOrb, hpIn⟩
      exact ⟨p, List.contains_iff_mem.mp hpIn, orbitReach_symm hBijExt hh ((hOrb p).mp hpOrb)⟩
    · rintro ⟨p, hpP, hpr⟩
      have hpL : p ∈ L_ext := List.mem_append_right _ hpP
      exact ⟨p, (hOrb p).mpr (orbitReach_symm hBijExt hpL hpr), List.contains_iff_mem.mpr hpP⟩
  have hReachesInv : ∀ h ∈ L_ext, reachesP6 (f_ext h) = reachesP6 h := by
    intro h hh
    cases h1 : reachesP6 (f_ext h) <;> cases h2 : reachesP6 h
    · rfl
    · rcases (hReachesIff h hh).mp h2 with ⟨p, hp, hpr⟩
      have ht := (hReachesIff (f_ext h) (hBijExt.2.1 h hh)).mpr ⟨p, hp, orbitReach_trans hpr ⟨1, rfl⟩⟩
      rw [ht] at h1; cases h1
    · rcases (hReachesIff (f_ext h) (hBijExt.2.1 h hh)).mp h1 with ⟨p, hp, hpr⟩
      have ht := (hReachesIff h hh).mpr ⟨p, hp, orbitReach_trans hpr (orbitReach_symm hBijExt hh ⟨1, rfl⟩)⟩
      rw [ht] at h2; cases h2
    · rfl
  have hBijX := valid_faceFn_isBijOn ⟨xsX⟩ hVX
  have hSplitExt := cycCount_split_closed hBijExt reachesP6 hReachesInv
  have hBijBext : IsBijOn f_ext B_ext := hSplitExt.2.1
  have hBextAgree : ∀ h ∈ B_ext, faceFn xsX h = f_ext h := by
    intro h hh
    have ⟨hhL, hhNot⟩ := List.mem_filter.mp hh
    simp only [Bool.not_eq_true'] at hhNot
    apply hAgreeStep h hhL
    intro hfP
    have ht := (hReachesIff h hhL).mpr ⟨f_ext h, hfP, orbitReach_symm hBijExt hhL ⟨1, rfl⟩⟩
    rw [ht] at hhNot; cases hhNot
  let inBext : HalfEdge → Bool := fun h => B_ext.contains h
  have hInBextInv : ∀ h ∈ allHalfEdges xsX, inBext (faceFn xsX h) = inBext h := by
    intro h hh
    cases h1 : inBext h
    · cases h2 : inBext (faceFn xsX h)
      · rfl
      · have hyB : faceFn xsX h ∈ B_ext := List.contains_iff_mem.mp h2
        rcases bij_has_period hBijBext hyB with ⟨per, hper1, _, hperEq⟩
        let prev := iter f_ext (per - 1) (faceFn xsX h)
        have hprevB : prev ∈ B_ext := iter_mem hBijBext (per - 1) hyB
        have hprevX : prev ∈ allHalfEdges xsX := (hMemX prev).mpr (Or.inl (List.mem_filter.mp hprevB).1)
        have hFprev : faceFn xsX prev = faceFn xsX h := by
          rw [hBextAgree prev hprevB]
          change iter f_ext 1 (iter f_ext (per - 1) (faceFn xsX h)) = _
          rw [← iter_add, Nat.sub_add_cancel hper1]; exact hperEq
        have hEq := hBijX.2.2 prev hprevX h hh hFprev
        rw [← hEq] at h1
        have := List.contains_iff_mem.mpr hprevB; unfold inBext at h1; rw [this] at h1; cases h1
    · have hhB : h ∈ B_ext := List.contains_iff_mem.mp h1
      rw [hBextAgree h hhB]
      exact List.contains_iff_mem.mpr (hBijBext.2.1 h hhB)
  have hSplitX := cycCount_split_closed hBijX inBext hInBextInv
  let B_X := (allHalfEdges xsX).filter inBext
  let A_X := (allHalfEdges xsX).filter (fun h => !inBext h)
  have hPermB : ListPerm B_X B_ext := by
    apply listPerm_of_nodup_iff B_X B_ext hSplitX.1.1 hBijBext.1
    intro h; constructor
    · intro hm; exact List.contains_iff_mem.mp (List.mem_filter.mp hm).2
    · intro hm
      exact List.mem_filter.mpr ⟨(hMemX h).mpr (Or.inl (List.mem_filter.mp hm).1), List.contains_iff_mem.mpr hm⟩
  have hCycBX : cycCount (faceFn xsX) B_X = cycCount f_ext B_ext := by
    rw [cycCount_perm hSplitX.1 hPermB]
    exact cycCount_congr_on (listPerm_nodup hPermB hSplitX.1.1 |> fun hndB =>
      ⟨hndB, fun x hx => by rw [hBextAgree x hx]; exact hBijBext.2.1 x hx,
        fun x hx y hy h => by rw [hBextAgree x hx, hBextAgree y hy] at h; exact hBijBext.2.2 x hx y hy h⟩)
      hBextAgree
  have hP6SubAX : ∀ p ∈ P6, p ∈ A_X := by
    intro p hp
    have hpL : p ∈ L_ext := List.mem_append_right _ hp
    refine List.mem_filter.mpr ⟨(hMemX p).mpr (Or.inl hpL), ?_⟩
    cases hc : inBext p
    · rfl
    · have hpB := List.contains_iff_mem.mp hc
      have hNotR := (List.mem_filter.mp hpB).2
      simp only [Bool.not_eq_true'] at hNotR
      rw [(hReachesIff p hpL).mpr ⟨p, hp, orbitReach_refl f_ext p⟩] at hNotR; cases hNotR
  have hAXBij : IsBijOn (faceFn xsX) A_X := hSplitX.2.1
  let pX := pXFn tOrd mOrd bOrd pTM pTB pMB
  let retX := inducedReturn (faceFn xsX) inP6 (A_X.length + 1)
  have hTangleStep : ∀ j ∈ idx6,
      ∃ (h1 : HalfEdge) (k : Nat) (vis : List HalfEdge),
        cwNextInList xsX (dec (canonPort j)) = some (dec h1) ∧
        iter (faceFn xsX) k (dec h1) = dec (canonPort (pX j)) ∧
        (∀ t, t < k → ∃ w, isCanonInt w = true ∧ iter (faceFn xsX) t (dec h1) = dec w) ∧
        (∀ w ∈ vis, ∃ t, t < k ∧ iter (faceFn xsX) t (dec h1) = dec w) ∧
        (∀ w ∈ (match cwNextInList (canonX tOrd mOrd bOrd pTM pTB pMB) (canonPort j) with
                | none => [] | some h1' => (traceCanonFrom (canonX tOrd mOrd bOrd pTM pTB pMB) 6 h1').2.2),
          w ∈ vis) := by
    intro j hj
    have hTr := List.all_eq_true.mp hTracesC j hj
    unfold checkTraceValid at hTr
    cases hcw : cwNextInList (canonX tOrd mOrd bOrd pTM pTB pMB) (canonPort j) with
    | none => rw [hcw] at hTr; cases hTr
    | some h1 =>
      rw [hcw] at hTr
      dsimp only at hTr
      rcases htrEq : traceCanonFrom (canonX tOrd mOrd bOrd pTM pTB pMB) 6 h1 with ⟨k, fin, vis⟩
      rw [htrEq] at hTr
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hTr
      rcases hTr with ⟨⟨_, hFinEq⟩, hFinNot⟩
      have hTabEq : tab6 (pX 0) (pX 1) (pX 2) (pX 3) (pX 4) (pX 5) j = pX j := tab6_eq pX j hj
      rw [hTabEq] at hFinEq
      have hInjP : ∀ v ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB),
          dec (canonPort j) = dec v → canonPort j = v :=
        hDecInjC (canonPort j) (hAllCanonMem _ (List.mem_append_left _ (List.mem_map_of_mem hj)))
      have hCwT : cwNextInList ((canonX tOrd mOrd bOrd pTM pTB pMB).map (Crossing.mapLabels cVal)) (dec (canonPort j)) =
          some (dec h1) := by
        rw [cwNextInList_mapLabels cVal _ (canonPort j) hInjP, hcw]; rfl
      have hCwApp : ∀ (A B : List Crossing) (u v : HalfEdge),
          cwNextInList A u = some v → cwNextInList (A ++ B) u = some v := by
        intro A B u v hA; induction A with
        | nil => cases hA
        | cons a as iha =>
          simp only [List.cons_append, cwNextInList] at hA ⊢
          cases hc : cwNextAtCrossing a u with
          | some w => rw [hc] at hA; exact hA
          | none => rw [hc] at hA; exact iha hA
      have hCwReal : cwNextInList xsX (dec (canonPort j)) = some (dec h1) := by
        rw [hxsXApp]; exact hCwApp _ rest _ _ hCwT
      have ⟨hEnd, hIntT, hVis⟩ := traceCanonFrom_sound cVal (canonX tOrd mOrd bOrd pTM pTB pMB) rest
        hndT hIntInC 6 h1 k fin vis htrEq hFinNot
      rw [← hxsXApp, hFinEq] at hEnd
      rw [← hxsXApp] at hIntT hVis
      exact ⟨h1, k, vis, hCwReal, hEnd, hIntT, hVis, fun w hw => by dsimp only at hw; rw [htrEq] at hw; exact hw⟩
  have hRetXEq : ∀ i ∈ idx6,
      retX (dec (canonPort i)) = dec (canonPort (pX (P_nat i))) ∧
      (∀ m, m < inducedTime f_ext inP6 (L_ext.length + 1) (dec (canonPort i)) →
        iter (faceFn xsX) m (dec (canonPort i)) = iter f_ext m (dec (canonPort i))) := by
    intro i hi
    let p := dec (canonPort i)
    have hpP6 : p ∈ P6 := List.mem_map_of_mem (List.mem_map_of_mem hi)
    have hpL : p ∈ L_ext := List.mem_append_right _ hpP6
    have hpAX : p ∈ A_X := hP6SubAX p hpP6
    have ⟨hk1, _, hPrMem, hMinExt⟩ := inducedReturn_spec hBijExt inP6 hpL (List.contains_iff_mem.mpr hpP6)
    let k := inducedTime f_ext inP6 (L_ext.length + 1) p
    have hPreAgree : ∀ m, m < k → iter (faceFn xsX) m p = iter f_ext m p := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih =>
        intro hm
        have hprev := ih (by omega)
        rw [iter_succ_right, iter_succ_right, hprev]
        have huMem : iter f_ext m' p ∈ L_ext := iter_mem hBijExt m' hpL
        have hNextNotP6 : f_ext (iter f_ext m' p) ∉ P6 := fun hp' => by
          have hF := hMinExt (m' + 1) (by omega) hm
          rw [iter_succ_right] at hF
          have ht := List.contains_iff_mem.mpr hp'; unfold inP6 at hF; rw [ht] at hF; cases hF
        exact hAgreeStep _ huMem hNextNotP6
    let u := iter f_ext (k - 1) p
    have huL : u ∈ L_ext := iter_mem hBijExt (k - 1) hpL
    have hfU : f_ext u = P_rest p := by
      unfold u P_rest inducedReturn
      rw [← iter_succ_right f_ext (k - 1) p, Nat.sub_add_cancel hk1]
    have hPrP6 : P_rest p ∈ P6 := List.contains_iff_mem.mp (List.mem_filter.mp hPrMem).2
    have hOppU : (u.1, !u.2) = P_rest p := by
      have hoppL : (u.1, !u.2) ∈ L_ext := hOppExt u huL
      rcases List.mem_append.mp hoppL with hR | hP
      ·
        have hBijRest := (sigmaOf_base [] rest 0 (by simpa using hndRestP6.1) (Nat.zero_le 0)).1
        rw [List.append_nil] at hBijRest
        have hImgR : f_ext u ∈ allHalfEdges rest := hBijRest.2.1 (u.1, !u.2) hR
        rw [hfU] at hImgR
        exact False.elim (hDisjRestP6 _ hImgR hPrP6)
      · have hNone := cwNextInList_none_of_not_mem rest (u.1, !u.2) (fun hm => hDisjRestP6 _ hm hP)
        have hEq : f_ext u = (u.1, !u.2) := by unfold f_ext sigmaOf; rw [hNone]; rfl
        exact hEq.symm.trans hfU
    rcases hPortOfIdx (P_rest p) hPrP6 with ⟨j, hj, hPrEq⟩
    have hjEq : P_nat i = j := by
      unfold P_nat; change idxInList P6 0 (P_rest p) = j; rw [hPrEq]; exact hIdxPort j hj
    rcases hTangleStep j hj with ⟨h1, t, _, hCwReal, hEnd, hIntT, _, _⟩
    have hStepK : iter (faceFn xsX) k p = dec h1 := by
      have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      rw [← hsub, iter_succ_right, hPreAgree (k - 1) (by omega)]
      unfold faceFn faceStep
      rw [hOppU, hPrEq, hCwReal]; rfl
    have hStepKT : iter (faceFn xsX) (k + t) p = dec (canonPort (pX j)) := by
      rw [iter_add, hStepK]; exact hEnd
    have hNoHit : ∀ m, 1 ≤ m → m < k + t → inP6 (iter (faceFn xsX) m p) = false := by
      intro m hm1 hml
      dby_cases hmk : m < k
      · rw [hPreAgree m hmk]; exact hMinExt m hm1 hmk
      · have hmkGe : k ≤ m := by omega
        have hadd : iter (faceFn xsX) m p = iter (faceFn xsX) (m - k) (dec h1) := by
          rw [← hStepK, ← iter_add, Nat.add_sub_cancel' hmkGe]
        rw [hadd]
        rcases hIntT (m - k) (by omega) with ⟨w, hci, hwEq⟩
        rw [hwEq]
        have hwInt : dec w ∈ canonInts.map dec := by
          apply List.mem_map_of_mem
          rcases w with ⟨e, fl⟩; unfold isCanonInt at hci; dsimp only at hci
          simp only [Bool.or_eq_true, beq_iff_eq] at hci
          rcases hci with (rfl | rfl) | rfl <;> cases fl <;> simp [canonInts]
        cases hc : inP6 (dec w)
        · rfl
        · exact False.elim (hDisjInt (dec w) (List.mem_append_right _ (List.contains_iff_mem.mp hc)) hwInt)
    have hTargetP6 : dec (canonPort (pX j)) ∈ P6 := by
      have hLt : pX j < 6 := by
        have h4 := List.all_eq_true.mp hBijC j hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        rw [tab6_eq pX j hj] at h4; exact h4.1.1
      have hpXIdx : pX j ∈ idx6 := by
        have : ∀ n, n < 6 → n ∈ idx6 := fun n hn => by
          match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
        exact this (pX j) hLt
      exact List.mem_map_of_mem (List.mem_map_of_mem hpXIdx)
    have ⟨hr1, _, hRetMem, hRetMin⟩ := inducedReturn_spec hAXBij inP6 hpAX (List.contains_iff_mem.mpr hpP6)
    let r := inducedTime (faceFn xsX) inP6 (A_X.length + 1) p
    have hrEq : r = k + t := by
      dby_cases h1' : r < k + t
      · have hF := hNoHit r hr1 h1'
        have hT := (List.mem_filter.mp hRetMem).2
        unfold inducedReturn at hT; rw [hF] at hT; cases hT
      · dby_cases h2' : k + t < r
        · have hF := hRetMin (k + t) (by omega) h2'
          rw [hStepKT] at hF
          have hT := List.contains_iff_mem.mpr hTargetP6; unfold inP6 at hF; rw [hT] at hF; cases hF
        · omega
    refine ⟨?_, hPreAgree⟩
    unfold retX inducedReturn
    change iter (faceFn xsX) r p = _
    rw [hrEq, hStepKT, hjEq]
  have hCoverAX : ∀ x ∈ A_X, ∃ p ∈ A_X.filter inP6, OrbitReach (faceFn xsX) p x := by
    intro x hx
    have ⟨hxX, hxNotB⟩ := List.mem_filter.mp hx
    simp only [Bool.not_eq_true'] at hxNotB
    have hP6Filt : ∀ p ∈ P6, p ∈ A_X.filter inP6 := fun p hp =>
      List.mem_filter.mpr ⟨hP6SubAX p hp, List.contains_iff_mem.mpr hp⟩
    rcases (hMemX x).mp hxX with hxExt | hxInt
    ·
      have hxReaches : reachesP6 x = true := by
        cases hr : reachesP6 x
        · have hxB : x ∈ B_ext := List.mem_filter.mpr ⟨hxExt, by rw [hr]; rfl⟩
          have := List.contains_iff_mem.mpr hxB; unfold inBext at hxNotB; rw [this] at hxNotB; cases hxNotB
        · rfl
      rcases (hReachesIff x hxExt).mp hxReaches with ⟨p0, hp0, ⟨m0, hm0⟩⟩
      have auxReach : ∀ (n m : Nat) (p : HalfEdge), m ≤ n → p ∈ P6 → iter f_ext m p = x →
          ∃ q ∈ P6, OrbitReach (faceFn xsX) q x := by
        intro n; induction n with
        | zero =>
          intro m p hle hp hEq
          have hm0' : m = 0 := by omega
          subst hm0'; exact ⟨p, hp, hEq ▸ orbitReach_refl _ _⟩
        | succ n' ih =>
          intro m p hle hp hEq
          rcases hPortOfIdx p hp with ⟨i, hi, rfl⟩
          let k := inducedTime f_ext inP6 (L_ext.length + 1) (dec (canonPort i))
          have ⟨hk1, _, hPrM, _⟩ := inducedReturn_spec hBijExt inP6 (List.mem_append_right _ hp)
            (List.contains_iff_mem.mpr hp)
          dby_cases hmk : m < k
          · exact ⟨dec (canonPort i), hp, ⟨m, (hRetXEq i hi).2 m hmk |>.trans hEq⟩⟩
          · have hStep : iter f_ext (m - k) (P_rest (dec (canonPort i))) = x := by
              unfold P_rest inducedReturn; rw [← iter_add, Nat.add_sub_cancel' (by omega)]; exact hEq
            exact ih (m - k) (P_rest (dec (canonPort i))) (by omega)
              (List.contains_iff_mem.mp (List.mem_filter.mp hPrM).2) hStep
      rcases auxReach m0 m0 p0 (Nat.le_refl m0) hp0 hm0 with ⟨q, hq, hqr⟩
      exact ⟨q, hP6Filt q hq, hqr⟩
    ·
      rcases List.mem_map.mp hxInt with ⟨w, hwC, rfl⟩
      have hwVis := List.contains_iff_mem.mp (List.all_eq_true.mp hCovC w hwC)
      have auxFind : ∀ (js : List Nat) (acc : List HalfEdge),
          w ∈ js.foldr (fun j a => match cwNextInList (canonX tOrd mOrd bOrd pTM pTB pMB) (canonPort j) with
            | none => a | some h1 => (traceCanonFrom (canonX tOrd mOrd bOrd pTM pTB pMB) 6 h1).2.2 ++ a) acc →
          w ∈ acc ∨ ∃ j ∈ js, ∃ h1, cwNextInList (canonX tOrd mOrd bOrd pTM pTB pMB) (canonPort j) = some h1 ∧
            w ∈ (traceCanonFrom (canonX tOrd mOrd bOrd pTM pTB pMB) 6 h1).2.2 := by
        intro js; induction js with
        | nil => intro acc hm; exact Or.inl hm
        | cons j0 jr ihj =>
          intro acc hm
          simp only [List.foldr_cons] at hm
          cases hcw : cwNextInList (canonX tOrd mOrd bOrd pTM pTB pMB) (canonPort j0) with
          | none =>
            rw [hcw] at hm
            rcases ihj acc hm with h1 | ⟨j, hj, h1, hc1, hw1⟩
            · exact Or.inl h1
            · exact Or.inr ⟨j, List.mem_cons_of_mem j0 hj, h1, hc1, hw1⟩
          | some h1 =>
            rw [hcw] at hm
            rcases List.mem_append.mp hm with hIn | hRest
            · exact Or.inr ⟨j0, List.mem_cons_self .., h1, hcw, hIn⟩
            · rcases ihj acc hRest with h1' | ⟨j, hj, h1', hc1, hw1⟩
              · exact Or.inl h1'
              · exact Or.inr ⟨j, List.mem_cons_of_mem j0 hj, h1', hc1, hw1⟩
      rcases auxFind idx6 [] hwVis with hnil | ⟨j, hj, h1', hcw', hwIn⟩
      · cases hnil
      ·
        have hBijPrest := inducedReturn_isBijOn hBijExt inP6
        have hPjFilt : dec (canonPort j) ∈ L_ext.filter inP6 :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hj)),
            List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hj))⟩
        rcases bij_has_period hBijPrest hPjFilt with ⟨per, hper1, _, hperEq⟩
        let p := iter P_rest (per - 1) (dec (canonPort j))
        have hpFilt : p ∈ L_ext.filter inP6 := iter_mem hBijPrest (per - 1) hPjFilt
        have hpP6 : p ∈ P6 := List.contains_iff_mem.mp (List.mem_filter.mp hpFilt).2
        have hPrP : P_rest p = dec (canonPort j) := by
          unfold p; change iter P_rest 1 (iter P_rest (per - 1) (dec (canonPort j))) = _
          rw [← iter_add, Nat.sub_add_cancel hper1]; exact hperEq
        rcases hPortOfIdx p hpP6 with ⟨i, hi, hpEq⟩
        rcases hTangleStep j hj with ⟨h1, t, vis, hCwReal, _, _, hVis, hVisSub⟩
        have hwVis' : w ∈ vis := hVisSub w (by rw [hcw']; exact hwIn)
        rcases hVis w hwVis' with ⟨t0, _, ht0Eq⟩
        let k := inducedTime f_ext inP6 (L_ext.length + 1) p
        have ⟨hk1, _, _, _⟩ := inducedReturn_spec hBijExt inP6 (List.mem_append_right _ hpP6)
          (List.contains_iff_mem.mpr hpP6)
        have hPre := (hRetXEq i hi).2 (k - 1) (by rw [← hpEq]; omega)
        rw [← hpEq] at hPre
        have huL : iter f_ext (k - 1) p ∈ L_ext := iter_mem hBijExt (k - 1) (List.mem_append_right _ hpP6)
        have hfU : f_ext (iter f_ext (k - 1) p) = P_rest p := by
          unfold P_rest inducedReturn; rw [← iter_succ_right f_ext (k - 1) p, Nat.sub_add_cancel hk1]
        have hOppU : ((iter f_ext (k - 1) p).1, !(iter f_ext (k - 1) p).2) = P_rest p := by
          have hoppL := hOppExt _ huL
          rcases List.mem_append.mp hoppL with hR | hP
          · have hBijRest := (sigmaOf_base [] rest 0 (by simpa using hndRestP6.1) (Nat.zero_le 0)).1
            rw [List.append_nil] at hBijRest
            have hImgR : f_ext (iter f_ext (k - 1) p) ∈ allHalfEdges rest := hBijRest.2.1 _ hR
            rw [hfU, hPrP] at hImgR
            exact False.elim (hDisjRestP6 _ hImgR (List.mem_map_of_mem (List.mem_map_of_mem hj)))
          · let u := iter f_ext (k - 1) p
            have hNone := cwNextInList_none_of_not_mem rest (u.1, !u.2) (fun hm => hDisjRestP6 _ hm hP)
            have hEq : f_ext u = (u.1, !u.2) := by
              change (cwNextInList rest (u.1, !u.2)).getD (u.1, !u.2) = (u.1, !u.2)
              rw [hNone]; rfl
            exact hEq.symm.trans hfU
        have hStepK : iter (faceFn xsX) k p = dec h1 := by
          have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
          rw [← hsub, iter_succ_right, hPre]
          unfold faceFn faceStep; rw [hOppU, hPrP, hCwReal]; rfl
        refine ⟨p, hP6Filt p hpP6, ⟨k + t0, ?_⟩⟩
        rw [iter_add, hStepK]; exact ht0Eq
  have hRetXBij := inducedReturn_isBijOn hAXBij inP6
  have hCycAX : cycCount (faceFn xsX) A_X = cycCount retX (A_X.filter inP6) :=
    cycCount_induce_0 inP6 hAXBij hRetXBij hCoverAX
      (fun a₁ ha₁ a₂ ha₂ => inducedReturn_orbitReach_iff hAXBij inP6 ha₁ ha₂)
  have hPermP6 : ListPerm (A_X.filter inP6) P6 := by
    apply listPerm_of_nodup_iff _ P6 hRetXBij.1 hndP6
    intro p; constructor
    · intro hp; exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
    · intro hp; exact List.mem_filter.mpr ⟨hP6SubAX p hp, List.contains_iff_mem.mpr hp⟩
  have hBijNat : IsBijOn (fun i => pX (P_nat i)) idx6 := by
    have hnd6 : NoDupList idx6 := nodup_idx6
    have hBijPrest := inducedReturn_isBijOn hBijExt inP6
    have hPNatMem : ∀ i ∈ idx6, P_nat i ∈ idx6 := by
      intro i hi
      have hpF : dec (canonPort i) ∈ L_ext.filter inP6 :=
        List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hi)),
          List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hi))⟩
      have hPrP6 : P_rest (dec (canonPort i)) ∈ P6 :=
        List.contains_iff_mem.mp (List.mem_filter.mp (hBijPrest.2.1 _ hpF)).2
      rcases hPortOfIdx _ hPrP6 with ⟨j, hj, hEq⟩
      unfold P_nat; rw [hEq, hIdxPort j hj]; exact hj
    have hPXMem : ∀ i ∈ idx6, pX i ∈ idx6 := by
      intro i hi
      have h4 := List.all_eq_true.mp hBijC i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      rw [tab6_eq pX i hi] at h4
      have hLt : pX i < 6 := h4.1.1
      match h : pX i, hLt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    have hPXInj : ∀ a ∈ idx6, ∀ b ∈ idx6, pX a = pX b → a = b := by
      intro a ha b hb hEq
      have ha4 := List.all_eq_true.mp hBijC a ha
      have hb4 := List.all_eq_true.mp hBijC b hb
      simp only [Bool.and_eq_true, beq_iff_eq] at ha4 hb4
      rw [tab6_eq pX a ha] at ha4; rw [tab6_eq pX b hb] at hb4
      have h1 := ha4.1.2; have h2 := hb4.1.2
      rw [hEq] at h1; exact h1.symm.trans h2
    refine ⟨hnd6, fun i hi => hPXMem _ (hPNatMem i hi), fun a ha b hb hEq => ?_⟩
    have hPNEq := hPXInj _ (hPNatMem a ha) _ (hPNatMem b hb) hEq
    have hpaF : dec (canonPort a) ∈ L_ext.filter inP6 :=
      List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem ha)),
        List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem ha))⟩
    have hpbF : dec (canonPort b) ∈ L_ext.filter inP6 :=
      List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hb)),
        List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hb))⟩
    rcases hPortOfIdx _ (List.contains_iff_mem.mp (List.mem_filter.mp (hBijPrest.2.1 _ hpaF)).2) with ⟨ja, hja, hEqA⟩
    rcases hPortOfIdx _ (List.contains_iff_mem.mp (List.mem_filter.mp (hBijPrest.2.1 _ hpbF)).2) with ⟨jb, hjb, hEqB⟩
    dsimp only [P_nat, P_rest] at hPNEq
    rw [hEqA, hIdxPort ja hja, hEqB, hIdxPort jb hjb] at hPNEq
    have hPrEq : P_rest (dec (canonPort a)) = P_rest (dec (canonPort b)) := by
      dsimp only [P_rest]; rw [hEqA, hEqB, hPNEq]
    exact hPortInj a ha b hb (hBijPrest.2.2 _ hpaF _ hpbF hPrEq)
  have hMapBij : cycCount (fun i => pX (P_nat i)) idx6 = cycCount retX P6 := by
    have hEqP6 : idx6.map (fun i => dec (canonPort i)) = P6 := by
      unfold P6 canonPorts; rw [List.map_map]; rfl
    rw [← hEqP6]
    exact cycCount_map_bij (fun i => dec (canonPort i)) hBijNat hPortInj (fun i hi => (hRetXEq i hi).1.symm)
  rw [faceCount_eq_cycCount ⟨xsX⟩ hVX, hSplitX.2.2]
  change cycCount (faceFn xsX) B_X + cycCount (faceFn xsX) A_X = _
  rw [hCycBX, hCycAX, cycCount_perm hRetXBij hPermP6, hMapBij]

/-- **UNCONDITIONAL MAIN THEOREM (`r3_valid_implies_planar`):**
    Exact signature matching `OP1GoeritzFinalWeld.not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3`!
    Zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`. -/
theorem r3_valid_implies_planar
    {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
    (topE midE botE tIn tOut mIn mOut bIn bOut : Nat) (tOrd mOrd bOrd pTM pTB pMB : Bool)
    (hVX : (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid)
    (hVY : (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid)
    (hR3 : IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB)
    (hFT : freshIn topE rest = true) (hFM : freshIn midE rest = true) (hFB : freshIn botE rest = true) :
    isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true := by
  cases hNP : isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB
  · exfalso
    let xsX := xTM :: xTB :: xMB :: rest
    let xsY := yTM :: yTB :: yMB :: rest
    let cVal := r3CanonVal tIn tOut mIn mOut bIn bOut topE midE botE
    let dec := decHE cVal
    let P6 := canonPorts.map dec
    let Int6 := canonInts.map dec
    let L_ext := allHalfEdges rest ++ P6
    let f_ext : HalfEdge → HalfEdge := fun h => sigmaOf rest (h.1, !h.2)
    let inP6 : HalfEdge → Bool := fun h => P6.contains h
    let P_rest := inducedReturn f_ext inP6 (L_ext.length + 1)
    let P_nat : Nat → Nat := fun i => idxInList P6 0 (P_rest (dec (canonPort i)))
    let reachesP6 : HalfEdge → Bool := fun h => (orbitList f_ext h (L_ext.length + 1) h [h]).any inP6
    let B_ext := L_ext.filter (fun h => !reachesP6 h)
    let pX := pXFn tOrd mOrd bOrd pTM pTB pMB
    let pY := pYFn tOrd mOrd bOrd pTM pTB pMB
    have hChk := checkOneTuple_true tOrd mOrd bOrd pTM pTB pMB
    unfold checkOneTuple at hChk
    rw [hNP] at hChk; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨hMemC, _⟩, _⟩, hBijC⟩, hIdBadC⟩, hPairsC⟩
    have hxsC := isR3Triangle_eq_map_canon hR3
    have hxsXApp : xsX = (canonX tOrd mOrd bOrd pTM pTB pMB).map (Crossing.mapLabels cVal) ++ rest := by
      change [xTM, xTB, xMB] ++ rest = _; rw [hxsC]
    have hndX := nodup_allHalfEdges_of_valid ⟨xsX⟩ hVX
    have hndXSplit : NoDupList (allHalfEdges [xTM, xTB, xMB]) ∧ NoDupList (allHalfEdges rest) ∧
        (∀ h, h ∈ allHalfEdges [xTM, xTB, xMB] → h ∉ allHalfEdges rest) := by
      have h1 := hndX
      change NoDupList (allHalfEdges ([xTM, xTB, xMB] ++ rest)) at h1
      rw [allHalfEdges_append] at h1
      exact nodup_append_split _ _ h1
    have hAllCanonMem : ∀ h ∈ canonPorts ++ canonInts, h ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB) :=
      fun h hm => List.contains_iff_mem.mp (List.all_eq_true.mp hMemC h hm)
    have hTSubMap : ∀ h ∈ P6 ++ Int6, h ∈ allHalfEdges [xTM, xTB, xMB] := by
      intro h hm
      rw [hxsC, allHalfEdges_mapLabels]
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
        exact List.mem_map_of_mem (hAllCanonMem u (List.mem_append_left _ hu))
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        exact List.mem_map_of_mem (hAllCanonMem u (List.mem_append_right _ hu))
    have hDecInjC : ∀ u ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB),
        ∀ v ∈ allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB), dec u = dec v → u = v := by
      have hnd' : NoDupList ((allHalfEdges (canonX tOrd mOrd bOrd pTM pTB pMB)).map dec) := by
        rw [← allHalfEdges_mapLabels, ← hxsC]; exact hndXSplit.1
      exact inj_of_nodup_map dec _ hnd'
    have hndCanon12 : NoDupList (canonPorts ++ canonInts) := nodup_of_hasDup_false _ (by decide)
    have hndP6Int6 : NoDupList (P6 ++ Int6) := by
      have auxMap : ∀ (L : List HalfEdge), NoDupList L → (∀ u ∈ L, ∀ v ∈ L, dec u = dec v → u = v) →
          NoDupList (L.map dec) := by
        intro L; induction L with
        | nil => intro _ _; exact True.intro
        | cons u us ih =>
          rintro ⟨hnu, hndu⟩ hinj
          refine ⟨fun hm => ?_, ih hndu (fun a ha b hb => hinj a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb))⟩
          rcases List.mem_map.mp hm with ⟨v, hv, hEq⟩
          exact hnu (hinj v (List.mem_cons_of_mem u hv) u (List.mem_cons_self ..) hEq ▸ hv)
      have h1 : (canonPorts ++ canonInts).map dec = P6 ++ Int6 := List.map_append
      rw [← h1]
      exact auxMap _ hndCanon12 (fun u hu v hv => hDecInjC u (hAllCanonMem u hu) v (hAllCanonMem v hv))
    have hTMemIff : ∀ h, h ∈ allHalfEdges [xTM, xTB, xMB] ↔ h ∈ P6 ++ Int6 := by
      intro h; constructor
      · intro hm
        cases hc : (P6 ++ Int6).contains h
        · have hnd13 : NoDupList (h :: (P6 ++ Int6)) :=
            ⟨(fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hc; cases hc), hndP6Int6⟩
          have hSub : ∀ u ∈ h :: (P6 ++ Int6), u ∈ allHalfEdges [xTM, xTB, xMB] := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hr; exact hm; exact hTSubMap u hr
          have hLe := nodup_length_le _ _ hnd13 hndXSplit.1 hSub
          have hLen12 : (allHalfEdges [xTM, xTB, xMB]).length = 12 := by
            simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
          have hLenP12 : (P6 ++ Int6).length = 12 := by
            simp only [P6, Int6, List.length_append, List.length_map]; decide
          rw [List.length_cons, hLen12, hLenP12] at hLe; exact False.elim (by omega)
        · exact List.contains_iff_mem.mp hc
      · exact hTSubMap h
    have ⟨hndP6, hndInt6, hDisjP6Int6⟩ := nodup_append_split P6 Int6 hndP6Int6
    have hndExt : NoDupList L_ext :=
      nodup_append_mk (allHalfEdges rest) P6 hndXSplit.2.1 hndP6
        (fun h hR hP => hndXSplit.2.2 h (hTSubMap h (List.mem_append_left _ hP)) hR)
    have hMemX : ∀ h, h ∈ allHalfEdges xsX ↔ h ∈ L_ext ∨ h ∈ Int6 := by
      intro h
      have hApp : allHalfEdges xsX = allHalfEdges [xTM, xTB, xMB] ++ allHalfEdges rest := by
        change allHalfEdges ([xTM, xTB, xMB] ++ rest) = _; exact allHalfEdges_append _ _
      rw [hApp, List.mem_append, hTMemIff h, List.mem_append, List.mem_append]
      exact ⟨fun hm => by rcases hm with (h1 | h2) | h3; exact Or.inl (Or.inr h1); exact Or.inr h2; exact Or.inl (Or.inl h3),
             fun hm => by rcases hm with (h1 | h2) | h3; exact Or.inr h1; exact Or.inl (Or.inl h2); exact Or.inl (Or.inr h3)⟩
    have hMemY : ∀ h, h ∈ allHalfEdges xsY ↔ h ∈ L_ext ∨ h ∈ Int6 := fun h =>
      (r3_allHalfEdges_iff hVX hVY hR3 h).trans (hMemX h)
    have hDisjInt : ∀ h ∈ L_ext, h ∉ Int6 := by
      intro h hh hI
      rcases List.mem_append.mp hh with hR | hP
      · exact hndXSplit.2.2 h (hTSubMap h (List.mem_append_right _ hI)) hR
      · exact hDisjP6Int6 h hP hI
    let extArcs := (inArcs xsX).filter (fun e => !isInt3 topE midE botE e)
    have hExtNotInt := r3_ext_arcs_not_int hVX hR3
    have hIntIff : ∀ h ∈ allHalfEdges xsX, h ∈ Int6 ↔ isInt3 topE midE botE h.1 = true := by
      intro h hh
      constructor
      · intro hI
        rcases List.mem_map.mp hI with ⟨w, hw, rfl⟩
        simp only [canonInts, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (isInt3_eq_true_iff topE midE botE _).mpr (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      · intro ht
        rcases (hMemX h).mp hh with hL | hI
        · rcases List.mem_append.mp hL with hR | hP
          · rcases (isInt3_eq_true_iff ..).mp ht with hEq | hEq | hEq
            · exact False.elim (freshIn_not_mem_allHalfEdges topE rest hFT h hR hEq)
            · exact False.elim (freshIn_not_mem_allHalfEdges midE rest hFM h hR hEq)
            · exact False.elim (freshIn_not_mem_allHalfEdges botE rest hFB h hR hEq)
          · rcases List.mem_map.mp hP with ⟨w, hw, rfl⟩
            simp only [canonPorts, idx6, List.map_cons, List.map_nil, canonPort, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [dec, decHE, cVal, r3CanonVal] at ht;
               first | rw [hExtNotInt.1] at ht | rw [hExtNotInt.2.1] at ht | rw [hExtNotInt.2.2.1] at ht
                     | rw [hExtNotInt.2.2.2.1] at ht | rw [hExtNotInt.2.2.2.2.1] at ht | rw [hExtNotInt.2.2.2.2.2] at ht;
               cases ht)
        · exact hI
    have hLextIff : ∀ h, h ∈ L_ext ↔ h ∈ allHalfEdges xsX ∧ isInt3 topE midE botE h.1 = false := by
      intro h; constructor
      · intro hL
        have hX := (hMemX h).mpr (Or.inl hL)
        refine ⟨hX, ?_⟩
        cases hi : isInt3 topE midE botE h.1
        · rfl
        · exact False.elim (hDisjInt h hL ((hIntIff h hX).mpr hi))
      · rintro ⟨hX, hf⟩
        rcases (hMemX h).mp hX with hL | hI
        · exact hL
        · rw [(hIntIff h hX).mp hI] at hf; cases hf
    have hOppExt : ∀ h ∈ L_ext, (h.1, !h.2) ∈ L_ext := by
      intro h hL
      have ⟨hX, hf⟩ := (hLextIff h).mp hL
      exact (hLextIff _).mpr ⟨valid_opp_mem_allHalfEdges ⟨xsX⟩ hVX h hX, hf⟩
    have hExtArcsMem : ∀ e, e ∈ extArcs ↔ (e, false) ∈ L_ext ∧ (e, true) ∈ L_ext := by
      intro e; unfold extArcs; rw [List.mem_filter]
      simp only [Bool.not_eq_true']
      constructor
      · rintro ⟨heIn, heF⟩
        exact ⟨(hLextIff _).mpr ⟨valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX e heIn false, heF⟩,
               (hLextIff _).mpr ⟨valid_mem_allHalfEdges_of_inArc ⟨xsX⟩ hVX e heIn true, heF⟩⟩
      · rintro ⟨hF, _⟩
        have ⟨hX, hf⟩ := (hLextIff _).mp hF
        exact ⟨(mem_allHalfEdges_false_iff xsX e).mp hX, hf⟩
    have hNoDupExtArcs : nodupNat extArcs = true := by
      have hni := (valid_nodup_in_out hVX).1
      have aux : ∀ (l : List Nat) (q : Nat → Bool), nodupNat l = true → nodupNat (l.filter q) = true := by
        intro l q; induction l with
        | nil => intro _; rfl
        | cons a as ih =>
          intro h; simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
          simp only [List.filter_cons]
          cases q a
          · simp only [Bool.false_eq_true, ite_false]; exact ih h.2
          · simp only [ite_true, nodupNat, Bool.and_eq_true, Bool.not_eq_true']
            refine ⟨?_, ih h.2⟩
            cases hc : (as.filter q).contains a
            · rfl
            · have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
              rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1
      exact aux (inArcs xsX) _ hni
    have hExtArcsLen : extArcs.length = 2 * rest.length + 3 := by
      have hPermIn := listPerm_filter_split (fun e => !isInt3 topE midE botE e) (inArcs xsX)
      have hLenTot := listPerm_length hPermIn
      rw [List.length_append, inArcs_length] at hLenTot
      have hTopIn : topE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX topE).mp
        ((hMemX (topE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(6, false), by simp [canonInts], rfl⟩)))
      have hMidIn : midE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX midE).mp
        ((hMemX (midE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(7, false), by simp [canonInts], rfl⟩)))
      have hBotIn : botE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX botE).mp
        ((hMemX (botE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(8, false), by simp [canonInts], rfl⟩)))
      have hnd3 : NoDupList [topE, midE, botE] := by
        unfold IsR3Triangle at hR3
        rcases hR3 with ⟨h1, h2, h3, _⟩
        exact ⟨(fun hm => by simp at hm; rcases hm with rfl | rfl; exact h1 rfl; exact h2 rfl),
               (fun hm => by simp at hm; exact h3 hm), (fun hm => by cases hm), True.intro⟩
      let intF := (inArcs xsX).filter (fun e => !(!isInt3 topE midE botE e))
      have hndIntF : NoDupList intF := noDupList_filter _ _ (nodupList_of_nodupNat _ (valid_nodup_in_out hVX).1)
      have hPerm3 : ListPerm intF [topE, midE, botE] := by
        apply listPerm_of_nodup_iff intF [topE, midE, botE] hndIntF hnd3
        intro e; unfold intF; rw [List.mem_filter]; simp only [Bool.not_not, isInt3_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl | rfl; exact hTopIn; exact hMidIn; exact hBotIn, h⟩⟩
      have hLen3 : intF.length = 3 := listPerm_length hPerm3
      change 2 * (rest.length + 3) = extArcs.length + intF.length at hLenTot
      omega
    let comp0 := comp0Aux P6 rest P6.length
    let edges := extArcs.map (fun e => ((e, false), (e, true)))
    let comp_final := foldComp comp0 edges
    have hLenP6 : P6.length = 6 := by simp [P6, canonPorts, idx6]
    have ⟨hBijSig, hCycSig, hConstSig, _⟩ := sigmaOf_base P6 rest P6.length hndExt (Nat.le_refl _)
    have hNum0 : numComps comp0 L_ext = rest.length + 6 := by
      rw [numComps_comp0Aux P6 rest hndExt, hLenP6]
    have hEulerBase : (rest.length + 6) + cycCount (sigmaOf rest) L_ext ≤ 0 + 2 * numComps comp0 L_ext := by
      rw [hCycSig, hLenP6, hNum0]; omega
    have hEdgesMem : ∀ p ∈ edges, p.1 ∈ L_ext ∧ p.2 ∈ L_ext := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      exact (hExtArcsMem e).mp he
    have ⟨hBijFold, hConstFold, hPresComp, hEdgeComp, hEulerFold⟩ :=
      euler_foldSwap L_ext (rest.length + 6) edges (sigmaOf rest) comp0 0
        hBijSig hConstSig hEdgesMem hEulerBase
    have hFoldEqFext : ∀ h ∈ L_ext, foldSwap (sigmaOf rest) edges h = f_ext h := by
      intro h hh
      have h1 := foldSwap_arcPairs_eq (sigmaOf rest) extArcs h hNoDupExtArcs
      have hInExt : extArcs.contains h.1 = true := by
        apply List.contains_iff_mem.mpr
        have hOpp := hOppExt h hh
        apply (hExtArcsMem h.1).mpr
        rcases h with ⟨e, fl⟩; cases fl
        · exact ⟨hh, hOpp⟩
        · exact ⟨hOpp, hh⟩
      rw [hInExt] at h1; simp only [ite_true] at h1
      exact h1.symm
    have hBijExt : IsBijOn f_ext L_ext := by
      refine ⟨hndExt, fun h hh => by rw [← hFoldEqFext h hh]; exact hBijFold.2.1 h hh,
              fun h₁ hh₁ h₂ hh₂ hEq => by rw [← hFoldEqFext h₁ hh₁, ← hFoldEqFext h₂ hh₂] at hEq; exact hBijFold.2.2 h₁ hh₁ h₂ hh₂ hEq⟩
    have hCycFoldEq : cycCount (foldSwap (sigmaOf rest) edges) L_ext = cycCount f_ext L_ext :=
      cycCount_congr_on hBijFold hFoldEqFext
    have hEulerExt : (rest.length + 6) + cycCount f_ext L_ext ≤
        (2 * rest.length + 3) + 2 * numComps comp_final L_ext := by
      rw [← hCycFoldEq]
      have hELen : edges.length = 2 * rest.length + 3 := by simp [edges, hExtArcsLen]
      rw [Nat.zero_add, hELen] at hEulerFold; exact hEulerFold
    have hCompFext : ∀ h ∈ L_ext, comp_final (f_ext h) = comp_final h := fun h hh => by
      rw [← hFoldEqFext h hh]; exact hConstFold h hh
    have hCompSig : ∀ h ∈ L_ext, comp_final (sigmaOf rest h) = comp_final h := fun h hh =>
      hPresComp _ _ (hConstSig h hh)
    have hCompArc : ∀ e ∈ extArcs, comp_final (e, false) = comp_final (e, true) := fun e he =>
      hEdgeComp ((e, false), (e, true)) (List.mem_map_of_mem he)
    have hSplitDX := r3_nonplanar_faceCount_split hVX hR3 hFT hFM hFB hNP hBijExt hOppExt hndExt hMemX hDisjInt
    have hNP_Y : isPlanarR3Tuple (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB = false := by
      rw [isPlanarR3Tuple_not]; exact hNP
    have hSplitDY := r3_nonplanar_faceCount_split hVY (isR3Triangle_symm hR3) hFT hFM hFB hNP_Y
      hBijExt hOppExt hndExt hMemY hDisjInt
    have hReachesIff : ∀ h ∈ L_ext, reachesP6 h = true ↔ ∃ p ∈ P6, OrbitReach f_ext p h := by
      intro h hh; unfold reachesP6; rw [List.any_eq_true]
      have hOrb := orbitList_mem_iff_reach hBijExt (Nat.le_succ _) hh
      constructor
      · rintro ⟨p, hpOrb, hpIn⟩
        exact ⟨p, List.contains_iff_mem.mp hpIn, orbitReach_symm hBijExt hh ((hOrb p).mp hpOrb)⟩
      · rintro ⟨p, hpP, hpr⟩
        exact ⟨p, (hOrb p).mpr (orbitReach_symm hBijExt (List.mem_append_right _ hpP) hpr), List.contains_iff_mem.mpr hpP⟩
    have hReachesInv : ∀ h ∈ L_ext, reachesP6 (f_ext h) = reachesP6 h := by
      intro h hh
      cases h1 : reachesP6 (f_ext h) <;> cases h2 : reachesP6 h
      · rfl
      · rcases (hReachesIff h hh).mp h2 with ⟨p, hp, hpr⟩
        rw [(hReachesIff (f_ext h) (hBijExt.2.1 h hh)).mpr ⟨p, hp, orbitReach_trans hpr ⟨1, rfl⟩⟩] at h1; cases h1
      · rcases (hReachesIff (f_ext h) (hBijExt.2.1 h hh)).mp h1 with ⟨p, hp, hpr⟩
        rw [(hReachesIff h hh).mpr ⟨p, hp, orbitReach_trans hpr (orbitReach_symm hBijExt hh ⟨1, rfl⟩)⟩] at h2; cases h2
      · rfl
    have hSplitExt := cycCount_split_closed hBijExt reachesP6 hReachesInv
    let A_ext := L_ext.filter reachesP6
    have hP6SubAext : ∀ p ∈ P6, p ∈ A_ext := fun p hp =>
      List.mem_filter.mpr ⟨List.mem_append_right _ hp, (hReachesIff p (List.mem_append_right _ hp)).mpr ⟨p, hp, orbitReach_refl _ _⟩⟩
    have hPermP6A : ListPerm (A_ext.filter inP6) P6 := by
      apply listPerm_of_nodup_iff _ P6 (noDupList_filter inP6 A_ext hSplitExt.1.1) hndP6
      intro p; constructor
      · intro hp; exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
      · intro hp; exact List.mem_filter.mpr ⟨hP6SubAext p hp, List.contains_iff_mem.mpr hp⟩
    have hPermP6L : ListPerm (L_ext.filter inP6) P6 := by
      apply listPerm_of_nodup_iff _ P6 (noDupList_filter inP6 L_ext hndExt) hndP6
      intro p; constructor
      · intro hp; exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
      · intro hp; exact List.mem_filter.mpr ⟨List.mem_append_right _ hp, List.contains_iff_mem.mpr hp⟩
    have hBijPrestL := inducedReturn_isBijOn hBijExt inP6
    have hBijPrestA : IsBijOn P_rest (A_ext.filter inP6) := by
      have hPermLA : ListPerm (L_ext.filter inP6) (A_ext.filter inP6) := ListPerm.trans hPermP6L hPermP6A.symm
      refine ⟨listPerm_nodup hPermLA hBijPrestL.1,
              fun p hp => (listPerm_mem hPermLA _).mp (hBijPrestL.2.1 p ((listPerm_mem hPermLA p).mpr hp)),
              fun p₁ hp₁ p₂ hp₂ => hBijPrestL.2.2 p₁ ((listPerm_mem hPermLA p₁).mpr hp₁) p₂ ((listPerm_mem hPermLA p₂).mpr hp₂)⟩
    have hCycAext : cycCount f_ext A_ext = cycCount P_rest P6 := by
      have h1 := cycCount_induce_0 inP6 hSplitExt.1 hBijPrestA
        (fun x hx => by
          rcases (hReachesIff x (List.mem_filter.mp hx).1).mp (List.mem_filter.mp hx).2 with ⟨p, hp, hpr⟩
          exact ⟨p, List.mem_filter.mpr ⟨hP6SubAext p hp, List.contains_iff_mem.mpr hp⟩, hpr⟩)
        (fun a₁ ha₁ a₂ ha₂ => inducedReturn_orbitReach_iff hBijExt inP6
          ((listPerm_mem (ListPerm.trans hPermP6L hPermP6A.symm) a₁).mpr ha₁)
          ((listPerm_mem (ListPerm.trans hPermP6L hPermP6A.symm) a₂).mpr ha₂))
      rw [h1, cycCount_perm hBijPrestA hPermP6A]
    have hPortInj : ∀ i ∈ idx6, ∀ j ∈ idx6, dec (canonPort i) = dec (canonPort j) → i = j := by
      intro i hi j hj hEq
      have hCEq := hDecInjC (canonPort i) (hAllCanonMem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
        (canonPort j) (hAllCanonMem _ (List.mem_append_left _ (List.mem_map_of_mem hj))) hEq
      simp only [idx6, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases hCEq
    have hIdxPort : ∀ i ∈ idx6, idxInList P6 0 (dec (canonPort i)) = i := by
      intro i hi
      have hNe : ∀ a b, a ∈ idx6 → b ∈ idx6 → a ≠ b → (dec (canonPort a) == dec (canonPort b)) = false :=
        fun a b ha hb hne => by cases h : (dec (canonPort a) == dec (canonPort b)); rfl; exact False.elim (hne (hPortInj a ha b hb (eq_of_beq h)))
      simp only [idx6, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (
        unfold P6 canonPorts idx6
        simp only [List.map_cons, List.map_nil, idxInList]
        repeat first
          | rw [beq_refl_pure]; simp only [ite_true]
          | (rw [hNe _ _ (by decide) (by decide) (by decide)]; simp only [Bool.false_eq_true, ite_false]))
    have hPortOfIdx : ∀ p ∈ P6, ∃ i ∈ idx6, p = dec (canonPort i) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    have hConjP : ∀ i ∈ idx6, dec (canonPort (P_nat i)) = P_rest (dec (canonPort i)) := by
      intro i hi
      have hpF : dec (canonPort i) ∈ L_ext.filter inP6 :=
        List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hi)),
          List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hi))⟩
      have hPrP6 : P_rest (dec (canonPort i)) ∈ P6 :=
        List.contains_iff_mem.mp (List.mem_filter.mp (hBijPrestL.2.1 _ hpF)).2
      rcases hPortOfIdx _ hPrP6 with ⟨j, hj, hEq⟩
      unfold P_nat; rw [hEq, hIdxPort j hj]
    have hBijPnat : IsBijOn P_nat idx6 := by
      refine ⟨nodup_idx6, ?_, ?_⟩
      · intro i hi
        have hpF : dec (canonPort i) ∈ L_ext.filter inP6 :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hi)),
            List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hi))⟩
        rcases hPortOfIdx _ (List.contains_iff_mem.mp (List.mem_filter.mp (hBijPrestL.2.1 _ hpF)).2) with ⟨j, hj, hEq⟩
        change idxInList P6 0 (inducedReturn f_ext inP6 (L_ext.length + 1) (dec (canonPort i))) ∈ idx6
        rw [hEq, hIdxPort j hj]; exact hj
      · intro a ha b hb hEq
        have hpaF : dec (canonPort a) ∈ L_ext.filter inP6 :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem ha)),
            List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem ha))⟩
        have hpbF : dec (canonPort b) ∈ L_ext.filter inP6 :=
          List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hb)),
            List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_map_of_mem hb))⟩
        have hPrEq : P_rest (dec (canonPort a)) = P_rest (dec (canonPort b)) := by
          rw [← hConjP a ha, ← hConjP b hb, hEq]
        exact hPortInj a ha b hb (hBijPrestL.2.2 _ hpaF _ hpbF hPrEq)
    have hCycPnatEq : cycCount P_nat idx6 = cycCount P_rest P6 := by
      have hEqP6 : idx6.map (fun i => dec (canonPort i)) = P6 := by
        unfold P6 canonPorts; rw [List.map_map]; rfl
      rw [← hEqP6]
      exact cycCount_map_bij (fun i => dec (canonPort i)) hBijPnat hPortInj hConjP
    have hCycExtSplit : cycCount f_ext L_ext = cycCount f_ext B_ext + cycCount P_nat idx6 := by
      rw [hSplitExt.2.2]
      change cycCount f_ext A_ext + cycCount f_ext B_ext = _
      rw [hCycAext, ← hCycPnatEq, Nat.add_comm]
    have hCompIterSig : ∀ m u, u ∈ L_ext → comp_final (iter (sigmaOf rest) m u) = comp_final u := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m' ih => intro u hu; rw [iter_succ_right, hCompSig _ (iter_mem hBijSig m' hu), ih u hu]
    have hTopIn : topE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX topE).mp
      ((hMemX (topE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(6, false), by simp [canonInts], rfl⟩)))
    have hMidIn : midE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX midE).mp
      ((hMemX (midE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(7, false), by simp [canonInts], rfl⟩)))
    have hBotIn : botE ∈ inArcs xsX := (mem_allHalfEdges_false_iff xsX botE).mp
      ((hMemX (botE, false)).mpr (Or.inr (List.mem_map.mpr ⟨(8, false), by simp [canonInts], rfl⟩)))
    have hNextRestStep : ∀ e ∈ inArcs rest,
        nextArcFn xsX e ∈ extArcs ∧ comp_final (e, false) = comp_final (nextArcFn xsX e, false) := by
      intro e heR
      rcases nextArc_total_of_mem rest e heR with ⟨e', hneR, houtR⟩
      have hneX : nextArc xsX e = some e' := by
        have hni := (valid_nodup_in_out hVX).1
        have aux : ∀ (A B : List Crossing) (u : Nat),
            nodupNat (inArcs (A ++ B)) = true → u ∈ inArcs B → nextArc (A ++ B) u = nextArc B u := by
          intro A B u; induction A with
          | nil => intro _ _; rfl
          | cons a as iha =>
            intro hnd' huB
            simp only [List.cons_append, inArcs, List.foldr_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd'
            rcases hnd' with ⟨h1, h2, hndR⟩
            have hInApp : ∀ (ws zs : List Crossing), inArcs (ws ++ zs) = inArcs ws ++ inArcs zs := by
              intro ws zs; induction ws with
              | nil => rfl
              | cons w wr ihw =>
                simp only [List.cons_append, inArcs, List.foldr_cons] at ihw ⊢
                rw [ihw]
            have huIn : u ∈ inArcs (as ++ B) := by rw [hInApp]; exact List.mem_append_right _ huB
            have hne1 : a.inUnder ≠ u := fun h => by
              have hc := List.contains_iff_mem.mpr (List.mem_cons_of_mem a.inOver huIn)
              dsimp only [inArcs] at hc; rw [h, hc] at h1; cases h1
            have hne2 : a.inOver ≠ u := fun h => by
              have hc := List.contains_iff_mem.mpr huIn
              dsimp only [inArcs] at hc; rw [h, hc] at h2; cases h2
            simp only [List.cons_append, nextArc, nat_beq_false_of_ne hne1, nat_beq_false_of_ne hne2,
              Bool.false_eq_true, ite_false]
            exact iha hndR huB
        exact (aux [xTM, xTB, xMB] rest e hni heR).trans hneR
      have hFnEq : nextArcFn xsX e = e' := by unfold nextArcFn; rw [hneX]; rfl
      rw [hFnEq]
      have he'OutMem : (e', true) ∈ allHalfEdges rest := (mem_allHalfEdges_true_iff rest e').mpr houtR
      have he'Ext : e' ∈ extArcs := by
        have hL : (e', true) ∈ L_ext := List.mem_append_left P6 he'OutMem
        exact (hExtArcsMem e').mpr ⟨hOppExt _ hL, hL⟩
      have hOrb := nextArc_same_crossing_orbit rest e e' hndXSplit.2.1 hneR
      rcases hOrb with ⟨m, hm⟩
      have heMemL : (e, false) ∈ L_ext := List.mem_append_left P6 ((mem_allHalfEdges_false_iff rest e).mpr heR)
      have hC1 : comp_final (e, false) = comp_final (e', true) := by
        rw [← hm, hCompIterSig m (e, false) heMemL]
      exact ⟨he'Ext, hC1.trans (hCompArc e' he'Ext).symm⟩
    have hInXsSplit : ∀ e ∈ extArcs, e = tIn ∨ e = mIn ∨ e = bIn ∨ e ∈ inArcs rest := by
      intro e he
      have heIn := (List.mem_filter.mp he).1
      have heNotInt := (List.mem_filter.mp he).2
      simp only [Bool.not_eq_true'] at heNotInt
      have hNotT : e ≠ topE := ((isInt3_eq_false_iff ..).mp heNotInt).1
      have hNotM : e ≠ midE := ((isInt3_eq_false_iff ..).mp heNotInt).2.1
      have hNotB : e ≠ botE := ((isInt3_eq_false_iff ..).mp heNotInt).2.2
      have hF : (e, false) ∈ L_ext := ((hExtArcsMem e).mp he).1
      rcases List.mem_append.mp hF with hR | hP
      · exact Or.inr (Or.inr (Or.inr ((mem_allHalfEdges_false_iff rest e).mp hR)))
      · rcases List.mem_map.mp hP with ⟨w, hw, hEq⟩
        simp only [canonPorts, idx6, List.map_cons, List.map_nil, canonPort, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [dec, decHE, cVal, r3CanonVal, Prod.mk.injEq] at hEq
        · exact Or.inl hEq.1.symm
        · exact False.elim (Bool.noConfusion hEq.2)
        · exact Or.inr (Or.inl hEq.1.symm)
        · exact False.elim (Bool.noConfusion hEq.2)
        · exact Or.inr (Or.inr (Or.inl hEq.1.symm))
        · exact False.elim (Bool.noConfusion hEq.2)
    have hAllCompIn3 : ∀ h ∈ L_ext,
        comp_final h ∈ [comp_final (tIn, false), comp_final (mIn, false), comp_final (bIn, false)] := by
      intro h hh
      have heExt : h.1 ∈ extArcs := by
        have hOpp := hOppExt h hh
        apply (hExtArcsMem h.1).mpr
        rcases h with ⟨e, fl⟩; cases fl; exact ⟨hh, hOpp⟩; exact ⟨hOpp, hh⟩
      have hEqF : comp_final h = comp_final (h.1, false) := by
        rcases h with ⟨e, fl⟩; cases fl; rfl; exact (hCompArc e heExt).symm
      rw [hEqF]
      have heIn : h.1 ∈ inArcs xsX := (List.mem_filter.mp heExt).1
      rcases valid_nextArc_all_reach xTM (xTB :: xMB :: rest) hVX h.1 heIn topE hTopIn with ⟨m, hm⟩
      have auxWalk : ∀ (k : Nat) (e : Nat), e ∈ extArcs → iter (nextArcFn xsX) k e = topE →
          comp_final (e, false) ∈ [comp_final (tIn, false), comp_final (mIn, false), comp_final (bIn, false)] := by
        intro k; induction k with
        | zero =>
          intro e he hEq
          have hF := (List.mem_filter.mp he).2
          simp only [Bool.not_eq_true'] at hF
          exact False.elim (((isInt3_eq_false_iff ..).mp hF).1 hEq)
        | succ k' ih =>
          intro e he hEq
          rcases hInXsSplit e he with rfl | rfl | rfl | heR
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          · have ⟨he'Ext, hCEq⟩ := hNextRestStep e heR
            rw [hCEq]
            exact ih (nextArcFn xsX e) he'Ext hEq
      exact auxWalk m h.1 heExt hm
    have hCextLe3 : numComps comp_final L_ext ≤ 3 := numComps_le_list_len hAllCompIn3
    have hCextEqP6 : numComps comp_final L_ext = numComps comp_final P6 := by
      apply numComps_eq_of_same_image
      intro c; constructor
      · intro hc
        rcases List.mem_map.mp hc with ⟨h, hh, rfl⟩
        rcases List.mem_cons.mp (hAllCompIn3 h hh) with h1 | h2
        · rw [h1]; exact List.mem_map.mpr ⟨(tIn, false), List.mem_map.mpr ⟨(0, false), by simp [canonPorts, idx6, canonPort], rfl⟩, rfl⟩
        · rcases List.mem_cons.mp h2 with h3 | h4
          · rw [h3]; exact List.mem_map.mpr ⟨(mIn, false), List.mem_map.mpr ⟨(2, false), by simp [canonPorts, idx6, canonPort], rfl⟩, rfl⟩
          · rcases List.mem_cons.mp h4 with h5 | hn
            · rw [h5]; exact List.mem_map.mpr ⟨(bIn, false), List.mem_map.mpr ⟨(4, false), by simp [canonPorts, idx6, canonPort], rfl⟩, rfl⟩
            · cases hn
      · intro hc
        rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, List.mem_append_right _ hp, rfl⟩
    have hBijPrestP6 : IsBijOn P_rest P6 := by
      refine ⟨hndP6,
              fun p hp => (listPerm_mem hPermP6L _).mp (hBijPrestL.2.1 p ((listPerm_mem hPermP6L p).mpr hp)),
              fun p₁ hp₁ p₂ hp₂ => hBijPrestL.2.2 p₁ ((listPerm_mem hPermP6L p₁).mpr hp₁) p₂ ((listPerm_mem hPermP6L p₂).mpr hp₂)⟩
    have hCompConstPrest : ∀ p ∈ P6, comp_final (P_rest p) = comp_final p := by
      intro p hp
      have auxIt : ∀ m u, u ∈ L_ext → comp_final (iter f_ext m u) = comp_final u := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m' ih => intro u hu; rw [iter_succ_right, hCompFext _ (iter_mem hBijExt m' hu), ih u hu]
      exact auxIt (inducedTime f_ext inP6 (L_ext.length + 1) p) p (List.mem_append_right _ hp)
    have ⟨hCextLeCyc, hCextSep⟩ := numComps_le_cycCount_and_sep comp_final P6.length P6 (Nat.le_refl _) hBijPrestP6 hCompConstPrest
    rw [← hCextEqP6, ← hCycPnatEq] at hCextLeCyc hCextSep
    have hFcX : faceCount ⟨xsX⟩ = rest.length + 5 := by
      have h := hVX; simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true, beq_iff_eq] at h
      have h1 := h.2; simp only [xsX, List.length_cons] at h1 ⊢; omega
    have hFcY : faceCount ⟨xsY⟩ = rest.length + 5 := by
      have h := hVY; simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true, beq_iff_eq] at h
      have h1 := h.2; simp only [xsY, List.length_cons] at h1 ⊢; omega
    let cP := cycCount P_nat idx6
    let cX := cycCount (fun i => pX (P_nat i)) idx6
    let cY := cycCount (fun i => pY (P_nat i)) idx6
    let Cext := numComps comp_final L_ext
    have hIneqX : 8 + cP ≤ 2 * Cext + cX := by
      change faceCount ⟨xsX⟩ = cycCount f_ext B_ext + cX at hSplitDX
      change cycCount f_ext L_ext = cycCount f_ext B_ext + cP at hCycExtSplit
      omega
    have hIneqY : 8 + cP ≤ 2 * Cext + cY := by
      change faceCount ⟨xsY⟩ = cycCount f_ext B_ext + cY at hSplitDY
      change cycCount f_ext L_ext = cycCount f_ext B_ext + cP at hCycExtSplit
      omega
    have hBijCompX : IsBijOn (fun i => pX (P_nat i)) idx6 := by
      have hPXMem : ∀ i ∈ idx6, pX i ∈ idx6 := fun i hi => by
        have h4 := List.all_eq_true.mp hBijC i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        rw [tab6_eq pX i hi] at h4
        have hLt : pX i < 6 := h4.1.1
        match h : pX i, hLt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
      have hPXInj : ∀ a ∈ idx6, ∀ b ∈ idx6, pX a = pX b → a = b := fun a ha b hb hEq => by
        have ha4 := List.all_eq_true.mp hBijC a ha
        have hb4 := List.all_eq_true.mp hBijC b hb
        simp only [Bool.and_eq_true, beq_iff_eq] at ha4 hb4
        rw [tab6_eq pX a ha] at ha4; rw [tab6_eq pX b hb] at hb4
        have h1 := ha4.1.2; rw [hEq] at h1; exact h1.symm.trans hb4.1.2
      exact ⟨nodup_idx6, fun i hi => hPXMem _ (hBijPnat.2.1 i hi),
             fun a ha b hb hEq => hBijPnat.2.2 a ha b hb (hPXInj _ (hBijPnat.2.1 a ha) _ (hBijPnat.2.1 b hb) hEq)⟩
    have hCxLe6 : cX ≤ 6 := cycCount_le_length 6 idx6 (Nat.le_refl 6) hBijCompX
    have hNotCx6 : cX ≠ 6 := by
      intro hCx6
      have hIdX := cycCount_eq_length_imp_id hBijCompX hCx6
      let pXtab := tab6 (pX 0) (pX 1) (pX 2) (pX 3) (pX 4) (pX 5)
      let pYtab := tab6 (pY 0) (pY 1) (pY 2) (pY 3) (pY 4) (pY 5)
      let pXinv0 := inv6 pXtab
      let pXinv := tab6 (pXinv0 0) (pXinv0 1) (pXinv0 2) (pXinv0 3) (pXinv0 4) (pXinv0 5)
      have hPNatInv : ∀ i ∈ idx6, P_nat i = pXinv i := by
        intro i hi
        have h4 := List.all_eq_true.mp hBijC (P_nat i) (hBijPnat.2.1 i hi)
        simp only [Bool.and_eq_true, beq_iff_eq] at h4
        have hEq : pXinv (pXtab (P_nat i)) = P_nat i := h4.1.2
        dsimp only [pXtab] at hEq
        rw [tab6_eq pX (P_nat i) (hBijPnat.2.1 i hi), hIdX i hi] at hEq
        exact hEq.symm
      have hCyEq4 : cY = 4 := by
        have hCong : cycCount (fun i => pY (P_nat i)) idx6 = cycCount (fun i => pYtab (pXinv i)) idx6 := by
          have hBij4 : IsBijOn (fun i => pY (P_nat i)) idx6 := by
            have hChkY := checkOneTuple_true (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB
            unfold checkOneTuple at hChkY; rw [hNP_Y] at hChkY
            simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hChkY
            have hBijCY := hChkY.1.1.2
            have hPYMem : ∀ i ∈ idx6, pY i ∈ idx6 := fun i hi => by
              have h4 := List.all_eq_true.mp hBijCY i hi
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
              rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) i hi] at h4
              have hLt : pY i < 6 := h4.1.1
              match h : pY i, hLt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
            have hPYInj : ∀ a ∈ idx6, ∀ b ∈ idx6, pY a = pY b → a = b := fun a ha b hb hEq => by
              have ha4 := List.all_eq_true.mp hBijCY a ha
              have hb4 := List.all_eq_true.mp hBijCY b hb
              simp only [Bool.and_eq_true, beq_iff_eq] at ha4 hb4
              rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) a ha] at ha4
              rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) b hb] at hb4
              dsimp only [pY, pYFn] at hEq
              have h1 := ha4.1.2; rw [hEq] at h1; exact h1.symm.trans hb4.1.2
            exact ⟨nodup_idx6, fun i hi => hPYMem _ (hBijPnat.2.1 i hi),
                   fun a ha b hb hEq => hBijPnat.2.2 a ha b hb (hPYInj _ (hBijPnat.2.1 a ha) _ (hBijPnat.2.1 b hb) hEq)⟩
          apply cycCount_congr_on hBij4
          intro i hi
          rw [hPNatInv i hi]
          have hInvMem : pXinv i ∈ idx6 := by
            rw [← hPNatInv i hi]; exact hBijPnat.2.1 i hi
          dsimp only [pYtab]
          exact (tab6_eq pY (pXinv i) hInvMem).symm
        exact hCong.trans (eq_of_beq hIdBadC)
      have hBot : 0 = 1 := by omega
      cases hBot
    have hCxEq5 : cX = 5 := by omega
    have hCpEq3 : cP = 3 := by omega
    have hCextEq3 : Cext = 3 := by omega
    have hCyGe5 : 5 ≤ cY := by omega
    rcases cycCount_eq_pred_imp_transposition hBijCompX (show cX + 1 = idx6.length by rw [hCxEq5]; rfl) with
      ⟨a0, ha0, b0, hb0, habNe, hSwapEq⟩
    have hOrdPair : ∃ a ∈ idx6, ∃ b ∈ idx6, a < b ∧ ∀ i ∈ idx6, pX (P_nat i) = swap6 a b i := by
      dby_cases hlt : a0 < b0
      · exact ⟨a0, ha0, b0, hb0, hlt, hSwapEq⟩
      · refine ⟨b0, hb0, a0, ha0, by omega, fun i hi => ?_⟩
        rw [hSwapEq i hi]; unfold swap6
        cases h1 : (i == a0) <;> cases h2 : (i == b0)
        · rfl
        · simp only [Bool.false_eq_true, ite_false, ite_true]
        · simp only [Bool.false_eq_true, ite_false, ite_true]
        · exact False.elim (habNe ((eq_of_beq h1).symm.trans (eq_of_beq h2)))
    rcases hOrdPair with ⟨a, ha, b, hb, hab, hSwap⟩
    let pXtab := tab6 (pX 0) (pX 1) (pX 2) (pX 3) (pX 4) (pX 5)
    let pYtab := tab6 (pY 0) (pY 1) (pY 2) (pY 3) (pY 4) (pY 5)
    let pXinv0 := inv6 pXtab
    let pXinv := tab6 (pXinv0 0) (pXinv0 1) (pXinv0 2) (pXinv0 3) (pXinv0 4) (pXinv0 5)
    have hPNatEq : ∀ i ∈ idx6, P_nat i = pXinv (swap6 a b i) := by
      intro i hi
      have h4 := List.all_eq_true.mp hBijC (P_nat i) (hBijPnat.2.1 i hi)
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      have hEq : pXinv (pXtab (P_nat i)) = P_nat i := h4.1.2
      dsimp only [pXtab] at hEq
      rw [tab6_eq pX (P_nat i) (hBijPnat.2.1 i hi), hSwap i hi] at hEq
      exact hEq.symm
    have hPairAB := List.all_eq_true.mp (List.all_eq_true.mp hPairsC a ha) b hb
    rw [ite_eq_left hab] at hPairAB
    have hCycP3 : cycCount (fun x => pXinv (swap6 a b x)) idx6 = 3 := by
      rw [← cycCount_congr_on hBijPnat hPNatEq]; exact hCpEq3
    have hCycY5 : 5 ≤ cycCount (fun x => pYtab (pXinv (swap6 a b x))) idx6 := by
      have hBijY : IsBijOn (fun i => pY (P_nat i)) idx6 := by
        have hChkY := checkOneTuple_true (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB
        unfold checkOneTuple at hChkY; rw [hNP_Y] at hChkY
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hChkY
        have hBijCY := hChkY.1.1.2
        have hPYMem : ∀ i ∈ idx6, pY i ∈ idx6 := fun i hi => by
          have h4 := List.all_eq_true.mp hBijCY i hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
          rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) i hi] at h4
          have hLt : pY i < 6 := h4.1.1
          match h : pY i, hLt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
        have hPYInj : ∀ x ∈ idx6, ∀ y ∈ idx6, pY x = pY y → x = y := fun x hx y hy hEq => by
          have hx4 := List.all_eq_true.mp hBijCY x hx
          have hy4 := List.all_eq_true.mp hBijCY y hy
          simp only [Bool.and_eq_true, beq_iff_eq] at hx4 hy4
          rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) x hx] at hx4
          rw [tab6_eq (pXFn (!tOrd) (!mOrd) (!bOrd) pTM pTB pMB) y hy] at hy4
          dsimp only [pY, pYFn] at hEq
          have h1 := hx4.1.2; rw [hEq] at h1; exact h1.symm.trans hy4.1.2
        exact ⟨nodup_idx6, fun i hi => hPYMem _ (hBijPnat.2.1 i hi),
               fun x hx y hy hEq => hBijPnat.2.2 x hx y hy (hPYInj _ (hBijPnat.2.1 x hx) _ (hBijPnat.2.1 y hy) hEq)⟩
      have hCong : cycCount (fun i => pY (P_nat i)) idx6 = cycCount (fun x => pYtab (pXinv (swap6 a b x))) idx6 :=
        cycCount_congr_on hBijY (fun i hi => by
          rw [← hPNatEq i hi]; dsimp only [pYtab]; exact (tab6_eq pY (P_nat i) (hBijPnat.2.1 i hi)).symm)
      rw [← hCong]; exact hCyGe5
    have hCondTrue : ((cycCount (fun x => pXinv (swap6 a b x)) idx6 == 3) &&
        decide (5 ≤ cycCount (fun x => pYtab (pXinv (swap6 a b x))) idx6)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hCycP3, hCycY5⟩
    have hPairAB' : ((pXinv (swap6 a b 0) == 1 && pXinv (swap6 a b 1) == 0) ||
        (pXinv (swap6 a b 2) == 3 && pXinv (swap6 a b 3) == 2) ||
        (pXinv (swap6 a b 4) == 5 && pXinv (swap6 a b 5) == 4)) = true := by
      have hCondRaw : ((cycCount (fun x => pXinv (swap6 a b x)) idx6 == 3) = true ∧
          5 ≤ cycCount (fun x => pYtab (pXinv (swap6 a b x))) idx6) := by
        exact ⟨by rw [hCycP3]; rfl, hCycY5⟩
      dsimp only [pXinv, pXinv0, pXtab, pYtab, pX, pY] at hCondTrue hCondRaw ⊢
      split at hPairAB
      · exact hPairAB
      · rename_i hNeg
        exact False.elim (hNeg ((Bool.and_eq_true _ _).mp hCondTrue))
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hPairAB'
    have h2Cyc : (P_nat 0 = 1 ∧ P_nat 1 = 0) ∨ (P_nat 2 = 3 ∧ P_nat 3 = 2) ∨ (P_nat 4 = 5 ∧ P_nat 5 = 4) := by
      rcases hPairAB' with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl ⟨(hPNatEq 0 (by decide)).trans h1, (hPNatEq 1 (by decide)).trans h2⟩
      · exact Or.inr (Or.inl ⟨(hPNatEq 2 (by decide)).trans h1, (hPNatEq 3 (by decide)).trans h2⟩)
      · exact Or.inr (Or.inr ⟨(hPNatEq 4 (by decide)).trans h1, (hPNatEq 5 (by decide)).trans h2⟩)
    have hSep : ∀ i ∈ idx6, ∀ j ∈ idx6,
        comp_final (dec (canonPort i)) = comp_final (dec (canonPort j)) → OrbitReach P_nat i j := by
      intro i hi j hj hEqC
      have hOrbP := hCextSep (by omega)
        (dec (canonPort i)) (List.mem_map_of_mem (List.mem_map_of_mem hi))
        (dec (canonPort j)) (List.mem_map_of_mem (List.mem_map_of_mem hj)) hEqC
      rcases hOrbP with ⟨m, hm⟩
      have hIterConj : ∀ t k, k ∈ idx6 → iter P_rest t (dec (canonPort k)) = dec (canonPort (iter P_nat t k)) := by
        intro t; induction t with
        | zero => intro _ _; rfl
        | succ t' iht =>
          intro k hk
          change iter P_rest t' (P_rest (dec (canonPort k))) = _
          rw [← hConjP k hk]
          exact iht (P_nat k) (hBijPnat.2.1 k hk)
      rw [hIterConj m i hi] at hm
      exact ⟨m, hPortInj _ (iter_mem hBijPnat m hi) j hj hm⟩
    have hNotReachOf2Cyc : ∀ u v w, P_nat u = v → P_nat v = u → w ≠ u → w ≠ v → ¬ OrbitReach P_nat v w := by
      intro u v w huv hvu hwu hwv ⟨m, hm⟩
      have aux : ∀ t, iter P_nat t v = v ∨ iter P_nat t v = u := by
        intro t; induction t with
        | zero => exact Or.inl rfl
        | succ t' iht =>
          rw [iter_succ_right]; rcases iht with h1 | h2
          · rw [h1, hvu]; exact Or.inr rfl
          · rw [h2, huv]; exact Or.inl rfl
      rcases aux m with h1 | h2
      · exact hwv (hm.symm.trans h1)
      · exact hwu (hm.symm.trans h2)
    have hStrandNext :
        nextArcFn xsX tIn = topE ∧ nextArcFn xsX topE = tOut ∧
        nextArcFn xsX mIn = midE ∧ nextArcFn xsX midE = mOut ∧
        nextArcFn xsX bIn = botE ∧ nextArcFn xsX botE = bOut := by
      have hni := (valid_nodup_in_out hVX).1
      unfold IsR3Triangle at hR3
      cases tOrd <;> cases mOrd <;> cases bOrd <;> (
        simp only [Bool.false_eq_true, ite_false, ite_true] at hR3
        rcases hR3 with ⟨_, _, _, rfl, rfl, rfl, _, _, _⟩
        simp only [inArcs, List.foldr_cons, mkIO_inUnder, mkIO_inOver] at hni
        have hi := nodupNat_6_ne _ _ _ _ _ _ _ hni
        have hne : ∀ u v : Nat, u ≠ v → (u == v) = false := fun u v h => nat_beq_false_of_ne h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
          unfold nextArcFn
          repeat first
            | rfl
            | (unfold nextArc; simp only [mkIO_inUnder, mkIO_inOver, mkIO_outUnder, mkIO_outOver])
            | rw [nat_beq_refl_pure]
            | rw [hne _ _ hi.1] | rw [hne _ _ hi.1.symm]
            | rw [hne _ _ hi.2.1] | rw [hne _ _ hi.2.1.symm]
            | rw [hne _ _ hi.2.2.1] | rw [hne _ _ hi.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.1] | rw [hne _ _ hi.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
            | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2] | rw [hne _ _ hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
            | rw [ite_eq_left rfl]
            | rw [ite_eq_right (by decide : false ≠ true)]))
    have hIsolContra : ∀ (sIn sOut sInt otherInt : Nat),
        sInt ∈ inArcs xsX → otherInt ∈ inArcs xsX →
        isInt3 topE midE botE sInt = true → isInt3 topE midE botE otherInt = true →
        sInt ≠ otherInt →
        nextArcFn xsX sIn = sInt → nextArcFn xsX sInt = sOut →
        sOut ∈ extArcs →
        (tIn ≠ sIn → comp_final (tIn, false) ≠ comp_final (sOut, true)) →
        (mIn ≠ sIn → comp_final (mIn, false) ≠ comp_final (sOut, true)) →
        (bIn ≠ sIn → comp_final (bIn, false) ≠ comp_final (sOut, true)) →
        False := by
      intro sIn sOut sInt otherInt hsIntIn hOthIn hsInt3 hOthInt3 hNeInt hStepIn hStepOut hsOutExt hNeT hNeM hNeB
      let inStrand : Nat → Bool := fun e =>
        (e == sInt) || (!isInt3 topE midE botE e && (comp_final (e, false) == comp_final (sOut, true)))
      have hStartTrue : inStrand sInt = true := by unfold inStrand; rw [nat_beq_refl_pure]; rfl
      have hOthFalse : inStrand otherInt = false := by
        unfold inStrand; rw [nat_beq_false_of_ne hNeInt.symm, hOthInt3]; rfl
      have hClosed : ∀ e ∈ inArcs xsX, inStrand e = true → inStrand (nextArcFn xsX e) = true := by
        intro e heIn hS
        unfold inStrand at hS; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hS
        rcases hS with rfl | ⟨heNotInt, hCompEq⟩
        · rw [hStepOut]
          have hsOutNotInt : isInt3 topE midE botE sOut = false := by
            have := (List.mem_filter.mp hsOutExt).2; simp only [Bool.not_eq_true'] at this; exact this
          unfold inStrand; rw [Bool.or_eq_true]; apply Or.inr
          rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
          exact ⟨hsOutNotInt, hCompArc sOut hsOutExt⟩
        · have heExt : e ∈ extArcs := List.mem_filter.mpr ⟨heIn, by rw [heNotInt]; rfl⟩
          rcases hInXsSplit e heExt with heq | heq | heq | heR
          · rw [heq] at hCompEq ⊢
            dby_cases hEq : tIn = sIn
            · rw [hEq, hStepIn]; exact hStartTrue
            · exact False.elim (hNeT hEq hCompEq)
          · rw [heq] at hCompEq ⊢
            dby_cases hEq : mIn = sIn
            · rw [hEq, hStepIn]; exact hStartTrue
            · exact False.elim (hNeM hEq hCompEq)
          · rw [heq] at hCompEq ⊢
            dby_cases hEq : bIn = sIn
            · rw [hEq, hStepIn]; exact hStartTrue
            · exact False.elim (hNeB hEq hCompEq)
          · have ⟨he'Ext, hCEq⟩ := hNextRestStep e heR
            have he'NotInt : isInt3 topE midE botE (nextArcFn xsX e) = false := by
              have := (List.mem_filter.mp he'Ext).2; simp only [Bool.not_eq_true'] at this; exact this
            unfold inStrand; rw [Bool.or_eq_true]; apply Or.inr
            rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
            exact ⟨he'NotInt, hCEq.symm.trans hCompEq⟩
      rcases valid_nextArc_all_reach xTM (xTB :: xMB :: rest) hVX sInt hsIntIn otherInt hOthIn with ⟨m, hm⟩
      have hBijNA := valid_nextArcFn_isBijOn ⟨xsX⟩ hVX
      have hIterClosed : ∀ k, inStrand (iter (nextArcFn xsX) k sInt) = true := by
        intro k; induction k with
        | zero => exact hStartTrue
        | succ k' ihk => rw [iter_succ_right]; exact hClosed _ (iter_mem hBijNA k' hsIntIn) ihk
      have hT := hIterClosed m; rw [hm, hOthFalse] at hT; cases hT
    have hPortExt : tOut ∈ extArcs ∧ mOut ∈ extArcs ∧ bOut ∈ extArcs := by
      have h1 : (tOut, true) ∈ L_ext := List.mem_append_right _ (List.mem_map.mpr ⟨(1, true), by decide, rfl⟩)
      have h2 : (mOut, true) ∈ L_ext := List.mem_append_right _ (List.mem_map.mpr ⟨(3, true), by decide, rfl⟩)
      have h3 : (bOut, true) ∈ L_ext := List.mem_append_right _ (List.mem_map.mpr ⟨(5, true), by decide, rfl⟩)
      exact ⟨(hExtArcsMem tOut).mpr ⟨hOppExt _ h1, h1⟩,
             (hExtArcsMem mOut).mpr ⟨hOppExt _ h2, h2⟩,
             (hExtArcsMem bOut).mpr ⟨hOppExt _ h3, h3⟩⟩
    have hIntNe : topE ≠ midE ∧ topE ≠ botE ∧ midE ≠ botE := ⟨hR3.1, hR3.2.1, hR3.2.2.1⟩
    rcases h2Cyc with ⟨h01, h10⟩ | ⟨h23, h32⟩ | ⟨h45, h54⟩
    · exact hIsolContra tIn tOut topE midE hTopIn hMidIn
        ((isInt3_eq_true_iff ..).mpr (Or.inl rfl)) ((isInt3_eq_true_iff ..).mpr (Or.inr (Or.inl rfl)))
        hIntNe.1 hStrandNext.1 hStrandNext.2.1 hPortExt.1
        (fun h => False.elim (h rfl))
        (fun _ hEq => hNotReachOf2Cyc 0 1 2 h01 h10 (by decide) (by decide)
          (hSep 1 (by decide) 2 (by decide) hEq.symm))
        (fun _ hEq => hNotReachOf2Cyc 0 1 4 h01 h10 (by decide) (by decide)
          (hSep 1 (by decide) 4 (by decide) hEq.symm))
    · exact hIsolContra mIn mOut midE topE hMidIn hTopIn
        ((isInt3_eq_true_iff ..).mpr (Or.inr (Or.inl rfl))) ((isInt3_eq_true_iff ..).mpr (Or.inl rfl))
        hIntNe.1.symm hStrandNext.2.2.1 hStrandNext.2.2.2.1 hPortExt.2.1
        (fun _ hEq => hNotReachOf2Cyc 2 3 0 h23 h32 (by decide) (by decide)
          (hSep 3 (by decide) 0 (by decide) hEq.symm))
        (fun h => False.elim (h rfl))
        (fun _ hEq => hNotReachOf2Cyc 2 3 4 h23 h32 (by decide) (by decide)
          (hSep 3 (by decide) 4 (by decide) hEq.symm))
    · exact hIsolContra bIn bOut botE topE hBotIn hTopIn
        ((isInt3_eq_true_iff ..).mpr (Or.inr (Or.inr rfl))) ((isInt3_eq_true_iff ..).mpr (Or.inl rfl))
        hIntNe.2.1.symm hStrandNext.2.2.2.2.1 hStrandNext.2.2.2.2.2 hPortExt.2.2
        (fun _ hEq => hNotReachOf2Cyc 4 5 0 h45 h54 (by decide) (by decide)
          (hSep 5 (by decide) 0 (by decide) hEq.symm))
        (fun _ hEq => hNotReachOf2Cyc 4 5 2 h45 h54 (by decide) (by decide)
          (hSep 5 (by decide) 2 (by decide) hEq.symm))
        (fun h => False.elim (h rfl))
  · rfl

#print axioms r3_valid_implies_planar

end MainTheorem

end OP1GoeritzR3Planar
