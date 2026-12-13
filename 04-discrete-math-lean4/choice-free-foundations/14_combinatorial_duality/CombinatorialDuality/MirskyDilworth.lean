-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  CombinatorialDuality.MirskyDilworth
  Choice-free universal proofs of Mirsky's Theorem (height = minimum antichain
  cover) and Dilworth's Theorem (width = minimum chain partition) for all
  finite posets `(Fin n, le)`.
-/

import CombinatorialDuality.KonigEgervary

namespace CombinatorialDuality

/-- A finite partially ordered set on `Fin n`. -/
structure FinPoset (n : Nat) where
  le : Fin n → Fin n → Bool
  refl : ∀ x, le x x = true
  antisymm : ∀ x y, le x y = true → le y x = true → x = y
  trans : ∀ x y z, le x y = true → le y z = true → le x z = true

/-- Strict order `x < y` in a finite poset. -/
def FinPoset.lt {n : Nat} (P : FinPoset n) (x y : Fin n) : Bool :=
  P.le x y && !decide (x = y)

theorem FinPoset.lt_iff {n : Nat} (P : FinPoset n) (x y : Fin n) :
    P.lt x y = true ↔ P.le x y = true ∧ x ≠ y := by
  unfold FinPoset.lt
  constructor
  · intro h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨h1, ?_⟩
    intro heq
    subst heq
    simp at h2
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem FinPoset.lt_irrefl {n : Nat} (P : FinPoset n) (x : Fin n) :
    P.lt x x = false := by
  unfold FinPoset.lt
  simp

theorem FinPoset.lt_trans {n : Nat} (P : FinPoset n) {x y z : Fin n}
    (hxy : P.lt x y = true) (hyz : P.lt y z = true) : P.lt x z = true := by
  rcases (P.lt_iff x y).mp hxy with ⟨h1, hne1⟩
  rcases (P.lt_iff y z).mp hyz with ⟨h2, _⟩
  apply (P.lt_iff x z).mpr
  refine ⟨P.trans x y z h1 h2, ?_⟩
  intro heq
  subst heq
  exact hne1 (P.antisymm x y h1 h2)

/-- A chain (totally ordered subset) in `P`. -/
def IsChain {n : Nat} (P : FinPoset n) (C : Fin n → Bool) : Prop :=
  ∀ x y, C x = true → C y = true → P.le x y = true ∨ P.le y x = true

/-- An antichain (pairwise incomparable subset) in `P`. -/
def IsAntichain {n : Nat} (P : FinPoset n) (A : Fin n → Bool) : Prop :=
  ∀ x y, A x = true → A y = true → P.le x y = true → x = y

/-- A partition/coloring of `S ⊆ Fin n` into `k` antichains. -/
def IsAntichainPartition {n : Nat} (P : FinPoset n) (S : Fin n → Bool)
    (k : Nat) (col : Fin n → Nat) : Prop :=
  (∀ x, S x = true → col x < k) ∧
  (∀ x y, S x = true → S y = true → col x = col y → P.le x y = true → x = y)

/-- A partition/coloring of `S ⊆ Fin n` into `k` chains. -/
def IsChainPartition {n : Nat} (P : FinPoset n) (S : Fin n → Bool)
    (k : Nat) (col : Fin n → Nat) : Prop :=
  (∀ x, S x = true → col x < k) ∧
  (∀ x y, S x = true → S y = true → col x = col y → P.le x y = true ∨ P.le y x = true)

/-! ### Part A: Mirsky's Theorem -/

/-- Mirsky weak duality: every chain in `S` has size at most the number of antichains
    in any antichain partition of `S`. -/
theorem mirsky_weak_duality {n : Nat} (P : FinPoset n) (S C : Fin n → Bool)
    (k : Nat) (col : Fin n → Nat)
    (hsub : ∀ x, C x = true → S x = true)
    (hC : IsChain P C)
    (hPart : IsAntichainPartition P S k col) :
    card C ≤ k := by
  cases k with
  | zero =>
    have h0 : ∀ x, C x = false := by
      intro x
      cases hCx : C x with
      | false => rfl
      | true =>
        have hlt := hPart.1 x (hsub x hCx)
        omega
    rw [card_eq_zero_iff.mpr h0]
    exact Nat.zero_le 0
  | succ k' =>
    let defK : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
    let g : Fin n → Fin (k' + 1) := fun x =>
      if h : col x < k' + 1 then ⟨col x, h⟩ else defK
    have h := card_le_of_injOn (S := C) (T := fun _ : Fin (k' + 1) => true) g
      (fun _ _ => rfl)
      (fun x y hx hy heq => by
        have hltX : col x < k' + 1 := hPart.1 x (hsub x hx)
        have hltY : col y < k' + 1 := hPart.1 y (hsub y hy)
        have hcolEq : col x = col y := by
          have hv := congrArg Fin.val heq
          dsimp only [g] at hv
          simp only [hltX, hltY, ↓reduceDIte] at hv
          exact hv
        rcases hC x y hx hy with hxy | hyx
        · exact hPart.2 x y (hsub x hx) (hsub y hy) hcolEq hxy
        · exact (hPart.2 y x (hsub y hy) (hsub x hx) hcolEq.symm hyx).symm)
    rw [card_univ] at h
    exact h

/-- Set of elements of `S` strictly above `x`. -/
def strictAbove {n : Nat} (P : FinPoset n) (S : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun y => S y && P.lt x y

/-- Constructively climb strictly upward in `S` from `x` to a maximal element of `S`. -/
def climbToMaximal {n : Nat} (P : FinPoset n) (S : Fin n → Bool) :
    (fuel : Nat) → (x : Fin n) → S x = true → card (strictAbove P S x) ≤ fuel →
    { m : Fin n // S m = true ∧ P.le x m = true ∧ ∀ y, S y = true → P.lt m y = false }
  | 0, x, hx, hfuel =>
    have h0 : ∀ y, strictAbove P S x y = false :=
      card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfuel)
    ⟨x, hx, P.refl x, fun y hy => by
      have hxy := h0 y
      simp only [strictAbove, hy, Bool.true_and] at hxy
      exact hxy⟩
  | fuel + 1, x, hx, hfuel =>
    match hfind : finExists n (strictAbove P S x) with
    | none =>
      ⟨x, hx, P.refl x, fun y hy => by
        have hxy := finExists_none hfind y
        simp only [strictAbove, hy, Bool.true_and] at hxy
        exact hxy⟩
    | some y =>
      have hy_prop := finExists_some hfind
      have hSy : S y = true := (Bool.and_eq_true _ _).mp hy_prop |>.1
      have hlt_xy : P.lt x y = true := (Bool.and_eq_true _ _).mp hy_prop |>.2
      have hlt_card : card (strictAbove P S y) < card (strictAbove P S x) := by
        apply card_lt_of_ssubset (j := y)
        · intro z hz
          have ⟨hSz, hlt_yz⟩ := (Bool.and_eq_true _ _).mp hz
          simp only [strictAbove, hSz, P.lt_trans hlt_xy hlt_yz, Bool.and_self]
        · simp [strictAbove, P.lt_irrefl]
        · simp [strictAbove, hSy, hlt_xy]
      let res := climbToMaximal P S fuel y hSy (by omega)
      ⟨res.1, res.2.1,
        P.trans x y res.1 ((P.lt_iff x y).mp hlt_xy).1 res.2.2.1,
        res.2.2.2⟩

/-- Maximal elements of a subset `S ⊆ Fin n`. -/
def maximalSet {n : Nat} (P : FinPoset n) (S : Fin n → Bool) : Fin n → Bool :=
  fun x => S x && !(finExists n (strictAbove P S x)).isSome

theorem maximalSet_spec {n : Nat} (P : FinPoset n) (S : Fin n → Bool) (x : Fin n) :
    maximalSet P S x = true ↔ S x = true ∧ ∀ y, S y = true → P.lt x y = false := by
  unfold maximalSet
  constructor
  · intro h
    have ⟨hSx, hno⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨hSx, fun y hy => ?_⟩
    cases hfe : finExists n (strictAbove P S x) with
    | some z => simp [hfe] at hno
    | none =>
      have h0 := finExists_none hfe y
      simp only [strictAbove, hy, Bool.true_and] at h0
      exact h0
  · rintro ⟨hSx, hmax⟩
    have hnone : (finExists n (strictAbove P S x)).isSome = false := by
      cases hfe : finExists n (strictAbove P S x) with
      | none => rfl
      | some y =>
        exfalso
        have hp := finExists_some hfe
        have ⟨hSy, hlt⟩ := (Bool.and_eq_true _ _).mp hp
        have hfalse := hmax y hSy
        rw [hfalse] at hlt; contradiction
    simp [hSx, hnone]

theorem maximalSet_antichain {n : Nat} (P : FinPoset n) (S : Fin n → Bool) :
    IsAntichain P (maximalSet P S) := by
  intro x y hx hy hle
  have ⟨_, hmaxX⟩ := (maximalSet_spec P S x).mp hx
  have ⟨hSy, _⟩ := (maximalSet_spec P S y).mp hy
  by_cases heq : x = y
  · exact heq
  · exfalso
    have hlt : P.lt x y = true := (P.lt_iff x y).mpr ⟨hle, heq⟩
    have hfalse := hmaxX y hSy
    rw [hfalse] at hlt; contradiction

/-- Constructive Mirsky induction on `S ⊆ Fin n`: produces `(k, C, col)` with
    `C ⊆ S` a chain of size `k` and `col` a `k`-antichain partition of `S`. -/
theorem mirsky_induction {n : Nat} (P : FinPoset n) (fuel : Nat) :
    ∀ (S : Fin n → Bool), card S ≤ fuel →
    ∃ (k : Nat) (C : Fin n → Bool) (col : Fin n → Nat),
      (∀ x, C x = true → S x = true) ∧
      IsChain P C ∧
      card C = k ∧
      IsAntichainPartition P S k col := by
  induction fuel with
  | zero =>
    intro S hfuel
    have h0 : ∀ x, S x = false := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfuel)
    exact ⟨0, (fun _ => false), (fun _ => 0),
      (fun _ h => nomatch h),
      (fun _ _ h _ => nomatch h),
      card_empty n,
      ⟨fun x hx => by rw [h0 x] at hx; contradiction,
       fun x _ hx _ _ _ => by rw [h0 x] at hx; contradiction⟩⟩
  | succ fuel ih =>
    intro S hfuel
    cases hfindS : finExists n S with
    | none =>
      have h0 := finExists_none hfindS
      exact ⟨0, (fun _ => false), (fun _ => 0),
        (fun _ h => nomatch h),
        (fun _ _ h _ => nomatch h),
        card_empty n,
        ⟨fun x hx => by rw [h0 x] at hx; contradiction,
         fun x _ hx _ _ _ => by rw [h0 x] at hx; contradiction⟩⟩
    | some x₀ =>
      have hSx0 : S x₀ = true := finExists_some hfindS
      let m0 := climbToMaximal P S n x₀ hSx0 (card_le_n _)
      let M := maximalSet P S
      have hMm0 : M m0.1 = true := (maximalSet_spec P S m0.1).mpr ⟨m0.2.1, m0.2.2.2⟩
      let S' : Fin n → Bool := fun x => S x && !M x
      have hcard_lt : card S' < card S := by
        apply card_lt_of_ssubset (j := m0.1)
        · intro x hx
          exact ((Bool.and_eq_true _ _).mp hx).1
        · simp [S', hMm0]
        · exact m0.2.1
      rcases ih S' (by omega) with ⟨k', C', col', hC'sub, hC'chain, hC'card, hPart'⟩
      let col : Fin n → Nat := fun x => if M x then k' else col' x
      have hPart : IsAntichainPartition P S (k' + 1) col := by
        constructor
        · intro x hSx
          dsimp only [col]
          cases hMx : M x with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hS'x : S' x = true := by simp [S', hSx, hMx]
            exact Nat.lt_trans (hPart'.1 x hS'x) (Nat.lt_succ_self k')
        · intro x y hSx hSy hcolEq hle
          dsimp only [col] at hcolEq
          cases hMx : M x with
          | true =>
            cases hMy : M y with
            | true => exact maximalSet_antichain P S x y hMx hMy hle
            | false =>
              exfalso
              simp only [hMx, hMy, ↓reduceIte, Bool.false_eq_true] at hcolEq
              have hS'y : S' y = true := by simp [S', hSy, hMy]
              have hlt := hPart'.1 y hS'y
              omega
          | false =>
            cases hMy : M y with
            | true =>
              exfalso
              simp only [hMx, hMy, ↓reduceIte, Bool.false_eq_true] at hcolEq
              have hS'x : S' x = true := by simp [S', hSx, hMx]
              have hlt := hPart'.1 x hS'x
              omega
            | false =>
              simp only [hMx, hMy, Bool.false_eq_true, ↓reduceIte] at hcolEq
              have hS'x : S' x = true := by simp [S', hSx, hMx]
              have hS'y : S' y = true := by simp [S', hSy, hMy]
              exact hPart'.2 x y hS'x hS'y hcolEq hle
      cases hfindC : finExists n C' with
      | none =>
        have hC'0 : ∀ x, C' x = false := finExists_none hfindC
        have hk'0 : k' = 0 := by rw [← hC'card]; exact card_eq_zero_iff.mpr hC'0
        let C : Fin n → Bool := fun x => decide (x = m0.1)
        refine ⟨k' + 1, C, col, ?_, ?_, ?_, hPart⟩
        · intro x hx
          have hEq : x = m0.1 := of_decide_eq_true hx
          subst hEq
          exact m0.2.1
        · intro x y hx hy
          have hx' : x = m0.1 := of_decide_eq_true hx
          have hy' : y = m0.1 := of_decide_eq_true hy
          subst hx'; subst hy'
          left; exact P.refl _
        · rw [hk'0]; exact card_singleton m0.1
      | some c0 =>
        have hC'c0 : C' c0 = true := finExists_some hfindC
        let cMax := climbToMaximal P C' n c0 hC'c0 (card_le_n _)
        have hcMax_top : ∀ u, C' u = true → P.le u cMax.1 = true := by
          intro u hu
          rcases hC'chain u cMax.1 hu cMax.2.1 with h1 | h2
          · exact h1
          · by_cases heq : cMax.1 = u
            · subst heq; exact P.refl _
            · exfalso
              have hlt : P.lt cMax.1 u = true := (P.lt_iff cMax.1 u).mpr ⟨h2, heq⟩
              have hfalse := cMax.2.2.2 u hu
              rw [hfalse] at hlt; contradiction
        have hcMax_S' : S' cMax.1 = true := hC'sub cMax.1 cMax.2.1
        have hcMax_S : S cMax.1 = true := ((Bool.and_eq_true _ _).mp hcMax_S').1
        have hcMax_notM : M cMax.1 = false := by
          have h := ((Bool.and_eq_true _ _).mp hcMax_S').2
          cases hm : M cMax.1 <;> simp [hm] at h ⊢
        have hcMax_hasAbove : (finExists n (strictAbove P S cMax.1)).isSome = true := by
          dsimp only [M, maximalSet] at hcMax_notM
          simp only [hcMax_S, Bool.true_and, Bool.not_eq_false'] at hcMax_notM
          exact hcMax_notM
        cases hAbove : finExists n (strictAbove P S cMax.1) with
        | none => exfalso; simp [hAbove] at hcMax_hasAbove
        | some y =>
          have hy_prop := finExists_some hAbove
          have hSy : S y = true := ((Bool.and_eq_true _ _).mp hy_prop).1
          have hlt_cMax_y : P.lt cMax.1 y = true := ((Bool.and_eq_true _ _).mp hy_prop).2
          let m' := climbToMaximal P S n y hSy (card_le_n _)
          have hMm' : M m'.1 = true := (maximalSet_spec P S m'.1).mpr ⟨m'.2.1, m'.2.2.2⟩
          have hle_cMax_m' : P.le cMax.1 m'.1 = true :=
            P.trans cMax.1 y m'.1 ((P.lt_iff cMax.1 y).mp hlt_cMax_y).1 m'.2.2.1
          have hm'_notC' : C' m'.1 = false := by
            cases hC'm : C' m'.1 with
            | false => rfl
            | true =>
              exfalso
              have hS'm := hC'sub m'.1 hC'm
              simp [S', hMm'] at hS'm
          let C : Fin n → Bool := fun x => if x = m'.1 then true else C' x
          refine ⟨k' + 1, C, col, ?_, ?_, ?_, hPart⟩
          · intro x hx
            dsimp only [C] at hx
            by_cases hxm : x = m'.1
            · subst hxm; exact m'.2.1
            · simp only [hxm, ↓reduceIte] at hx
              exact ((Bool.and_eq_true _ _).mp (hC'sub x hx)).1
          · intro x y hx hy
            dsimp only [C] at hx hy
            by_cases hxm : x = m'.1
            · subst hxm
              by_cases hym : y = m'.1
              · subst hym; left; exact P.refl _
              · simp only [hym, ↓reduceIte] at hy
                right
                exact P.trans y cMax.1 m'.1 (hcMax_top y hy) hle_cMax_m'
            · simp only [hxm, ↓reduceIte] at hx
              by_cases hym : y = m'.1
              · subst hym
                left
                exact P.trans x cMax.1 m'.1 (hcMax_top x hx) hle_cMax_m'
              · simp only [hym, ↓reduceIte] at hy
                exact hC'chain x y hx hy
          · rw [card_insert_false C' m'.1 hm'_notC', hC'card]

/-- **THEOREM 3A — Universal Mirsky's Theorem (all finite posets).**
    For every finite poset `(Fin n, le)`, there exist `k`, a chain `C` of size `k`,
    and a partition of `Fin n` into `k` antichains; `k` is simultaneously the maximum
    chain size and the minimum number of antichains covering `Fin n`. -/
theorem mirsky_theorem_all_posets (n : Nat) (P : FinPoset n) :
    ∃ (k : Nat) (C : Fin n → Bool) (col : Fin n → Nat),
      IsChain P C ∧
      card C = k ∧
      IsAntichainPartition P (fun _ => true) k col ∧
      (∀ C', IsChain P C' → card C' ≤ k) ∧
      (∀ k' col', IsAntichainPartition P (fun _ => true) k' col' → k ≤ k') := by
  rcases mirsky_induction P n (fun _ => true) (by rw [card_univ]; exact Nat.le_refl n) with
    ⟨k, C, col, _, hC, hCard, hPart⟩
  refine ⟨k, C, col, hC, hCard, hPart, ?_, ?_⟩
  · intro C' hC'
    exact mirsky_weak_duality P (fun _ => true) C' k col (fun _ _ => rfl) hC' hPart
  · intro k' col' hPart'
    rw [← hCard]
    exact mirsky_weak_duality P (fun _ => true) C k' col' (fun _ _ => rfl) hC hPart'

/-! ### Part B: Dilworth's Theorem (via Fulkerson's Konig-Egervary Unification) -/

/-- Dilworth weak duality: every antichain has size at most the number of chains
    in any chain partition. -/
theorem dilworth_weak_duality {n : Nat} (P : FinPoset n) (A : Fin n → Bool)
    (k : Nat) (col : Fin n → Nat)
    (hA : IsAntichain P A)
    (hPart : IsChainPartition P (fun _ => true) k col) :
    card A ≤ k := by
  cases k with
  | zero =>
    have h0 : ∀ x, A x = false := by
      intro x
      cases hAx : A x with
      | false => rfl
      | true =>
        have hlt := hPart.1 x rfl
        omega
    rw [card_eq_zero_iff.mpr h0]
    exact Nat.zero_le 0
  | succ k' =>
    let defK : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
    let g : Fin n → Fin (k' + 1) := fun x =>
      if h : col x < k' + 1 then ⟨col x, h⟩ else defK
    have h := card_le_of_injOn (S := A) (T := fun _ : Fin (k' + 1) => true) g
      (fun _ _ => rfl)
      (fun x y hx hy heq => by
        have hltX : col x < k' + 1 := hPart.1 x rfl
        have hltY : col y < k' + 1 := hPart.1 y rfl
        have hcolEq : col x = col y := by
          have hv := congrArg Fin.val heq
          dsimp only [g] at hv
          simp only [hltX, hltY, ↓reduceDIte] at hv
          exact hv
        rcases hPart.2 x y rfl rfl hcolEq with hxy | hyx
        · exact hA x y hx hy hxy
        · exact (hA y x hy hx hyx).symm)
    rw [card_univ] at h
    exact h

/-- Forward iteration along matched edges `M.matchL`. -/
def iterFwd {n : Nat} {adj : Fin n → Fin n → Bool}
    (M : Matching n n adj) : Nat → Fin n → Option (Fin n)
  | 0, r => some r
  | s + 1, r =>
    match iterFwd M s r with
    | some u => M.matchL u
    | none => none

theorem iterFwd_add {n : Nat} {adj : Fin n → Fin n → Bool}
    (M : Matching n n adj) (a b : Nat) (r u : Fin n)
    (ha : iterFwd M a r = some u) :
    iterFwd M (a + b) r = iterFwd M b u := by
  induction b with
  | zero => simpa [iterFwd] using ha
  | succ b ih =>
    have hEq : a + (b + 1) = (a + b) + 1 := by omega
    rw [hEq]
    simp only [iterFwd, ih]

theorem iterFwd_le {n : Nat} (P : FinPoset n)
    (M : Matching n n (fun i j => P.lt i j)) :
    ∀ (s : Nat) (r x : Fin n), iterFwd M s r = some x → P.le r x = true := by
  intro s
  induction s with
  | zero =>
    intro r x h
    simp [iterFwd] at h
    subst h
    exact P.refl r
  | succ s ih =>
    intro r x h
    simp only [iterFwd] at h
    cases hu : iterFwd M s r with
    | none => rw [hu] at h; contradiction
    | some u =>
      rw [hu] at h
      have hru : P.le r u = true := ih r u hu
      have hlt : P.lt u x = true := M.valid u x h
      exact P.trans r u x hru ((P.lt_iff u x).mp hlt).1

theorem iterFwd_lt_of_pos {n : Nat} (P : FinPoset n)
    (M : Matching n n (fun i j => P.lt i j))
    (s : Nat) (hs : 0 < s) (r x : Fin n) (h : iterFwd M s r = some x) :
    P.lt r x = true := by
  cases s with
  | zero => omega
  | succ s' =>
    simp only [iterFwd] at h
    cases hu : iterFwd M s' r with
    | none => rw [hu] at h; contradiction
    | some u =>
      rw [hu] at h
      have hru : P.le r u = true := iterFwd_le P M s' r u hu
      have hux : P.lt u x = true := M.valid u x h
      rcases (P.lt_iff u x).mp hux with ⟨hle_ux, hne_ux⟩
      apply (P.lt_iff r x).mpr
      refine ⟨P.trans r u x hru hle_ux, ?_⟩
      intro heq
      subst heq
      exact hne_ux (P.antisymm u r hle_ux hru)

theorem iterFwd_prefix_some {n : Nat} {adj : Fin n → Fin n → Bool}
    (M : Matching n n adj) (a b : Nat) (r x : Fin n)
    (hle : a ≤ b) (hb : iterFwd M b r = some x) :
    (iterFwd M a r).isSome = true := by
  induction b generalizing x with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; rw [hb]; rfl
    · simp only [iterFwd] at hb
      cases hu : iterFwd M b r with
      | none => rw [hu] at hb; contradiction
      | some u => exact ih u (by omega) hu

/-- Walk backward along `M.matchR` up to `fuel` steps, returning `(steps, root)`. -/
def backWalk {n : Nat} {adj : Fin n → Fin n → Bool}
    (M : Matching n n adj) : Nat → Fin n → Nat × Fin n
  | 0, x => (0, x)
  | fuel + 1, x =>
    match M.matchR x with
    | none => (0, x)
    | some p =>
      let res := backWalk M fuel p
      (res.1 + 1, res.2)

theorem backWalk_spec {n : Nat} {adj : Fin n → Fin n → Bool}
    (M : Matching n n adj) :
    ∀ (fuel : Nat) (x : Fin n),
      let res := backWalk M fuel x
      iterFwd M res.1 res.2 = some x ∧
      res.1 ≤ fuel ∧
      (res.1 = fuel ∨ M.matchR res.2 = none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x
    exact ⟨rfl, Nat.le_refl 0, Or.inl rfl⟩
  | succ fuel ih =>
    intro x
    simp only [backWalk]
    cases hm : M.matchR x with
    | none =>
      exact ⟨rfl, Nat.zero_le _, Or.inr hm⟩
    | some p =>
      have hih := ih p
      dsimp only at hih ⊢
      refine ⟨?_, Nat.succ_le_succ hih.2.1, ?_⟩
      · simp only [iterFwd, hih.1]
        exact M.consistentRL x p hm
      · rcases hih.2.2 with hEq | hNone
        · left; omega
        · right; exact hNone

/-- In a strict-order matching on `Fin n`, walking backward `n` steps MUST terminate
    at an unmatched root (`M.matchR r = none`), because `n + 1` steps would force a
    strictly increasing chain of `n + 1` distinct elements in `Fin n`. -/
theorem backWalk_n_hits_root {n : Nat} (P : FinPoset n)
    (M : Matching n n (fun i j => P.lt i j)) (x : Fin n) :
    M.matchR (backWalk M n x).2 = none := by
  have hspec := backWalk_spec M n x
  dsimp only at hspec
  rcases hspec.2.2 with hEq | hNone
  · exfalso
    let r := (backWalk M n x).2
    have hIterN : iterFwd M n r = some x :=
      (congrArg (fun d => iterFwd M d r) hEq).symm.trans hspec.1
    have hPre : ∀ s : Fin (n + 1), (iterFwd M s.val r).isSome = true := fun s =>
      iterFwd_prefix_some M s.val n r x (Nat.le_of_lt_succ s.isLt) hIterN
    let g : Fin (n + 1) → Fin n := fun s =>
      match h : iterFwd M s.val r with
      | some u => u
      | none => False.elim (by have hp := hPre s; rw [h] at hp; contradiction)
    have hg_spec : ∀ s : Fin (n + 1), iterFwd M s.val r = some (g s) := by
      intro s
      dsimp only [g]
      split
      · next u hu => exact hu
      · next hu =>
        exfalso
        have hp := hPre s
        rw [hu] at hp; contradiction
    apply no_inj_succ g
    intro s₁ s₂ heq
    by_cases hlt12 : s₁.val < s₂.val
    · exfalso
      have hdiff : s₂.val = s₁.val + (s₂.val - s₁.val) := by omega
      have h2 := hg_spec s₂
      rw [hdiff, iterFwd_add M s₁.val (s₂.val - s₁.val) r (g s₁) (hg_spec s₁)] at h2
      have hlt := iterFwd_lt_of_pos P M (s₂.val - s₁.val) (by omega) (g s₁) (g s₂) h2
      rw [heq, P.lt_irrefl] at hlt
      contradiction
    · by_cases hlt21 : s₂.val < s₁.val
      · exfalso
        have hdiff : s₁.val = s₂.val + (s₁.val - s₂.val) := by omega
        have h1 := hg_spec s₁
        rw [hdiff, iterFwd_add M s₂.val (s₁.val - s₂.val) r (g s₂) (hg_spec s₂)] at h1
        have hlt := iterFwd_lt_of_pos P M (s₁.val - s₂.val) (by omega) (g s₂) (g s₁) h1
        rw [heq, P.lt_irrefl] at hlt
        contradiction
      · exact Fin.ext (by omega)
  · exact hNone

/-- **THEOREM 3B — Universal Dilworth's Theorem (all finite posets).**
    For every finite poset `(Fin n, le)`, there exist `k`, an antichain `A` of size `k`,
    and a partition of `Fin n` into `k` chains; `k` is simultaneously the maximum
    antichain size (width) and the minimum number of chains partitioning `Fin n`.
    Proved constructively via Fulkerson's reduction to Konig-Egervary (zero Choice). -/
theorem dilworth_theorem_all_posets (n : Nat) (P : FinPoset n) :
    ∃ (k : Nat) (A : Fin n → Bool) (col : Fin n → Nat),
      IsAntichain P A ∧
      card A = k ∧
      IsChainPartition P (fun _ => true) k col ∧
      (∀ A', IsAntichain P A' → card A' ≤ k) ∧
      (∀ k' col', IsChainPartition P (fun _ => true) k' col' → k ≤ k') := by
  let adj : Fin n → Fin n → Bool := fun i j => P.lt i j
  let w := konigMinMaxWitness n n adj
  let M : Matching n n adj := w.1.1
  let C : VertexCover n n adj := w.1.2
  have hMC : M.size = C.size := w.2
  -- 1. Extract the antichain `A = { x | ¬coverL x ∧ ¬coverR x }`.
  let A : Fin n → Bool := fun x => !C.coverL x && !C.coverR x
  have hA_anti : IsAntichain P A := by
    intro x y hx hy hle
    by_cases heq : x = y
    · exact heq
    · exfalso
      have hadj : adj x y = true := (P.lt_iff x y).mpr ⟨hle, heq⟩
      have hxL : C.coverL x = false := by
        have h1 := ((Bool.and_eq_true _ _).mp hx).1
        cases h : C.coverL x <;> simp [h] at h1 ⊢
      have hyR : C.coverR y = false := by
        have h2 := ((Bool.and_eq_true _ _).mp hy).2
        cases h : C.coverR y <;> simp [h] at h2 ⊢
      rcases C.covers x y hadj with hL | hR
      · rw [hxL] at hL; contradiction
      · rw [hyR] at hR; contradiction
  have hA_ge : n ≤ C.size + card A := by
    unfold VertexCover.size card
    rw [← finSum_add, ← finSum_add]
    have h1 := finSum_mono (n := n) (f := fun _ => 1)
      (g := fun x => ((if C.coverL x then 1 else 0) + (if C.coverR x then 1 else 0)) +
                     (if A x then 1 else 0))
      (fun x => by
        dsimp only [A]
        by_cases hL : C.coverL x = true <;> by_cases hR : C.coverR x = true <;> simp [hL, hR])
    rw [finSum_const, Nat.mul_one] at h1
    exact h1
  -- 2. Extract the `(n - M.size)`-chain partition via matched directed paths.
  let roots : Fin n → Bool := fun r => (M.matchR r).isNone
  have hRootsCard : card roots = n - M.size := by
    have hRsize := M.size_eq_right
    have hCompl := card_compl (fun r => (M.matchR r).isSome)
    have hEq : card roots = card (fun r => !(M.matchR r).isSome) := by
      apply card_congr
      intro r
      dsimp only [roots]
      cases M.matchR r <;> rfl
    omega
  let k := n - M.size
  let col : Fin n → Nat := fun x => rankInSet roots (backWalk M n x).2
  have hPart : IsChainPartition P (fun _ => true) k col := by
    constructor
    · intro x _
      have hroot : roots (backWalk M n x).2 = true := by
        simp [roots, backWalk_n_hits_root P M x]
      have hlt := rankInSet_lt_card roots (backWalk M n x).2 hroot
      rw [hRootsCard] at hlt
      exact hlt
    · intro x y _ _ hcolEq
      have hrx : roots (backWalk M n x).2 = true := by
        simp [roots, backWalk_n_hits_root P M x]
      have hry : roots (backWalk M n y).2 = true := by
        simp [roots, backWalk_n_hits_root P M y]
      have hSameRoot : (backWalk M n x).2 = (backWalk M n y).2 :=
        rankInSet_inj roots hrx hry hcolEq
      have hxIter := (backWalk_spec M n x).1
      have hyIter := (backWalk_spec M n y).1
      rw [hSameRoot] at hxIter
      let dx := (backWalk M n x).1
      let dy := (backWalk M n y).1
      let r := (backWalk M n y).2
      change iterFwd M dx r = some x at hxIter
      change iterFwd M dy r = some y at hyIter
      by_cases hle : dx ≤ dy
      · left
        have hsplit : dy = dx + (dy - dx) := by omega
        rw [hsplit, iterFwd_add M dx (dy - dx) r x hxIter] at hyIter
        exact iterFwd_le P M (dy - dx) x y hyIter
      · right
        have hsplit : dx = dy + (dx - dy) := by omega
        rw [hsplit, iterFwd_add M dy (dx - dy) r y hyIter] at hxIter
        exact iterFwd_le P M (dx - dy) y x hxIter
  -- 3. Combine weak duality (`card A ≤ k`) with `n ≤ C.size + card A` to get `card A = k`.
  have hA_le : card A ≤ k := dilworth_weak_duality P A k col hA_anti hPart
  have hMle : M.size ≤ n := M.size_le_left
  have hA_eq : card A = k := by omega
  refine ⟨k, A, col, hA_anti, hA_eq, hPart, ?_, ?_⟩
  · intro A' hA'
    exact dilworth_weak_duality P A' k col hA' hPart
  · intro k' col' hPart'
    rw [← hA_eq]
    exact dilworth_weak_duality P A k' col' hA_anti hPart'

end CombinatorialDuality
