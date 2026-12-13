-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import GoeritzFinalWeld

/-!
# Complete Bidirectional `r2_cons` Transport (`GoeritzR2Transport.lean`)

Zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`, zero-`native_decide`
proof of BOTH `r2_cons_forward_glSig` and `r2_cons_backward_glSig` matching the exact
hypotheses `hR2F` and `hR2B` of
`OP1GoeritzFinalWeld.not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3`.

## Structure
- **Section 1:** Choice-free finite-permutation induced-return & `swapOut` orbit lemmas,
  plus `mergeIdx` Goeritz-matrix linearity and `sf2`/`φ2`/`inv2` label bijection.
- **Section 2:** Exact 8-case (`r2Pair`) R2 bigon topology, chain decomposition, and
  crossing-pair structure (covering `o2 ≠ u1`, `o2 = u1 ∧ uFwd = oFwd`, and `o2 = u1 ∧ uFwd ≠ oFwd`).
- **Section 3:** Forward & backward `chartGLSig` transport in all three regimes (Cases A, B, C).
- **Section 4:** Master `r2_cons_forward_glSig` and `r2_cons_backward_glSig` theorems + `#print axioms`.
-/

namespace OP1GoeritzR2Transport

open OP1Unknotting
open OP1Goeritz
open OP1GoeritzMoves
open OP1GoeritzBridge
open OP1GoeritzFinalWeld

/-- Constructive (choice-free) case split using `Decidable`. -/
local macro "dby_cases " h:ident " : " p:term : tactic =>
  `(tactic| refine dite ($p) (fun $h => ?_) (fun $h => ?_))

/-! ## Section 1: Permutation Return-Map, `swapOut` Orbit, `mergeIdx`, and `sf2` Bijection -/

section PermHelpers

set_option linter.unusedSectionVars false

variable {α : Type} [BEq α] [LawfulBEq α]

theorem orbitReach_decidable {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a : α} (ha : a ∈ L) (b : α) :
    OrbitReach f a b ∨ ¬ OrbitReach f a b := by
  cases hc : (orbitList f a (L.length + 1) a [a]).contains b
  · right; intro hr
    have hm := (orbitList_mem_iff_reach hBij (Nat.le_succ _) ha b).mpr hr
    rw [List.contains_iff_mem.mpr hm] at hc; cases hc
  · left
    exact (orbitList_mem_iff_reach hBij (Nat.le_succ _) ha b).mp (List.contains_iff_mem.mp hc)

theorem swapOut_of_cycCount_drop {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
    (hDrop : cycCount (swapOut f a b) L + 1 = cycCount f L) :
    ¬ OrbitReach f a b ∧ OrbitReach (swapOut f a b) a b := by
  have hContra : ∀ x y : Nat, x + 1 = y → y + 1 = x → False := fun x y h1 h2 =>
    Nat.lt_irrefl x (by
      have hlt1 : x < y := h1 ▸ Nat.lt_succ_self x
      have hlt2 : y < x := h2 ▸ Nat.lt_succ_self y
      exact Nat.lt_trans hlt1 hlt2)
  have hNotF : ¬ OrbitReach f a b := fun hr =>
    hContra _ _ hDrop (cycCount_swapOut_same hBij ha hb hne hr)
  have hGBij : IsBijOn (swapOut f a b) L := swapOut_isBijOn hBij ha hb
  have hInG : OrbitReach (swapOut f a b) a b := by
    rcases orbitReach_decidable hGBij ha b with hr | hnr
    · exact hr
    · have hDiffG := cycCount_swapOut_diff hGBij ha hb hnr
      have hBack : cycCount (swapOut (swapOut f a b) a b) L = cycCount f L :=
        cycCount_congr_on (swapOut_isBijOn hGBij ha hb) (fun x _ => swapOut_involutive f a b x)
      rw [hBack] at hDiffG
      exact False.elim (hContra _ _ hDrop hDiffG)
  exact ⟨hNotF, hInG⟩

/-- If `f` is a bijection on `L` and `fA` is the first-return map of `f` onto `A = L.filter p`,
    then `IsBijOn fA A` and `OrbitReach f a₁ a₂ ↔ OrbitReach fA a₁ a₂` for all `a₁, a₂ ∈ A`! -/
theorem inducedReturn_spec {f fA : α → α} {L : List α} (p : α → Bool)
    (hBij : IsBijOn f L)
    (hRet : ∀ x ∈ L.filter p, ∃ k, 1 ≤ k ∧ iter f k x = fA x ∧ fA x ∈ L.filter p ∧
      ∀ j, 1 ≤ j → j < k → iter f j x ∉ L.filter p) :
    IsBijOn fA (L.filter p) ∧
    (∀ a₁ ∈ L.filter p, ∀ a₂ ∈ L.filter p, OrbitReach f a₁ a₂ ↔ OrbitReach fA a₁ a₂) := by
  let A := L.filter p
  have hNoDupA : NoDupList A := by
    have aux : ∀ (xs : List α), NoDupList xs → NoDupList (xs.filter p) := by
      intro xs; induction xs with
      | nil => intro _; exact True.intro
      | cons x rest ih =>
        rintro ⟨hnot, hnd⟩
        simp only [List.filter_cons]
        cases p x
        · simp only [Bool.false_eq_true, ite_false]; exact ih hnd
        · simp only [ite_true]
          exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hnd⟩
    exact aux L hBij.1
  have hSubL : ∀ x ∈ A, x ∈ L := fun x hx => (List.mem_filter.mp hx).1
  have hBijA : IsBijOn fA A := by
    refine ⟨hNoDupA, fun x hx => ?_, fun x hx y hy hEq => ?_⟩
    · rcases hRet x hx with ⟨_, _, _, hfxA, _⟩; exact hfxA
    · rcases hRet x hx with ⟨kx, hkx1, hkxEq, _, hkxMin⟩
      rcases hRet y hy with ⟨ky, hky1, hkyEq, _, hkyMin⟩
      have hIterEq : iter f kx x = iter f ky y := hkxEq.trans (hEq.trans hkyEq.symm)
      dby_cases hlt : kx < ky
      · have hadd : iter f ky y = iter f kx (iter f (ky - kx) y) := by
          rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        rw [hadd] at hIterEq
        have hxEq := iter_inj hBij kx (hSubL x hx) (iter_mem hBij (ky - kx) (hSubL y hy)) hIterEq
        exact False.elim (hkyMin (ky - kx) (by omega) (by omega) (hxEq ▸ hx))
      · dby_cases hgt : ky < kx
        · have hadd : iter f kx x = iter f ky (iter f (kx - ky) x) := by
            rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
          rw [hadd] at hIterEq
          have hyEq := iter_inj hBij ky (iter_mem hBij (kx - ky) (hSubL x hx)) (hSubL y hy) hIterEq
          exact False.elim (hkxMin (kx - ky) (by omega) (by omega) (hyEq.symm ▸ hy))
        · have hkeq : kx = ky := by omega
          subst hkeq
          exact iter_inj hBij kx (hSubL x hx) (hSubL y hy) hIterEq
  refine ⟨hBijA, fun a₁ ha₁ a₂ ha₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    have aux : ∀ n, ∀ m ≤ n, ∀ x ∈ A, iter f m x = a₂ → OrbitReach fA x a₂ := by
      intro n; induction n with
      | zero =>
        intro m hmLe x _ hEq
        have hm0 : m = 0 := by omega
        subst hm0; exact hEq ▸ orbitReach_refl fA x
      | succ n' ih =>
        intro m hmLe x hx hEq
        cases m with
        | zero => exact hEq ▸ orbitReach_refl fA x
        | succ m' =>
          rcases hRet x hx with ⟨k, hk1, hkEq, hfxA, hkMin⟩
          have hkLe : k ≤ m' + 1 := by
            dby_cases hlt : m' + 1 < k
            · exact False.elim (hkMin (m' + 1) (Nat.succ_le_succ (Nat.zero_le _)) hlt (hEq ▸ ha₂))
            · omega
          have hStep : iter f (m' + 1 - k) (fA x) = a₂ := by
            rw [← hkEq, ← iter_add, Nat.add_sub_cancel' hkLe]; exact hEq
          have hSub := ih (m' + 1 - k) (by omega) (fA x) hfxA hStep
          exact orbitReach_trans ⟨1, rfl⟩ hSub
    exact aux m m (Nat.le_refl m) a₁ ha₁ hm
  · rintro ⟨m, rfl⟩
    have aux : ∀ k x, x ∈ A → OrbitReach f x (iter fA k x) := by
      intro k; induction k with
      | zero => intro x _; exact orbitReach_refl f x
      | succ k' ih =>
        intro x hx
        rcases hRet x hx with ⟨s, _, hsEq, hfxA, _⟩
        exact orbitReach_trans ⟨s, hsEq⟩ (ih (fA x) hfxA)
    exact aux m a₁ ha₁

/-- Orbit characterization of `swapOut f a b` when `a, b` are in DIFFERENT `f`-cycles:
    1. Every point in `orb_f(a) ∪ orb_f(b)` is in `orb_{swapOut f a b}(a)`.
    2. Every point NOT in `orb_f(a) ∪ orb_f(b)` has identical orbit in `f` and `swapOut f a b`. -/
theorem swapOut_diff_orbits {f : α → α} {L : List α} (hBij : IsBijOn f L)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hDiff : ¬ OrbitReach f a b) :
    (∀ y, OrbitReach (swapOut f a b) a y ↔ OrbitReach f a y ∨ OrbitReach f b y) ∧
    (∀ x ∈ L, ¬ OrbitReach f a x → ¬ OrbitReach f b x →
      ∀ y, OrbitReach f x y ↔ OrbitReach (swapOut f a b) x y) := by
  let g := swapOut f a b
  have habNe : a ≠ b := fun h => hDiff (h ▸ orbitReach_refl f a)
  have hStepNe : ∀ z, z ≠ a → z ≠ b → g z = f z := by
    intro z hza hzb; unfold g swapOut
    have h1 : (z == a) = false := by cases h : (z == a); rfl; exact False.elim (hza (eq_of_beq h))
    have h2 : (z == b) = false := by cases h : (z == b); rfl; exact False.elim (hzb (eq_of_beq h))
    rw [h1, h2]; rfl
  have hGa : g a = f b := by unfold g swapOut; rw [beq_self_eq_true]; rfl
  have hGb : g b = f a := by
    unfold g swapOut
    have h1 : (b == a) = false := by cases h : (b == a); rfl; exact False.elim (habNe (eq_of_beq h).symm)
    rw [h1, beq_self_eq_true]; rfl
  refine ⟨?_, ?_⟩
  · intro y; constructor
    · rintro ⟨k, rfl⟩
      have aux : ∀ m, OrbitReach f a (iter g m a) ∨ OrbitReach f b (iter g m a) := by
        intro m; induction m with
        | zero => exact Or.inl (orbitReach_refl f a)
        | succ m' ih =>
          rw [iter_succ_right]
          cases hza : (iter g m' a == a)
          · have hzaNe : iter g m' a ≠ a := fun h => by rw [h, beq_self_eq_true] at hza; cases hza
            cases hzb : (iter g m' a == b)
            · have hzbNe : iter g m' a ≠ b := fun h => by rw [h, beq_self_eq_true] at hzb; cases hzb
              rw [hStepNe (iter g m' a) hzaNe hzbNe]
              rcases ih with h1 | h2
              · exact Or.inl (orbitReach_trans h1 ⟨1, rfl⟩)
              · exact Or.inr (orbitReach_trans h2 ⟨1, rfl⟩)
            · rw [eq_of_beq hzb, hGb]; exact Or.inl ⟨1, rfl⟩
          · rw [eq_of_beq hza, hGa]; exact Or.inr ⟨1, rfl⟩
      exact aux k
    · rcases bij_has_period hBij ha with ⟨pa, hpa1, hpaLe, hperA⟩
      rcases bij_has_period hBij hb with ⟨pb, hpb1, hpbLe, hperB⟩
      have hminA := firstReturn_spec f a (L.length + 1) a (pa - 1) (by omega)
        (by rw [Nat.sub_add_cancel hpa1]; exact hperA)
      have hminB := firstReturn_spec f b (L.length + 1) b (pb - 1) (by omega)
        (by rw [Nat.sub_add_cancel hpb1]; exact hperB)
      let ra := firstReturn f a (L.length + 1) a
      let rb := firstReturn f b (L.length + 1) b
      have hGpathB : ∀ m, 1 ≤ m → m ≤ rb → iter g m a = iter f m b := by
        intro m hm1 hmle; induction m with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
        | succ m' ih =>
          cases m' with
          | zero => exact hGa
          | succ m'' =>
            have hprev := ih (by omega) (by omega)
            rw [iter_succ_right g (m'' + 1) a, hprev, iter_succ_right f (m'' + 1) b]
            have hneA : iter f (m'' + 1) b ≠ a := fun hEq =>
              hDiff (orbitReach_symm hBij hb ⟨m'' + 1, hEq⟩)
            have hneB : iter f (m'' + 1) b ≠ b := hminB.2.2.2 (m'' + 1) (by omega) (by omega)
            exact hStepNe _ hneA hneB
      have hGpathA : ∀ m, 1 ≤ m → m ≤ ra → iter g m b = iter f m a := by
        intro m hm1 hmle; induction m with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hm1)
        | succ m' ih =>
          cases m' with
          | zero => exact hGb
          | succ m'' =>
            have hprev := ih (by omega) (by omega)
            rw [iter_succ_right g (m'' + 1) b, hprev, iter_succ_right f (m'' + 1) a]
            have hneB : iter f (m'' + 1) a ≠ b := fun hEq => hDiff ⟨m'' + 1, hEq⟩
            have hneA : iter f (m'' + 1) a ≠ a := hminA.2.2.2 (m'' + 1) (by omega) (by omega)
            exact hStepNe _ hneA hneB
      have hAB_g : OrbitReach g a b := ⟨rb, (hGpathB rb hminB.1 (Nat.le_refl rb)).trans hminB.2.2.1⟩
      rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · have hmod : iter f k a = iter f (k % ra) a := by
          have hdiv : k = ra * (k / ra) + k % ra := (Nat.div_add_mod k ra).symm
          have hmul : ∀ q, iter f (ra * q) a = a := by
            intro q; induction q with
            | zero => rw [Nat.mul_zero]; rfl
            | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hminA.2.2.1]
          have hstep : iter f k a = iter f (ra * (k / ra) + k % ra) a := congrArg (fun n => iter f n a) hdiv
          rw [hstep, iter_add, hmul]
        rw [hmod]
        have hlt : k % ra < ra := Nat.mod_lt k (by omega)
        cases hm : k % ra with
        | zero => exact orbitReach_refl g a
        | succ m => exact orbitReach_trans hAB_g ⟨m + 1, hGpathA (m + 1) (by omega) (by omega)⟩
      · have hmod : iter f k b = iter f (k % rb) b := by
          have hdiv : k = rb * (k / rb) + k % rb := (Nat.div_add_mod k rb).symm
          have hmul : ∀ q, iter f (rb * q) b = b := by
            intro q; induction q with
            | zero => rw [Nat.mul_zero]; rfl
            | succ q' ih => rw [Nat.mul_succ, iter_add, ih, hminB.2.2.1]
          have hstep : iter f k b = iter f (rb * (k / rb) + k % rb) b := congrArg (fun n => iter f n b) hdiv
          rw [hstep, iter_add, hmul]
        rw [hmod]
        have hlt : k % rb < rb := Nat.mod_lt k (by omega)
        cases hm : k % rb with
        | zero => exact hAB_g
        | succ m => exact ⟨m + 1, hGpathB (m + 1) (by omega) (by omega)⟩
  · intro x hx hna hnb y
    have hEqIter : ∀ m, iter g m x = iter f m x := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih =>
        rw [iter_succ_right g m' x, iter_succ_right f m' x, ih]
        have h1 : iter f m' x ≠ a := fun hEq => hna (orbitReach_symm hBij hx ⟨m', hEq⟩)
        have h2 : iter f m' x ≠ b := fun hEq => hnb (orbitReach_symm hBij hx ⟨m', hEq⟩)
        exact hStepNe _ h1 h2
    exact ⟨fun ⟨m, hm⟩ => ⟨m, (hEqIter m).trans hm⟩, fun ⟨m, hm⟩ => ⟨m, (hEqIter m).symm.trans hm⟩⟩

end PermHelpers

/-! ### 1.1 `mergeIdx` Goeritz-Matrix Linearity -/

def mergeIdx (k n x : Nat) : Nat :=
  if x = n then k else x

theorem chartGoeritzList_mergeIdx (c : HalfEdge → Bool) (fId : HalfEdge → Nat) (k n : Nat) :
    ∀ (xs : List Crossing),
      (∀ y ∈ xs, (chartCrossingPair c fId y).1 < n + 1 ∧ (chartCrossingPair c fId y).2 < n + 1) →
      ∀ i j, i < n → j < n →
        chartGoeritzList c (fun h => mergeIdx k n (fId h)) xs i j =
          chartGoeritzList c fId xs i j +
          (if i = k then chartGoeritzList c fId xs n j else 0) +
          (if j = k then chartGoeritzList c fId xs i n else 0) +
          (if i = k ∧ j = k then chartGoeritzList c fId xs n n else 0)
  | [], _, i, j, _, _ => by
    simp only [chartGoeritzList, ite_self, Int.add_zero]
  | y :: rest, hLt, i, j, hi, hj => by
    have hy := hLt y (List.mem_cons_self ..)
    have ih := chartGoeritzList_mergeIdx c fId k n rest
      (fun z hz => hLt z (List.mem_cons_of_mem y hz)) i j hi hj
    simp only [chartGoeritzList]
    have hpair : chartCrossingPair c (fun h => mergeIdx k n (fId h)) y =
        (mergeIdx k n (chartCrossingPair c fId y).1, mergeIdx k n (chartCrossingPair c fId y).2) := by
      dsimp only [chartCrossingPair]; cases c (ccwHalfEdges y).1 <;> rfl
    rw [hpair, ih]
    have hOne : ∀ (p q : Nat) (η : Int), p < n + 1 → q < n + 1 →
        crossingMatEntry (mergeIdx k n p) (mergeIdx k n q) η i j =
          crossingMatEntry p q η i j +
          (if i = k then crossingMatEntry p q η n j else 0) +
          (if j = k then crossingMatEntry p q η i n else 0) +
          (if i = k ∧ j = k then crossingMatEntry p q η n n else 0) := by
      intro p q η hp hq
      rw [crossingMatEntry_as_rank1, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1,
          crossingMatEntry_as_rank1, crossingMatEntry_as_rank1]
      have hVec : ∀ (idx : Nat), idx < n →
          ((if idx = mergeIdx k n p then (1 : Int) else 0) - (if idx = mergeIdx k n q then 1 else 0)) =
          ((if idx = p then (1 : Int) else 0) - (if idx = q then 1 else 0)) +
          (if idx = k then ((if n = p then (1 : Int) else 0) - (if n = q then 1 else 0)) else 0) := by
        intro idx hidx
        have hSingle : ∀ (r : Nat),
            (if idx = mergeIdx k n r then (1 : Int) else 0) =
            (if idx = r then (1 : Int) else 0) +
            (if idx = k then (if n = r then (1 : Int) else 0) else 0) := by
          intro r; unfold mergeIdx
          dby_cases hrn : r = n
          · subst hrn
            have hne : idx ≠ r := Nat.ne_of_lt hidx
            rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl, Int.zero_add]
          · have hnr : n ≠ r := fun h => hrn h.symm
            rw [ite_eq_right hrn, ite_eq_right hnr]; simp only [ite_self, Int.add_zero]
        rw [hSingle p, hSingle q]
        dby_cases hik : idx = k
        · rw [ite_eq_left hik, ite_eq_left hik, ite_eq_left hik]
          have hSub : ∀ a b c d : Int, (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d => by omega
          exact hSub _ _ _ _
        · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hik, Int.add_zero, Int.add_zero, Int.add_zero]
      rw [hVec i hi, hVec j hj]
      have hQuad4 : ∀ a b c d : Int, (a + b) + (c + d) = a + c + b + d := fun a b c d => by omega
      dby_cases hik : i = k <;> dby_cases hjk : j = k
      · have hijk : i = k ∧ j = k := ⟨hik, hjk⟩
        simp only [ite_eq_left hik, ite_eq_left hjk, ite_eq_left hijk]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        exact hQuad4 _ _ _ _
      · simp only [ite_eq_left hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hjk h.2),
            Int.add_zero]
        rw [Int.add_mul, Int.mul_add]
      · simp only [ite_eq_right hik, ite_eq_left hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1),
            Int.add_zero]
        rw [Int.mul_add, Int.mul_add]
      · simp only [ite_eq_right hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1),
            Int.add_zero]
    rw [hOne _ _ _ hy.1 hy.2]
    have hSum4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Int,
        (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) = (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) :=
      fun a1 a2 a3 a4 b1 b2 b3 b4 => by omega
    have h2 : ∀ a1 a2 b1 b2 : Int, (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) := fun a1 a2 b1 b2 => by omega
    dby_cases hik : i = k <;> dby_cases hjk : j = k
    · have hijk : i = k ∧ j = k := ⟨hik, hjk⟩
      simp only [ite_eq_left hik, ite_eq_left hjk, ite_eq_left hijk]
      exact hSum4 _ _ _ _ _ _ _ _
    · simp only [ite_eq_left hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hjk h.2), Int.add_zero]
      exact h2 _ _ _ _
    · simp only [ite_eq_right hik, ite_eq_left hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1), Int.add_zero]
      exact h2 _ _ _ _
    · simp only [ite_eq_right hik, ite_eq_right hjk, ite_eq_right (fun h : i = k ∧ j = k => hik h.1), Int.add_zero]

/-! ### 1.2 General `cwNextInList` Transport Under Injective Label Maps & `sf2`/`inv2` Bijection -/

theorem cwNextInList_mapLabels_of_inj (f : Nat → Nat) :
    ∀ (xs : List Crossing) (h : HalfEdge),
      (∀ u ∈ allHalfEdges xs, mapHE f u = mapHE f h → u = h) →
      cwNextInList (xs.map (Crossing.mapLabels f)) (mapHE f h) =
        (cwNextInList xs h).map (mapHE f)
  | [], _, _ => rfl
  | y :: rest, h, hInj => by
    simp only [List.map_cons, cwNextInList]
    have hBeq : ∀ u ∈ allHalfEdges [y], (mapHE f h == mapHE f u) = (h == u) := by
      intro u hu
      have huAll : u ∈ allHalfEdges (y :: rest) := mem_allHalfEdges_of_mem_xs (List.mem_cons_self ..) u hu
      cases h1 : (mapHE f h == mapHE f u) <;> cases h2 : (h == u)
      · rfl
      · rw [he_eq_of_beq h2, he_beq_refl] at h1; cases h1
      · have heq := hInj u huAll (he_eq_of_beq h1).symm
        rw [heq, he_beq_refl] at h2; cases h2
      · rfl
    have hStepY : cwNextAtCrossing (y.mapLabels f) (mapHE f h) = (cwNextAtCrossing y h).map (mapHE f) := by
      unfold cwNextAtCrossing
      have hccw : ccwHalfEdges (y.mapLabels f) =
          (mapHE f (ccwHalfEdges y).1, mapHE f (ccwHalfEdges y).2.1,
           mapHE f (ccwHalfEdges y).2.2.1, mapHE f (ccwHalfEdges y).2.2.2) := by
        rcases y with ⟨a, b, c, d, pos⟩; cases pos <;> rfl
      rw [hccw]; dsimp only
      rw [hBeq _ (by simp [allHalfEdges]), hBeq _ (by simp [allHalfEdges]),
          hBeq _ (by simp [allHalfEdges]), hBeq _ (by simp [allHalfEdges])]
      cases h == (ccwHalfEdges y).1
      · cases h == (ccwHalfEdges y).2.1
        · cases h == (ccwHalfEdges y).2.2.1
          · cases h == (ccwHalfEdges y).2.2.2 <;> rfl
          · rfl
        · rfl
      · rfl
    rw [hStepY]
    cases cwNextAtCrossing y h with
    | some nxt => rfl
    | none =>
      exact cwNextInList_mapLabels_of_inj f rest h (fun u hu =>
        hInj u (by simp only [allHalfEdges, List.foldr_cons, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hu)))))

/-- Double arc substitution for `r2_cons`: `u2 ↦ u1`, then `o2 ↦ o1`. -/
def sf2 (u1 u2 o1 o2 : Nat) (e : Nat) : Nat :=
  let e1 := if e == u2 then u1 else e
  if e1 == o2 then o1 else e1

/-- Half-edge label map for `r2_cons`. -/
def phi2 (u1 u2 o1 o2 : Nat) (h : HalfEdge) : HalfEdge :=
  mapHE (sf2 u1 u2 o1 o2) h

/-- Exact inverse of `phi2` on `allHalfEdges D'.xs` (handles both `o2 ≠ u1` and `o2 = u1`!). -/
def inv2 (u1 u2 o1 o2 : Nat) (h : HalfEdge) : HalfEdge :=
  if h.2 then h
  else if o2 == u1 then
    if h.1 == o1 then (u2, false) else h
  else
    if h.1 == u1 then (u2, false)
    else if h.1 == o1 then (o2, false)
    else h

theorem substCrossingList_r2_eq (u1 u2 o1 o2 : Nat) :
    ∀ (xs : List Crossing),
      substCrossingList o2 o1 (substCrossingList u2 u1 xs) =
        xs.map (Crossing.mapLabels (sf2 u1 u2 o1 o2))
  | [] => rfl
  | x :: rest => by
    simp only [substCrossingList, List.map_cons, Crossing.substLabel, Crossing.mapLabels, sf2]
    exact congrArg (_ :: ·) (substCrossingList_r2_eq u1 u2 o1 o2 rest)

theorem allHalfEdges_mapLabels_eq (f : Nat → Nat) :
    ∀ (xs : List Crossing),
      allHalfEdges (xs.map (Crossing.mapLabels f)) = (allHalfEdges xs).map (mapHE f)
  | [] => rfl
  | x :: rest => by
    have ih := allHalfEdges_mapLabels_eq f rest
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos
    · change (f a, false) :: (f b, false) :: (f c, true) :: (f d, true) :: allHalfEdges (rest.map (Crossing.mapLabels f)) =
        (f a, false) :: (f b, false) :: (f c, true) :: (f d, true) :: (allHalfEdges rest).map (mapHE f)
      rw [ih]
    · change (f a, false) :: (f b, true) :: (f c, true) :: (f d, false) :: allHalfEdges (rest.map (Crossing.mapLabels f)) =
        (f a, false) :: (f b, true) :: (f c, true) :: (f d, false) :: (allHalfEdges rest).map (mapHE f)
      rw [ih]

theorem r2_arc_disjointness {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2) :
    (u1 ≠ o1 ∧ u1 ≠ eu ∧ u1 ≠ eo ∧ o1 ≠ eu ∧ o1 ≠ eo ∧ eu ≠ eo) ∧
    (u2 ≠ o2 ∧ u2 ≠ eu ∧ u2 ≠ eo ∧ o2 ≠ eu ∧ o2 ≠ eo) ∧
    (u1 ∉ inArcs rest ∧ o1 ∉ inArcs rest ∧ eu ∉ inArcs rest ∧ eo ∉ inArcs rest) ∧
    (u2 ∉ outArcs rest ∧ o2 ∉ outArcs rest ∧ eu ∉ outArcs rest ∧ eo ∉ outArcs rest) := by
  have ⟨hni, hno, _⟩ := valid_nodup_in_out hV
  have hAux4 : ∀ (a b c d : Nat) (l : List Nat), nodupNat (a :: b :: c :: d :: l) = true →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      (a ∉ l ∧ b ∉ l ∧ c ∉ l ∧ d ∉ l) := by
    intro a b c d l hnd
    have ⟨h1, r1⟩ := (nodupNat_cons_iff a _).mp hnd
    have ⟨h2, r2⟩ := (nodupNat_cons_iff b _).mp r1
    have ⟨h3, r3⟩ := (nodupNat_cons_iff c _).mp r2
    have ⟨h4, _⟩ := (nodupNat_cons_iff d _).mp r3
    refine ⟨⟨fun h => h1 (h ▸ List.mem_cons_self ..),
             fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
             fun h => h1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
             fun h => h2 (h ▸ List.mem_cons_self ..),
             fun h => h2 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
             fun h => h3 (h ▸ List.mem_cons_self ..)⟩,
            ⟨fun h => h1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))),
             fun h => h2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
             fun h => h3 (List.mem_cons_of_mem _ h), h4⟩⟩
  rcases hBig with ⟨hneEO, _, hU, hO, _, _⟩
  simp only [inArcs, outArcs, List.foldr_cons] at hni hno
  rcases hU with ⟨h1iu, h1ou, h2iu, h2ou⟩ | ⟨h2iu, h2ou, h1iu, h1ou⟩ <;>
  rcases hO with ⟨h1io, h1oo, h2io, h2oo⟩ | ⟨h2io, h2oo, h1io, h1oo⟩ <;>
    rw [h1iu, h2iu, h1io, h2io] at hni <;>
    rw [h1ou, h2ou, h1oo, h2oo] at hno <;>
    have hi := hAux4 _ _ _ _ _ hni <;>
    have ho := hAux4 _ _ _ _ _ hno
  · exact ⟨⟨hi.1.1, hi.1.2.1, hi.1.2.2.1, hi.1.2.2.2.1, hi.1.2.2.2.2.1, hneEO⟩,
           ⟨ho.1.2.2.2.2.2, ho.1.2.1.symm, ho.1.2.2.2.1.symm, ho.1.2.2.1.symm, ho.1.2.2.2.2.1.symm⟩,
           ⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2⟩,
           ⟨ho.2.2.2.1, ho.2.2.2.2, ho.2.1, ho.2.2.1⟩⟩
  · exact ⟨⟨hi.1.2.2.1, hi.1.2.1, hi.1.1, hi.1.2.2.2.2.2.symm, hi.1.2.2.2.2.1.symm, hneEO⟩,
           ⟨ho.1.2.2.2.1.symm, ho.1.2.1.symm, ho.1.2.2.2.2.2, ho.1.1.symm, ho.1.2.2.2.2.1⟩,
           ⟨hi.2.1, hi.2.2.2.2, hi.2.2.2.1, hi.2.2.1⟩,
           ⟨ho.2.2.2.1, ho.2.2.1, ho.2.1, ho.2.2.2.2⟩⟩
  · exact ⟨⟨hi.1.2.2.2.1.symm, hi.1.2.1.symm, hi.1.2.2.2.2.2, hi.1.1.symm, hi.1.2.2.2.2.1, hneEO⟩,
           ⟨ho.1.2.2.1, ho.1.2.1, ho.1.1, ho.1.2.2.2.2.2.symm, ho.1.2.2.2.2.1.symm⟩,
           ⟨hi.2.2.2.1, hi.2.2.1, hi.2.1, hi.2.2.2.2⟩,
           ⟨ho.2.1, ho.2.2.2.2, ho.2.2.2.1, ho.2.2.1⟩⟩
  · exact ⟨⟨hi.1.2.2.2.2.2, hi.1.2.1.symm, hi.1.2.2.2.1.symm, hi.1.2.2.1.symm, hi.1.2.2.2.2.1.symm, hneEO⟩,
           ⟨ho.1.1, ho.1.2.1, ho.1.2.2.1, ho.1.2.2.2.1, ho.1.2.2.2.2.1⟩,
           ⟨hi.2.2.2.1, hi.2.2.2.2, hi.2.1, hi.2.2.1⟩,
           ⟨ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2⟩⟩

theorem inv2_phi2_rest {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (h : HalfEdge) (hm : h ∈ allHalfEdges rest) :
    inv2 u1 u2 o1 o2 (phi2 u1 u2 o1 o2 h) = h := by
  have ⟨⟨hu1o1, _⟩, ⟨hu2o2, _⟩, ⟨hu1NI, ho1NI, _⟩, ⟨hu2NO, ho2NO, _⟩⟩ := r2_arc_disjointness hV hBig
  rcases h with ⟨e, fl⟩
  cases fl
  · have heIn : e ∈ inArcs rest := (mem_allHalfEdges_false_iff rest e).mp hm
    have hneu1 : e ≠ u1 := fun h => hu1NI (h ▸ heIn)
    have hneo1 : e ≠ o1 := fun h => ho1NI (h ▸ heIn)
    unfold phi2 mapHE sf2 inv2; dsimp only [Bool.false_eq_true, ite_false]
    dby_cases ho2u1 : o2 = u1
    · rw [ho2u1, nat_beq_refl_pure]; simp only [ite_true]
      dby_cases heu2 : e = u2
      · rw [heu2, nat_beq_refl_pure]; simp only [ite_true, Bool.false_eq_true, ite_false, nat_beq_refl_pure]
      · rw [nat_beq_false_of_ne heu2]; simp only [Bool.false_eq_true, ite_false]
        rw [nat_beq_false_of_ne hneu1]; simp only [Bool.false_eq_true, ite_false]
        rw [nat_beq_false_of_ne hneo1]; rfl
    · rw [nat_beq_false_of_ne ho2u1]; simp only [Bool.false_eq_true, ite_false]
      dby_cases heu2 : e = u2
      · rw [heu2, nat_beq_refl_pure]; simp only [ite_true]
        rw [nat_beq_false_of_ne (fun h => ho2u1 h.symm)]; simp only [Bool.false_eq_true, ite_false]
        rw [nat_beq_refl_pure]; rfl
      · rw [nat_beq_false_of_ne heu2]; simp only [Bool.false_eq_true, ite_false]
        dby_cases heo2 : e = o2
        · rw [heo2, nat_beq_refl_pure]; simp only [ite_true]
          rw [nat_beq_false_of_ne (fun h => hu1o1 h.symm), nat_beq_refl_pure]; rfl
        · rw [nat_beq_false_of_ne heo2]; simp only [Bool.false_eq_true, ite_false]
          rw [nat_beq_false_of_ne hneu1, nat_beq_false_of_ne hneo1]; rfl
  · have heOut : e ∈ outArcs rest := (mem_allHalfEdges_true_iff rest e).mp hm
    have hneu2 : e ≠ u2 := fun h => hu2NO (h ▸ heOut)
    have hneo2 : e ≠ o2 := fun h => ho2NO (h ▸ heOut)
    unfold phi2 mapHE sf2 inv2; dsimp only [ite_true]
    rw [nat_beq_false_of_ne hneu2]; simp only [Bool.false_eq_true, ite_false]
    rw [nat_beq_false_of_ne hneo2]; rfl

theorem phi2_out_eq_self {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (e : Nat) (he : (e, true) ∈ allHalfEdges rest) :
    phi2 u1 u2 o1 o2 (e, true) = (e, true) := by
  have ⟨_, _, _, ⟨hu2NO, ho2NO, _⟩⟩ := r2_arc_disjointness hV hBig
  have heOut : e ∈ outArcs rest := (mem_allHalfEdges_true_iff rest e).mp he
  have hneu2 : e ≠ u2 := fun h => hu2NO (h ▸ heOut)
  have hneo2 : e ≠ o2 := fun h => ho2NO (h ▸ heOut)
  unfold phi2 mapHE sf2; dsimp only
  rw [nat_beq_false_of_ne hneu2]; simp only [Bool.false_eq_true, ite_false]
  rw [nat_beq_false_of_ne hneo2]; rfl

theorem phi2_inj_on_rest {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2) :
    ∀ h₁ ∈ allHalfEdges rest, ∀ h₂ ∈ allHalfEdges rest,
      phi2 u1 u2 o1 o2 h₁ = phi2 u1 u2 o1 o2 h₂ → h₁ = h₂ := by
  intro h₁ hm₁ h₂ hm₂ hEq
  have := congrArg (inv2 u1 u2 o1 o2) hEq
  rw [inv2_phi2_rest hV hBig h₁ hm₁, inv2_phi2_rest hV hBig h₂ hm₂] at this
  exact this

theorem inv2_mem_and_phi2 {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (u : HalfEdge)
    (hm : u ∈ allHalfEdges (substCrossingList o2 o1 (substCrossingList u2 u1 rest))) :
    inv2 u1 u2 o1 o2 u ∈ allHalfEdges rest ∧
    phi2 u1 u2 o1 o2 (inv2 u1 u2 o1 o2 u) = u := by
  rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq] at hm
  rcases List.mem_map.mp hm with ⟨h, hh, rfl⟩
  change inv2 u1 u2 o1 o2 (phi2 u1 u2 o1 o2 h) ∈ allHalfEdges rest ∧
    phi2 u1 u2 o1 o2 (inv2 u1 u2 o1 o2 (phi2 u1 u2 o1 o2 h)) = phi2 u1 u2 o1 o2 h
  rw [inv2_phi2_rest hV hBig h hh]
  exact ⟨hh, rfl⟩

/-- Exact face-count drop `faceCount D = faceCount D' + 2` for every valid `r2_cons` move! -/
theorem r2_faceCount_drop {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hu2o1 : u2 ≠ o1) :
    faceCount ⟨x1 :: x2 :: rest⟩ =
      faceCount ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ + 2 := by
  have hne : rest ≠ [] := r2_rest_nonempty hV hBig huNe hu2o1
  have hF1 : faceCount ⟨x1 :: x2 :: rest⟩ = rest.length + 4 := by
    have hV1 := hV
    simp only [Diagram.Valid, Diagram.isValid, Bool.and_eq_true, List.length_cons] at hV1
    have := nat_eq_of_beq_pure _ _ hV1.2
    omega
  have hF2 : faceCount ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ = rest.length + 2 := by
    cases hr : rest with
    | nil => exact False.elim (hne hr)
    | cons z zs =>
      have hV2 := hV'
      rw [hr, substCrossingList_r2_eq] at hV2
      rw [substCrossingList_r2_eq]
      simp only [List.map_cons, Diagram.Valid, Diagram.isValid, Bool.and_eq_true, List.length_cons,
        List.length_map] at hV2
      exact nat_eq_of_beq_pure _ _ hV2.2
  omega

/-! ## Section 2: `gA` Pullback Bridge & Exact 4-Pattern R2 Local Topology -/

/-- For `h ∈ allHalfEdges rest`, `cwNextInList D.xs h = cwNextInList rest h` (since `D.Valid` implies `HalfEdgesUnique`). -/
theorem cwNextInList_r2_rest_eq {x1 x2 : Crossing} {rest : List Crossing}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (h : HalfEdge) (hm : h ∈ allHalfEdges rest) :
    cwNextInList (x1 :: x2 :: rest) h = cwNextInList rest h := by
  have hU := valid_halfEdgesUnique ⟨x1 :: x2 :: rest⟩ hV
  have hFind : ∀ (l : List Crossing), h ∈ allHalfEdges l → ∃ y ∈ l, cwNextAtCrossing y h ≠ none := by
    intro l; induction l with
    | nil => intro hc; cases hc
    | cons z r ih =>
      intro hc
      simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hc
      rcases hc with h1 | h2 | h3 | h4 | hr
      · exact ⟨z, List.mem_cons_self .., (cwNextAtCrossing_some_iff_mem z h).mpr (by simp [allHalfEdges, h1])⟩
      · exact ⟨z, List.mem_cons_self .., (cwNextAtCrossing_some_iff_mem z h).mpr (by simp [allHalfEdges, h2])⟩
      · exact ⟨z, List.mem_cons_self .., (cwNextAtCrossing_some_iff_mem z h).mpr (by simp [allHalfEdges, h3])⟩
      · exact ⟨z, List.mem_cons_self .., (cwNextAtCrossing_some_iff_mem z h).mpr (by simp [allHalfEdges, h4])⟩
      · rcases ih hr with ⟨y, hy, hny⟩; exact ⟨y, List.mem_cons_of_mem z hy, hny⟩
  rcases hFind rest hm with ⟨y, hy, hny⟩
  have pullMem : ∀ (l : List Crossing), y ∈ l → ∃ l', ListPerm l (y :: l') := by
    intro l; induction l with
    | nil => intro hc; cases hc
    | cons z r ih =>
      intro hc; rcases List.mem_cons.mp hc with rfl | hr
      · exact ⟨r, ListPerm.refl _⟩
      · rcases ih hr with ⟨r', hp⟩; exact ⟨z :: r', .trans (.cons z hp) (.swap y z r')⟩
  rcases pullMem rest hy with ⟨rest', hp⟩
  have hNot1 : cwNextAtCrossing x1 h = none := by
    have hp1 : ListPerm (x1 :: x2 :: rest) (y :: x1 :: x2 :: rest') :=
      .trans (.cons x1 (.cons x2 hp)) (.trans (.cons x1 (.swap y x2 rest')) (.swap y x1 (x2 :: rest')))
    exact hU y x1 (x2 :: rest') h hp1 hny
  have hNot2 : cwNextAtCrossing x2 h = none := by
    have hp2 : ListPerm (x1 :: x2 :: rest) (y :: x2 :: x1 :: rest') :=
      .trans (.cons x1 (.cons x2 hp))
        (.trans (.cons x1 (.swap y x2 rest')) (.trans (.swap y x1 (x2 :: rest')) (.cons y (.swap x2 x1 rest'))))
    exact hU y x2 (x1 :: rest') h hp2 hny
  change (match cwNextAtCrossing x1 h with
    | some nxt => some nxt
    | none => match cwNextAtCrossing x2 h with
      | some nxt => some nxt
      | none => cwNextInList rest h) = cwNextInList rest h
  rw [hNot1, hNot2]

/-- Filtering `allHalfEdges (x1 :: x2 :: rest)` by `allHalfEdges rest` returns `allHalfEdges rest` identically! -/
theorem filter_allHalfEdges_r2_rest {x1 x2 : Crossing} {rest : List Crossing}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid) :
    (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => (allHalfEdges rest).contains h) = allHalfEdges rest := by
  have hnd := nodup_allHalfEdges_of_valid ⟨x1 :: x2 :: rest⟩ hV
  have auxDrop : ∀ (xs A : List HalfEdge), NoDupList (xs ++ A) →
      (xs ++ A).filter (fun h => A.contains h) = A := by
    intro xs; induction xs with
    | nil =>
      intro A _
      have auxKeep : ∀ (ys : List HalfEdge), (∀ y ∈ ys, A.contains y = true) →
          ys.filter (fun h => A.contains h) = ys := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons y r ih =>
          intro hall
          simp only [List.filter_cons, hall y (List.mem_cons_self ..), ite_true]
          exact congrArg (y :: ·) (ih (fun z hz => hall z (List.mem_cons_of_mem y hz)))
      exact auxKeep A (fun y hy => List.contains_iff_mem.mpr hy)
    | cons x r ih =>
      intro A ⟨hnot, hnd'⟩
      simp only [List.cons_append, List.filter_cons]
      have hnotA : x ∉ A := fun hm => hnot (List.mem_append_right r hm)
      have hcon : A.contains x = false := by
        cases h : A.contains x
        · rfl
        · exact False.elim (hnotA (List.contains_iff_mem.mp h))
      rw [hcon]; simp only [Bool.false_eq_true, ite_false]
      exact ih A hnd'
  have hSplit : allHalfEdges (x1 :: x2 :: rest) = allHalfEdges [x1, x2] ++ allHalfEdges rest := by
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
  rw [hSplit]
  exact auxDrop _ _ (hSplit ▸ hnd)

/-- Pullback of `faceFn D'.xs` onto `A = allHalfEdges rest` via `phi2`/`inv2`. -/
def gAOf (rest : List Crossing) (u1 u2 o1 o2 : Nat) (h : HalfEdge) : HalfEdge :=
  inv2 u1 u2 o1 o2 (faceFn (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) (phi2 u1 u2 o1 o2 h))

/-- Complete bridge between `gAOf` on `A = allHalfEdges rest` and `faceFn D.xs` / `faceFn D'.xs`! -/
theorem r2_gA_bridge {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) :
    let D' : Diagram := ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩
    let A := allHalfEdges rest
    let gA := gAOf rest u1 u2 o1 o2
    let fD := faceFn (x1 :: x2 :: rest)
    IsBijOn gA A ∧
    cycCount gA A = faceCount D' ∧
    (∀ h ∈ A, phi2 u1 u2 o1 o2 (gA h) = faceFn D'.xs (phi2 u1 u2 o1 o2 h)) ∧
    (∀ h₁ ∈ A, ∀ h₂ ∈ A, OrbitReach gA h₁ h₂ ↔ FaceReach D'.xs (phi2 u1 u2 o1 o2 h₁) (phi2 u1 u2 o1 o2 h₂)) ∧
    (∀ h ∈ A, (h.1, !h.2) ∈ A → gA h = fD h ∧ fD h ∈ A) ∧
    (o2 ≠ u1 →
      (u1, true) ∈ A ∧ (u2, false) ∈ A ∧ (o1, true) ∈ A ∧ (o2, false) ∈ A ∧
      gA (u1, true) = fD (u2, true) ∧ gA (u2, false) = fD (u1, false) ∧
      gA (o1, true) = fD (o2, true) ∧ gA (o2, false) = fD (o1, false)) ∧
    (o2 = u1 →
      (o1, true) ∈ A ∧ (u2, false) ∈ A ∧
      (u1, false) ∉ A ∧ (u1, true) ∉ A ∧
      gA (o1, true) = fD (u2, true) ∧ gA (u2, false) = fD (o1, false)) := by
  intro D' A gA fD
  have ⟨⟨hu1o1, hu1eu, hu1eo, ho1eu, ho1eo, heueo⟩,
        ⟨hu2o2, hu2eu, hu2eo, ho2eu, ho2eo⟩,
        ⟨hu1NI, ho1NI, heuNI, heoNI⟩,
        ⟨hu2NO, ho2NO, heuNO, heoNO⟩⟩ := r2_arc_disjointness hV hBig
  have hPhiMem : ∀ h ∈ A, phi2 u1 u2 o1 o2 h ∈ allHalfEdges D'.xs := fun h hh => by
    change phi2 u1 u2 o1 o2 h ∈ allHalfEdges (substCrossingList o2 o1 (substCrossingList u2 u1 rest))
    rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]
    exact List.mem_map_of_mem hh
  have hBijD' := valid_faceFn_isBijOn D' hV'
  have hNoDupA : NoDupList A := by
    have hndD := nodup_allHalfEdges_of_valid ⟨x1 :: x2 :: rest⟩ hV
    have auxTail : ∀ (xs ys : List HalfEdge), NoDupList (xs ++ ys) → NoDupList ys := by
      intro xs; induction xs with
      | nil => intro _ h; exact h
      | cons _ r ih => intro ys ⟨_, h⟩; exact ih ys h
    have hSplit : allHalfEdges (x1 :: x2 :: rest) = allHalfEdges [x1, x2] ++ A := by
      simp only [A, allHalfEdges, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
    exact auxTail _ _ (hSplit ▸ hndD)
  have hConj : ∀ h ∈ A, phi2 u1 u2 o1 o2 (gA h) = faceFn D'.xs (phi2 u1 u2 o1 o2 h) := fun h hh =>
    (inv2_mem_and_phi2 hV hBig _ (hBijD'.2.1 _ (hPhiMem h hh))).2
  have hBijGA : IsBijOn gA A := by
    refine ⟨hNoDupA, fun h hh => (inv2_mem_and_phi2 hV hBig _ (hBijD'.2.1 _ (hPhiMem h hh))).1,
      fun h₁ hh₁ h₂ hh₂ hEq => ?_⟩
    have h1 := congrArg (phi2 u1 u2 o1 o2) hEq
    rw [hConj h₁ hh₁, hConj h₂ hh₂] at h1
    exact phi2_inj_on_rest hV hBig h₁ hh₁ h₂ hh₂ (hBijD'.2.2 _ (hPhiMem h₁ hh₁) _ (hPhiMem h₂ hh₂) h1)
  have hCycGA : cycCount gA A = faceCount D' := by
    rw [faceCount_eq_cycCount D' hV']
    have hMapEq : allHalfEdges D'.xs = A.map (phi2 u1 u2 o1 o2) := by
      change allHalfEdges (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) = _
      rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]; rfl
    rw [hMapEq]
    exact cycCount_map_bij (phi2 u1 u2 o1 o2) hBijGA (phi2_inj_on_rest hV hBig) hConj
  have hOrbGA : ∀ h₁ ∈ A, ∀ h₂ ∈ A,
      OrbitReach gA h₁ h₂ ↔ FaceReach D'.xs (phi2 u1 u2 o1 o2 h₁) (phi2 u1 u2 o1 o2 h₂) := by
    intro h₁ hh₁ h₂ hh₂
    rw [← orbitReach_iff_faceReach D' hV' (hPhiMem h₁ hh₁)]
    have hIterConj : ∀ k h, h ∈ A → phi2 u1 u2 o1 o2 (iter gA k h) = iter (faceFn D'.xs) k (phi2 u1 u2 o1 o2 h) := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
        intro h hh
        change phi2 u1 u2 o1 o2 (iter gA k' (gA h)) = iter (faceFn D'.xs) k' (faceFn D'.xs (phi2 u1 u2 o1 o2 h))
        rw [ih (gA h) (hBijGA.2.1 h hh), hConj h hh]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hIterConj k h₁ hh₁).symm⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, phi2_inj_on_rest hV hBig _ (iter_mem hBijGA k hh₁) _ hh₂ ((hIterConj k h₁ hh₁).trans hk)⟩
  have hStepCore : ∀ h ∈ A, ∀ u ∈ A,
      phi2 u1 u2 o1 o2 u = ((phi2 u1 u2 o1 o2 h).1, !(phi2 u1 u2 o1 o2 h).2) →
      gA h = fD (u.1, !u.2) ∧ fD (u.1, !u.2) ∈ A := by
    intro h hh u hu hPhiU
    have hInjRest : ∀ w ∈ A, mapHE (sf2 u1 u2 o1 o2) w = mapHE (sf2 u1 u2 o1 o2) u → w = u :=
      fun w hw hEq => phi2_inj_on_rest hV hBig w hw u hu hEq
    have hCwD' : cwNextInList D'.xs (phi2 u1 u2 o1 o2 u) = (cwNextInList rest u).map (phi2 u1 u2 o1 o2) := by
      change cwNextInList (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) (mapHE (sf2 u1 u2 o1 o2) u) = _
      rw [substCrossingList_r2_eq]
      exact cwNextInList_mapLabels_of_inj (sf2 u1 u2 o1 o2) rest u hInjRest
    have hStepD' : faceStep D'.xs (phi2 u1 u2 o1 o2 h) = (cwNextInList rest u).map (phi2 u1 u2 o1 o2) := by
      unfold faceStep; rw [← hPhiU]; exact hCwD'
    rcases valid_faceStep_total D' hV' (phi2 u1 u2 o1 o2 h) (hPhiMem h hh) with ⟨v', hv'⟩
    rw [hv'] at hStepD'
    cases hcw : cwNextInList rest u with
    | none => rw [hcw] at hStepD'; cases hStepD'
    | some nxt =>
      rw [hcw] at hStepD'; simp only [Option.map_some, Option.some.injEq] at hStepD'
      have hnxtA : nxt ∈ A := faceStep_mem_allHalfEdges rest (u.1, !u.2) nxt (by
        unfold faceStep; simp only [Bool.not_not]; exact hcw)
      have hfD' : faceFn D'.xs (phi2 u1 u2 o1 o2 h) = phi2 u1 u2 o1 o2 nxt := by
        unfold faceFn; rw [hv', hStepD']; rfl
      have hgA : gA h = nxt := by
        unfold gA gAOf; rw [hfD', inv2_phi2_rest hV hBig nxt hnxtA]
      have hfD_eq : fD (u.1, !u.2) = nxt := by
        unfold fD faceFn faceStep; simp only [Bool.not_not]
        rw [cwNextInList_r2_rest_eq hV u hu, hcw]; rfl
      exact ⟨hgA.trans hfD_eq.symm, hfD_eq.symm ▸ hnxtA⟩
  have hInX12 : ∀ e, e ∈ inArcs [x1, x2] ↔ e = u1 ∨ e = eu ∨ e = o1 ∨ e = eo := by
    intro e; rcases hBig with ⟨_, _, hU, hO, _, _⟩
    simp only [inArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hU with ⟨h1, _, h2, _⟩ | ⟨h2, _, h1, _⟩ <;>
    rcases hO with ⟨h3, _, h4, _⟩ | ⟨h4, _, h3, _⟩ <;>
      rw [h1, h2, h3, h4] <;>
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hOutX12 : ∀ e, e ∈ outArcs [x1, x2] ↔ e = eu ∨ e = u2 ∨ e = eo ∨ e = o2 := by
    intro e; rcases hBig with ⟨_, _, hU, hO, _, _⟩
    simp only [outArcs, List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hU with ⟨_, h1, _, h2⟩ | ⟨_, h2, _, h1⟩ <;>
    rcases hO with ⟨_, h3, _, h4⟩ | ⟨_, h4, _, h3⟩ <;>
      rw [h1, h2, h3, h4] <;>
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hInRestOf : ∀ e, e ∈ inArcs (x1 :: x2 :: rest) → e ≠ u1 → e ≠ eu → e ≠ o1 → e ≠ eo → (e, false) ∈ A := by
    intro e he h1 h2 h3 h4
    apply (mem_allHalfEdges_false_iff rest e).mpr
    have hSplit : inArcs (x1 :: x2 :: rest) = inArcs [x1, x2] ++ inArcs rest := by
      simp only [inArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
    rw [hSplit] at he
    rcases List.mem_append.mp he with hx | hr
    · rcases (hInX12 e).mp hx with rfl | rfl | rfl | rfl
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact False.elim (h3 rfl)
      · exact False.elim (h4 rfl)
    · exact hr
  have hOutRestOf : ∀ e, e ∈ outArcs (x1 :: x2 :: rest) → e ≠ eu → e ≠ u2 → e ≠ eo → e ≠ o2 → (e, true) ∈ A := by
    intro e he h1 h2 h3 h4
    apply (mem_allHalfEdges_true_iff rest e).mpr
    have hSplit : outArcs (x1 :: x2 :: rest) = outArcs [x1, x2] ++ outArcs rest := by
      simp only [outArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
    rw [hSplit] at he
    rcases List.mem_append.mp he with hx | hr
    · rcases (hOutX12 e).mp hx with rfl | rfl | rfl | rfl
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact False.elim (h3 rfl)
      · exact False.elim (h4 rfl)
    · exact hr
  have hu2InD : u2 ∈ inArcs (x1 :: x2 :: rest) :=
    (valid_in_iff_out _ hV u2).mpr (by
      have hSplit : outArcs (x1 :: x2 :: rest) = outArcs [x1, x2] ++ outArcs rest := by
        simp only [outArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
      rw [hSplit]; exact List.mem_append_left _ ((hOutX12 u2).mpr (Or.inr (Or.inl rfl))))
  have ho1OutD : o1 ∈ outArcs (x1 :: x2 :: rest) :=
    (valid_in_iff_out _ hV o1).mp (by
      have hSplit : inArcs (x1 :: x2 :: rest) = inArcs [x1, x2] ++ inArcs rest := by
        simp only [inArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
      rw [hSplit]; exact List.mem_append_left _ ((hInX12 o1).mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hu2FMemA : (u2, false) ∈ A := hInRestOf u2 hu2InD huNe.symm hu2eu hu2o1 hu2eo
  have ho1TMemA : (o1, true) ∈ A := hOutRestOf o1 ho1OutD ho1eu hu2o1.symm ho1eo hoNe
  refine ⟨hBijGA, hCycGA, hConj, hOrbGA, ?_, ?_, ?_⟩
  ·
    intro ⟨e, fl⟩ hh hopp
    have hNotIn : e ≠ u2 ∧ e ≠ o2 := by
      have hout : (e, true) ∈ A := by cases fl; exact hopp; exact hh
      have heOut := (mem_allHalfEdges_true_iff rest e).mp hout
      exact ⟨fun h => hu2NO (h ▸ heOut), fun h => ho2NO (h ▸ heOut)⟩
    have hPhiSame : phi2 u1 u2 o1 o2 (e, !fl) = ((phi2 u1 u2 o1 o2 (e, fl)).1, !(phi2 u1 u2 o1 o2 (e, fl)).2) := rfl
    have hRes := hStepCore (e, fl) hh (e, !fl) hopp hPhiSame
    simpa only [Bool.not_not] using hRes
  ·
    intro ho2u1
    have hu1OutD : u1 ∈ outArcs (x1 :: x2 :: rest) :=
      (valid_in_iff_out _ hV u1).mp (by
        have hSplit : inArcs (x1 :: x2 :: rest) = inArcs [x1, x2] ++ inArcs rest := by
          simp only [inArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
        rw [hSplit]; exact List.mem_append_left _ ((hInX12 u1).mpr (Or.inl rfl)))
    have ho2InD : o2 ∈ inArcs (x1 :: x2 :: rest) :=
      (valid_in_iff_out _ hV o2).mpr (by
        have hSplit : outArcs (x1 :: x2 :: rest) = outArcs [x1, x2] ++ outArcs rest := by
          simp only [outArcs, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
        rw [hSplit]; exact List.mem_append_left _ ((hOutX12 o2).mpr (Or.inr (Or.inr (Or.inr rfl)))))
    have hu1TMemA : (u1, true) ∈ A := hOutRestOf u1 hu1OutD hu1eu huNe hu1eo (fun h => ho2u1 h.symm)
    have ho2FMemA : (o2, false) ∈ A := hInRestOf o2 ho2InD ho2u1 ho2eu hoNe.symm ho2eo
    have hsfU2 : sf2 u1 u2 o1 o2 u2 = u1 := by
      unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_false_of_ne (fun h => ho2u1 h.symm),
        Bool.false_eq_true, ite_false]
    have hsfO2 : sf2 u1 u2 o1 o2 o2 = o1 := by
      unfold sf2; rw [nat_beq_false_of_ne hu2o2.symm]; simp only [Bool.false_eq_true, ite_false,
        nat_beq_refl_pure, ite_true]
    have hsfU1 : sf2 u1 u2 o1 o2 u1 = u1 := by
      unfold sf2; rw [nat_beq_false_of_ne huNe]; simp only [Bool.false_eq_true, ite_false,
        nat_beq_false_of_ne (fun h => ho2u1 h.symm)]
    have hsfO1 : sf2 u1 u2 o1 o2 o1 = o1 := by
      unfold sf2; rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false,
        nat_beq_false_of_ne hoNe]
    refine ⟨hu1TMemA, hu2FMemA, ho1TMemA, ho2FMemA, ?_, ?_, ?_, ?_⟩
    · exact (hStepCore (u1, true) hu1TMemA (u2, false) hu2FMemA (by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfU1]; rfl)).1
    · exact (hStepCore (u2, false) hu2FMemA (u1, true) hu1TMemA (by unfold phi2 mapHE; dsimp only; rw [hsfU1, hsfU2]; rfl)).1
    · exact (hStepCore (o1, true) ho1TMemA (o2, false) ho2FMemA (by unfold phi2 mapHE; dsimp only; rw [hsfO2, hsfO1]; rfl)).1
    · exact (hStepCore (o2, false) ho2FMemA (o1, true) ho1TMemA (by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfO2]; rfl)).1
  ·
    intro ho2u1
    have hu1FNotA : (u1, false) ∉ A := fun hm => hu1NI ((mem_allHalfEdges_false_iff rest u1).mp hm)
    have hu1TNotA : (u1, true) ∉ A := fun hm => ho2NO (ho2u1 ▸ (mem_allHalfEdges_true_iff rest u1).mp hm)
    have hsfU2 : sf2 u1 u2 o1 o2 u2 = o1 := by
      unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, ho2u1, nat_beq_refl_pure]
    have hsfO1 : sf2 u1 u2 o1 o2 o1 = o1 := by
      unfold sf2; rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false,
        nat_beq_false_of_ne hoNe]
    refine ⟨ho1TMemA, hu2FMemA, hu1FNotA, hu1TNotA, ?_, ?_⟩
    · exact (hStepCore (o1, true) ho1TMemA (u2, false) hu2FMemA (by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfO1]; rfl)).1
    · exact (hStepCore (u2, false) hu2FMemA (o1, true) ho1TMemA (by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfU2]; rfl)).1

/-- The 4 local R2 face-step patterns covering all 8 `r2Pair` orientations/signs. -/
inductive R2Pat
  | P1
  | P2
  | P3
  | P4
  deriving DecidableEq

/-- Canonical 12-tuple `(hB1, hB2, hOppU, hOppO, a₀, hEa, b₀, hEb, pU, qU, pO, qO)` for each `R2Pat`. -/
def r2PatTuple (eu eo u1 u2 o1 o2 : Nat) : R2Pat →
    HalfEdge × HalfEdge × HalfEdge × HalfEdge ×
    HalfEdge × HalfEdge × HalfEdge × HalfEdge ×
    HalfEdge × HalfEdge × HalfEdge × HalfEdge
  | .P1 => ((eu, false), (eo, true), (eu, true), (eo, false),
            (u1, true), (o1, false), (o2, false), (u2, true),
            (o1, true), (o2, true), (u2, false), (u1, false))
  | .P2 => ((eu, true), (eo, false), (eu, false), (eo, true),
            (o1, true), (u1, false), (u2, false), (o2, true),
            (o2, false), (o1, false), (u1, true), (u2, true))
  | .P3 => ((eu, true), (eo, true), (eu, false), (eo, false),
            (u2, false), (o1, false), (o2, false), (u1, false),
            (o1, true), (o2, true), (u1, true), (u2, true))
  | .P4 => ((eu, false), (eo, false), (eu, true), (eo, true),
            (o1, true), (u2, true), (u1, true), (o2, true),
            (o2, false), (o1, false), (u2, false), (u1, false))

/-- **Master 8-Case Local R2 Extractor:**
    Given ANY valid `D = ⟨x1 :: x2 :: rest⟩` with `IsR2Bigon x1 x2 eu eo u1 u2 o1 o2`,
    extracts `pat : R2Pat` with:
    1. Exact 8 `faceStep D.xs` equations along the 2-gon and the 4 boundary chains;
    2. Exact `eta`, `muTerm`, White cancellation, and explicit `(hB1, hEa, hEb)` Black rank-2 formula
       for EVERY valid coloring `c` and `BlackChart D c`! -/
theorem r2_extract_local_data {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2) :
    ∃ pat : R2Pat,
      let (hB1, hB2, hOppU, hOppO, a₀, hEa, b₀, hEb, pU, qU, pO, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      (∀ h ∈ allHalfEdges [x1, x2],
        h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO) ∧
      hB1 ∈ allHalfEdges (x1 :: x2 :: rest) ∧ hB2 ∈ allHalfEdges (x1 :: x2 :: rest) ∧
      faceStep (x1 :: x2 :: rest) hB1 = some hB2 ∧
      faceStep (x1 :: x2 :: rest) hB2 = some hB1 ∧
      faceStep (x1 :: x2 :: rest) a₀ = some hEa ∧
      faceStep (x1 :: x2 :: rest) b₀ = some hEb ∧
      faceStep (x1 :: x2 :: rest) pU = some hOppU ∧
      faceStep (x1 :: x2 :: rest) hOppU = some qU ∧
      faceStep (x1 :: x2 :: rest) pO = some hOppO ∧
      faceStep (x1 :: x2 :: rest) hOppO = some qO ∧
      (∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        eta x2 c = -(eta x1 c) ∧ (eta x1 c = 1 ∨ eta x1 c = -1) ∧
        muTerm x1 c + muTerm x2 c = 0 ∧
        c hB2 = c hB1 ∧ c hEa = c hB1 ∧ c hEb = c hB1 ∧
        c hOppU = !(c hB1) ∧ c hOppO = !(c hB1) ∧
        c qU = !(c hB1) ∧ c qO = !(c hB1) ∧
        (c hB1 = true →
          ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧ ∀ i j,
            let b0 := ch.fId hB1
            let b1 := ch.fId hEa
            let b2 := ch.fId hEb
            let v1 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b1 then 1 else 0)
            let v2 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b2 then 1 else 0)
            crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
            crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
              ε * v1 i * v1 j + (-ε) * v2 i * v2 j)) := by
  rcases isR2Bigon_eq_r2Pair hBig with ⟨uFwd, oFwd, p1, hPair⟩
  have hst1 := valid_faceStep_ccw ⟨x1 :: x2 :: rest⟩ hV x1 (List.mem_cons_self ..)
  have hst2 := valid_faceStep_ccw ⟨x1 :: x2 :: rest⟩ hV x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hEtaMuOpp : ∀ (c : HalfEdge → Bool) (y1 y2 : Crossing),
      y2.pos = !y1.pos → c (y1.a, false) = !(c (y2.a, false)) →
      eta y2 c = -(eta y1 c) ∧ (eta y1 c = 1 ∨ eta y1 c = -1) ∧ muTerm y1 c + muTerm y2 c = 0 := by
    intro c ⟨a1, b1, c1, d1, q1⟩ ⟨a2, b2, c2, d2, q2⟩ hq hopp
    dsimp only at hq hopp; subst hq
    unfold eta muTerm; dsimp only; rw [hopp]
    cases q1 <;> cases c (a2, false) <;> decide
  have hBlackMatch : ∀ (p1a p1b p2a p2b b0 b1 b2 : Nat) (e1 e2 : Int),
      e2 = -e1 →
      ((p1a = b0 ∧ p1b = b1) ∨ (p1a = b1 ∧ p1b = b0)) →
      ((p2a = b0 ∧ p2b = b2) ∨ (p2a = b2 ∧ p2b = b0)) →
      ∀ i j,
        crossingMatEntry p1a p1b e1 i j + crossingMatEntry p2a p2b e2 i j =
          e1 * (((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0))) *
               (((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0))) +
          (-e1) * (((if i = b0 then 1 else 0) - (if i = b2 then 1 else 0))) *
                  (((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0))) := by
    intro p1a p1b p2a p2b b0 b1 b2 e1 e2 he2 hp1 hp2 i j
    subst he2
    have h1 : crossingMatEntry p1a p1b e1 i j =
        e1 * (((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0))) *
             (((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0))) := by
      rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [crossingMatEntry_as_rank1, Int.mul_assoc]
      · rw [crossingMatEntry_swap_pair, crossingMatEntry_as_rank1, Int.mul_assoc]
    have h2 : crossingMatEntry p2a p2b (-e1) i j =
        (-e1) * (((if i = b0 then (1 : Int) else 0) - (if i = b2 then 1 else 0))) *
                (((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0))) := by
      rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [crossingMatEntry_as_rank1, Int.mul_assoc]
      · rw [crossingMatEntry_swap_pair, crossingMatEntry_as_rank1, Int.mul_assoc]
    rw [h1, h2]
  have hBlackMatchSwap : ∀ (p1a p1b p2a p2b b0 b1 b2 : Nat) (e1 e2 : Int),
      e2 = -e1 →
      ((p1a = b0 ∧ p1b = b2) ∨ (p1a = b2 ∧ p1b = b0)) →
      ((p2a = b0 ∧ p2b = b1) ∨ (p2a = b1 ∧ p2b = b0)) →
      ∀ i j,
        crossingMatEntry p1a p1b e1 i j + crossingMatEntry p2a p2b e2 i j =
          e2 * (((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0))) *
               (((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0))) +
          (-e2) * (((if i = b0 then 1 else 0) - (if i = b2 then 1 else 0))) *
                  (((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0))) := by
    intro p1a p1b p2a p2b b0 b1 b2 e1 e2 he2 hp1 hp2 i j
    have h := hBlackMatch p2a p2b p1a p1b b0 b1 b2 e2 e1 (by rw [he2, Int.neg_neg]) hp2 hp1 i j
    rw [Int.add_comm] at h; exact h
  have hNegPM : ∀ e : Int, (e = 1 ∨ e = -1) → (-e = 1 ∨ -e = -1) := fun e h => by
    rcases h with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
  have hNotEq : ∀ a b : Bool, a = !b → b = !a := fun a b h => by cases a <;> cases b <;> cases h <;> rfl
  cases uFwd <;> cases oFwd <;> cases p1 <;>
    simp only [r2Pair, Crossing.mkIO, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
      Prod.mk.injEq] at hPair <;>
    rcases hPair with ⟨rfl, rfl⟩ <;>
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at hst1 hst2
  · have hB1Mem : (eu, false) ∈ allHalfEdges (⟨eu, eo, u2, o2, false⟩ :: ⟨u1, eo, eu, o1, true⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P1, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst2.2.1, hst1.1, hst2.2.2.2, hst1.2.2.1, hst2.2.2.1, hst1.2.2.2, hst1.2.1, hst2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, true) = c (eu, false) := hVal.1 _ hB1Mem _ hst2.2.1
    have hopp : c (eu, false) = !(c (u1, false)) := hNotEq _ _ (hcolB ▸ hcor2.1)
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨eu, eo, u2, o2, false⟩ ⟨u1, eo, eu, o1, true⟩ rfl hopp
    have hcEa : c (o1, false) = c (eu, false) := hcor2.2.2.symm.trans hcolB
    have hcEb : c (u2, true) = c (eu, false) := hcor1.2.1.symm
    have hcOU : c (eu, true) = !(c (eu, false)) := hcor2.2.1.symm.trans (hNotEq _ _ hopp)
    have hcOO : c (eo, false) = !(c (eu, false)) := hNotEq _ _ hcor1.1
    have hcqU : c (o2, true) = !(c (eu, false)) := hcor1.2.2.symm.trans hcOO
    have hcqO : c (u1, false) = !(c (eu, false)) := hNotEq _ _ hopp
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc20 : c (u1, false) = false := by rw [hcqO, hB]; rfl
    have hfB : ch.fId (eo, true) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst2.2.1 hB
    refine ⟨eta ⟨u1, eo, eu, o1, true⟩ c, he2 ▸ hNegPM _ he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hB, ite_true]
    have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20, Bool.false_eq_true, ite_false]
    rw [hcp1, hcp2]
    exact hBlackMatchSwap _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hfB, rfl⟩) i j
  · have hB1Mem : (eu, true) ∈ allHalfEdges (⟨eu, o2, u2, eo, true⟩ :: ⟨u1, o1, eu, eo, false⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P2, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst1.2.2.2, hst2.2.2.1, hst2.1, hst1.2.1, hst1.1, hst2.2.1, hst2.2.2.2, hst1.2.2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, false) = c (eu, true) := hVal.1 _ hB1Mem _ hst1.2.2.2
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor1.1; rw [hcor1.2.2, hcolB, ← hcor2.2.1] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨eu, o2, u2, eo, true⟩ ⟨u1, o1, eu, eo, false⟩ rfl hopp
    have hcEa : c (u1, false) = c (eu, true) := hcor2.2.1
    have hcEb : c (o2, true) = c (eu, true) := hcor1.2.2.trans hcolB
    have hcOU : c (eu, false) = !(c (eu, true)) := by rw [hopp, hcEa]
    have hcOO : c (eo, true) = !(c (eu, true)) := hcor2.2.2.symm.trans (hNotEq _ _ (hcEa ▸ hcor2.1))
    have hcqU : c (o1, false) = !(c (eu, true)) := hNotEq _ _ (hcEa ▸ hcor2.1)
    have hcqO : c (u2, true) = !(c (eu, true)) := hcor1.2.1.symm.trans hcOU
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (eu, false) = false := by rw [hcOU, hB]; rfl
    have hc20 : c (u1, false) = true := hcEa.trans hB
    have hfB : ch.fId (eo, false) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst1.2.2.2 hB
    refine ⟨eta ⟨u1, o1, eu, eo, false⟩ c, he2 ▸ hNegPM _ he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10, Bool.false_eq_true, ite_false]
    have hcp2 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20, ite_true]
    rw [hcp1, hcp2]
    exact hBlackMatchSwap _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, hfB⟩) (Or.inr ⟨rfl, rfl⟩) i j
  · have hB1Mem : (eu, true) ∈ allHalfEdges (⟨eu, o1, u2, eo, false⟩ :: ⟨u1, o2, eu, eo, true⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P3, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst1.2.2.2, hst2.2.2.1, hst1.2.1, hst2.1, hst1.1, hst2.2.1, hst2.2.2.2, hst1.2.2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, true) = c (eu, true) := hVal.1 _ hB1Mem _ hst1.2.2.2
    have hopp : c (eu, false) = !(c (u1, false)) := by
      have h1 := hcor1.1; rw [hcor1.2.2, hcolB, ← hcor2.2.1] at h1; exact h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨eu, o1, u2, eo, false⟩ ⟨u1, o2, eu, eo, true⟩ rfl hopp
    have hcEa : c (o1, false) = c (eu, true) := hcor1.2.2.trans hcolB
    have hcEb : c (u1, false) = c (eu, true) := hcor2.2.1
    have hcOU : c (eu, false) = !(c (eu, true)) := by rw [hopp, hcEb]
    have hcOO : c (eo, false) = !(c (eu, true)) := hcor2.2.2.symm.trans (hNotEq _ _ (hcEb ▸ hcor2.1))
    have hcqU : c (o2, true) = !(c (eu, true)) := hNotEq _ _ (hcEb ▸ hcor2.1)
    have hcqO : c (u2, true) = !(c (eu, true)) := hcor1.2.1.symm.trans hcOU
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (eu, false) = false := by rw [hcOU, hB]; rfl
    have hc20 : c (u1, false) = true := hcEb.trans hB
    have hfB : ch.fId (eo, true) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst1.2.2.2 hB
    refine ⟨eta ⟨eu, o1, u2, eo, false⟩ c, he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10]
    have hcp2 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20]
    rw [hcp1, hcp2]
    exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, hfB⟩) (Or.inr ⟨rfl, rfl⟩) i j
  · have hB1Mem : (eu, false) ∈ allHalfEdges (⟨eu, eo, u2, o1, true⟩ :: ⟨u1, eo, eu, o2, false⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P4, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst2.2.1, hst1.1, hst1.2.2.1, hst2.2.2.2, hst2.2.2.1, hst1.2.2.2, hst1.2.1, hst2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, false) = c (eu, false) := hVal.1 _ hB1Mem _ hst2.2.1
    have hopp : c (eu, false) = !(c (u1, false)) := hNotEq _ _ (hcolB ▸ hcor2.1)
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨eu, eo, u2, o1, true⟩ ⟨u1, eo, eu, o2, false⟩ rfl hopp
    have hcEa : c (u2, true) = c (eu, false) := hcor1.2.1.symm
    have hcEb : c (o2, true) = c (eu, false) := hcor2.2.2.symm.trans hcolB
    have hcOU : c (eu, true) = !(c (eu, false)) := hcor2.2.1.symm.trans (hNotEq _ _ hopp)
    have hcOO : c (eo, true) = !(c (eu, false)) := hNotEq _ _ hcor1.1
    have hcqU : c (o1, false) = !(c (eu, false)) := hcor1.2.2.symm.trans hcOO
    have hcqO : c (u1, false) = !(c (eu, false)) := hNotEq _ _ hopp
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc20 : c (u1, false) = false := by rw [hcqO, hB]; rfl
    have hfB : ch.fId (eo, false) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst2.2.1 hB
    refine ⟨eta ⟨eu, eo, u2, o1, true⟩ c, he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hB]
    have hcp2 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20]
    rw [hcp1, hcp2]
    exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hfB, rfl⟩) i j
  · have hB1Mem : (eu, false) ∈ allHalfEdges (⟨u1, eo, eu, o2, false⟩ :: ⟨eu, eo, u2, o1, true⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P4, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst1.2.1, hst2.1, hst2.2.2.1, hst1.2.2.2, hst1.2.2.1, hst2.2.2.2, hst2.2.1, hst1.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, false) = c (eu, false) := hVal.1 _ hB1Mem _ hst1.2.1
    have hopp : c (u1, false) = !(c (eu, false)) := hcolB ▸ hcor1.1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨u1, eo, eu, o2, false⟩ ⟨eu, eo, u2, o1, true⟩ rfl hopp
    have hcEa : c (u2, true) = c (eu, false) := hcor2.2.1.symm
    have hcEb : c (o2, true) = c (eu, false) := hcor1.2.2.symm.trans hcolB
    have hcOU : c (eu, true) = !(c (eu, false)) := hcor1.2.1.symm.trans hopp
    have hcOO : c (eo, true) = !(c (eu, false)) := hNotEq _ _ hcor2.1
    have hcqU : c (o1, false) = !(c (eu, false)) := hcor2.2.2.symm.trans hcOO
    have hcqO : c (u1, false) = !(c (eu, false)) := hopp
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (u1, false) = false := by rw [hopp, hB]; rfl
    have hfB : ch.fId (eo, false) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst1.2.1 hB
    refine ⟨eta ⟨eu, eo, u2, o1, true⟩ c, he2 ▸ hNegPM _ he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o2, false⟩ = (ch.fId (eo, false), ch.fId (o2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10]
    have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o1, true⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hB]
    rw [hcp1, hcp2]
    exact hBlackMatchSwap _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨hfB, rfl⟩) (Or.inl ⟨rfl, rfl⟩) i j
  · have hB1Mem : (eu, true) ∈ allHalfEdges (⟨u1, o2, eu, eo, true⟩ :: ⟨eu, o1, u2, eo, false⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P3, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst2.2.2.2, hst1.2.2.1, hst2.2.1, hst1.1, hst2.1, hst1.2.1, hst1.2.2.2, hst2.2.2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, true) = c (eu, true) := hVal.1 _ hB1Mem _ hst2.2.2.2
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor2.1; rw [hcor2.2.2, hcolB, ← hcor1.2.1] at h1; exact hNotEq _ _ h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨u1, o2, eu, eo, true⟩ ⟨eu, o1, u2, eo, false⟩ rfl hopp
    have hcEa : c (o1, false) = c (eu, true) := hcor2.2.2.trans hcolB
    have hcEb : c (u1, false) = c (eu, true) := hcor1.2.1
    have hcOU : c (eu, false) = !(c (eu, true)) := hNotEq _ _ (hcEb ▸ hopp)
    have hcOO : c (eo, false) = !(c (eu, true)) := hcor1.2.2.symm.trans (hNotEq _ _ (hcEb ▸ hcor1.1))
    have hcqU : c (o2, true) = !(c (eu, true)) := hNotEq _ _ (hcEb ▸ hcor1.1)
    have hcqO : c (u2, true) = !(c (eu, true)) := hcor2.2.1.symm.trans hcOU
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (u1, false) = true := hcEb.trans hB
    have hc20 : c (eu, false) = false := by rw [hcOU, hB]; rfl
    have hfB : ch.fId (eo, true) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst2.2.2.2 hB
    refine ⟨eta ⟨eu, o1, u2, eo, false⟩ c, he2 ▸ hNegPM _ he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨u1, o2, eu, eo, true⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10]
    have hcp2 : chartCrossingPair c ch.fId ⟨eu, o1, u2, eo, false⟩ = (ch.fId (o1, false), ch.fId (eo, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc20]
    rw [hcp1, hcp2]
    exact hBlackMatchSwap _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, hfB⟩) i j
  · have hB1Mem : (eu, true) ∈ allHalfEdges (⟨u1, o1, eu, eo, false⟩ :: ⟨eu, o2, u2, eo, true⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P2, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst2.2.2.2, hst1.2.2.1, hst1.1, hst2.2.1, hst2.1, hst1.2.1, hst1.2.2.2, hst2.2.2.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, false) = c (eu, true) := hVal.1 _ hB1Mem _ hst2.2.2.2
    have hopp : c (u1, false) = !(c (eu, false)) := by
      have h1 := hcor2.1; rw [hcor2.2.2, hcolB, ← hcor1.2.1] at h1; exact hNotEq _ _ h1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨u1, o1, eu, eo, false⟩ ⟨eu, o2, u2, eo, true⟩ rfl hopp
    have hcEa : c (u1, false) = c (eu, true) := hcor1.2.1
    have hcEb : c (o2, true) = c (eu, true) := hcor2.2.2.trans hcolB
    have hcOU : c (eu, false) = !(c (eu, true)) := hNotEq _ _ (hcEa ▸ hopp)
    have hcOO : c (eo, true) = !(c (eu, true)) := hcor1.2.2.symm.trans (hNotEq _ _ (hcEa ▸ hcor1.1))
    have hcqU : c (o1, false) = !(c (eu, true)) := hNotEq _ _ (hcEa ▸ hcor1.1)
    have hcqO : c (u2, true) = !(c (eu, true)) := hcor2.2.1.symm.trans hcOU
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (u1, false) = true := hcEa.trans hB
    have hc20 : c (eu, false) = false := by rw [hcOU, hB]; rfl
    have hfB : ch.fId (eo, false) = ch.fId (eu, true) := ch.step_eq _ hB1Mem _ hst2.2.2.2 hB
    refine ⟨eta ⟨u1, o1, eu, eo, false⟩ c, he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨u1, o1, eu, eo, false⟩ = (ch.fId (u1, false), ch.fId (eu, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hc10, ite_true]
    have hcp2 : chartCrossingPair c ch.fId ⟨eu, o2, u2, eo, true⟩ = (ch.fId (o2, true), ch.fId (eo, false)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc20, Bool.false_eq_true, ite_false]
    rw [hcp1, hcp2]
    exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, hfB⟩) i j
  · have hB1Mem : (eu, false) ∈ allHalfEdges (⟨u1, eo, eu, o1, true⟩ :: ⟨eu, eo, u2, o2, false⟩ :: rest) := by simp [allHalfEdges, ccwHalfEdges]
    refine ⟨.P1, fun h hm => by simp [allHalfEdges, ccwHalfEdges] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
      hB1Mem, by simp [allHalfEdges, ccwHalfEdges],
      hst1.2.1, hst2.1, hst1.2.2.2, hst2.2.2.1, hst1.2.2.1, hst2.2.2.2, hst2.2.1, hst1.1, ?_⟩
    intro c ch hVal
    have hcor1 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_self ..)
    have hcor2 := valid_coloring_corners _ hV c hVal _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hcor1 hcor2
    have hcolB : c (eo, true) = c (eu, false) := hVal.1 _ hB1Mem _ hst1.2.1
    have hopp : c (u1, false) = !(c (eu, false)) := hcolB ▸ hcor1.1
    have ⟨he2, he1pm, hmu⟩ := hEtaMuOpp c ⟨u1, eo, eu, o1, true⟩ ⟨eu, eo, u2, o2, false⟩ rfl hopp
    have hcEa : c (o1, false) = c (eu, false) := hcor1.2.2.symm.trans hcolB
    have hcEb : c (u2, true) = c (eu, false) := hcor2.2.1.symm
    have hcOU : c (eu, true) = !(c (eu, false)) := hcor1.2.1.symm.trans hopp
    have hcOO : c (eo, false) = !(c (eu, false)) := hNotEq _ _ hcor2.1
    have hcqU : c (o2, true) = !(c (eu, false)) := hcor2.2.2.symm.trans hcOO
    have hcqO : c (u1, false) = !(c (eu, false)) := hopp
    refine ⟨he2, he1pm, hmu, hcolB, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, fun hB => ?_⟩
    have hc10 : c (u1, false) = false := by rw [hopp, hB]; rfl
    have hfB : ch.fId (eo, true) = ch.fId (eu, false) := ch.step_eq _ hB1Mem _ hst1.2.1 hB
    refine ⟨eta ⟨u1, eo, eu, o1, true⟩ c, he1pm, fun i j => ?_⟩
    have hcp1 : chartCrossingPair c ch.fId ⟨u1, eo, eu, o1, true⟩ = (ch.fId (eo, true), ch.fId (o1, false)) := by
      simp only [chartCrossingPair, ccwHalfEdges, ite_true, hc10, Bool.false_eq_true, ite_false]
    have hcp2 : chartCrossingPair c ch.fId ⟨eu, eo, u2, o2, false⟩ = (ch.fId (eu, false), ch.fId (u2, true)) := by
      simp only [chartCrossingPair, ccwHalfEdges, Bool.false_eq_true, ite_false, hB, ite_true]
    rw [hcp1, hcp2]
    exact hBlackMatch _ _ _ _ _ _ _ _ _ he2 (Or.inl ⟨hfB, rfl⟩) (Or.inl ⟨rfl, rfl⟩) i j

/-! ## Section 3: Universal White/Black Matrix Bridges & Cases A / B / C Transport -/

/-- Universal White-bigon `chartGLSig` equality (handles A-Fwd, A-Bwd, C-Fwd, C-Bwd!). -/
theorem r2_white_glSig_from_rest {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c) (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (hmEq : ch'.m = ch.m)
    (hColEq : ∀ h ∈ allHalfEdges rest, c' (phi2 u1 u2 o1 o2 h) = c h)
    (hIdEq : ∀ h ∈ allHalfEdges rest, c h = true → ch'.fId (phi2 u1 u2 o1 o2 h) = ch.fId h)
    (hWhite : ∀ hB1 hB2, hB1.1 = eu → hB2.1 = eo →
      faceStep (x1 :: x2 :: rest) hB1 = some hB2 → faceStep (x1 :: x2 :: rest) hB2 = some hB1 → c hB1 = false) :
    chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
      chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch := by
  have hW := r2_white_bigon_glSig_eq sylvesterSigLaws hV hBig c ch hVal hWhite
  rw [hW]
  unfold chartGLSig
  have hMat : ∀ i, i < ch.m → ∀ j, j < ch.m →
      chartGoeritz ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' i j =
      chartGoeritzList c ch.fId rest i j := by
    intro i _ j _
    let fId' := ch'.fId
    change chartGoeritzList c' fId' (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) i j = _
    rw [substCrossingList_r2_eq, ← chartGoeritzList_mapLabels_back (sf2 u1 u2 o1 o2) c' fId' rest i j]
    apply chartGoeritzList_congr_black
    intro y hy
    have hcor := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal y
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have hm : ∀ h ∈ allHalfEdges [y], h ∈ allHalfEdges rest := fun h hm => mem_allHalfEdges_of_mem_xs hy h hm
    have h0m : (ccwHalfEdges y).1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
    have h1m : (ccwHalfEdges y).2.1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
    have h2m : (ccwHalfEdges y).2.2.1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
    have h3m : (ccwHalfEdges y).2.2.2 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
    refine ⟨hColEq _ h0m, fun hc0 => ?_, fun hc0 => ?_⟩
    · have hc0' : c (ccwHalfEdges y).1 = true := (hColEq _ h0m).symm.trans hc0
      have hc2' : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0'
      exact ⟨hIdEq _ h0m hc0', hIdEq _ h2m hc2'⟩
    · have hc0' : c (ccwHalfEdges y).1 = false := (hColEq _ h0m).symm.trans hc0
      have hc1' : c (ccwHalfEdges y).2.1 = true := by
        have h1 : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
        rw [hc0'] at h1; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1; cases h1; rfl
      have hc3' : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1'
      exact ⟨hIdEq _ h1m hc1', hIdEq _ h3m hc3'⟩
  have hMu : muTotal ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' = muTotal ⟨rest⟩ c := by
    rw [substCrossingList_r2_eq, ← muTotal_mapLabels_back (sf2 u1 u2 o1 o2) c' rest]
    apply muTotal_congr_list
    intro y hy
    have hm : (y.a, false) ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy _
      (by rcases y with ⟨a, b, d1, d2, pos⟩; cases pos <;> simp [allHalfEdges, ccwHalfEdges])
    exact hColEq (y.a, false) hm
  have hSym' : Sym ch.m (chartGoeritz ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch') := by
    rw [← hmEq]; exact chartGoeritz_sym _ c' ch'
  rw [hmEq, sylvesterSigLaws.congr_mat ch.m _ _ hSym' hMat, hMu]

/-- Universal Black-bigon `chartGLSig` equality via `sig_r2_black_bigon_elimination`
    (handles ALL 4 Black directions: A-Fwd, A-Bwd, C-Fwd, C-Bwd!). -/
theorem r2_black_glSig_from_merge {x1 x2 : Crossing} {rest : List Crossing} {u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c) (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (n b0 b1 b2 : Nat) (ε : Int)
    (hmD : ch.m = n + 2) (hmD' : ch'.m = n)
    (hb0Lt : b0 < n + 2) (hb1Lt : b1 < n + 2) (hb2Lt : b2 < n + 2)
    (hb1Ne0 : b1 ≠ b0) (hb2Ne0 : b2 ≠ b0) (hb12 : b1 ≠ b2)
    (hεNe0 : ε ≠ 0)
    (hMu : muTerm x1 c + muTerm x2 c = 0)
    (hQuad : ∀ i j,
      let v1 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b1 then 1 else 0)
      let v2 : Nat → Int := fun a => (if a = b0 then 1 else 0) - (if a = b2 then 1 else 0)
      crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
      crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
        ε * v1 i * v1 j + (-ε) * v2 i * v2 j)
    (hColEq : ∀ h ∈ allHalfEdges rest, c' (phi2 u1 u2 o1 o2 h) = c h)
    (hNoB0Rest : ∀ h ∈ allHalfEdges rest, c h = true → ch.fId h ≠ b0)
    (hIdMerge : ∀ h ∈ allHalfEdges rest, c h = true →
      let sw1 := swapIdx b0 (n + 1)
      let sw2 := swapIdx (sw1 b2) n
      let perm := fun a => sw2 (sw1 a)
      ch'.fId (phi2 u1 u2 o1 o2 h) = mergeIdx (perm b1) n (perm (ch.fId h))) :
    chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
      chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch := by
  let sw1 : Nat → Nat := swapIdx b0 (n + 1)
  let b2' := sw1 b2
  let sw2 : Nat → Nat := swapIdx b2' n
  let perm : Nat → Nat := fun a => sw2 (sw1 a)
  let k := perm b1
  have hSw1LtOfNe : ∀ a, a < n + 2 → a ≠ b0 → sw1 a < n + 1 := by
    intro a ha hne; unfold sw1 swapIdx
    dby_cases h : a = n + 1
    · rw [ite_eq_right hne, ite_eq_left h]; omega
    · rw [ite_eq_right hne, ite_eq_right h]; omega
  have hb2'Lt : b2' < n + 1 := hSw1LtOfNe b2 hb2Lt hb2Ne0
  have hb1'Lt : sw1 b1 < n + 1 := hSw1LtOfNe b1 hb1Lt hb1Ne0
  have hb1'Ne2' : sw1 b1 ≠ b2' := fun h => by
    have h' := congrArg sw1 h; dsimp only [sw1, b2'] at h'
    rw [swapIdx_involutive, swapIdx_involutive] at h'; exact hb12 h'
  have hkLt : k < n := by
    unfold k perm sw2 swapIdx
    dby_cases h : sw1 b1 = n
    · rw [ite_eq_right hb1'Ne2', ite_eq_left h]; omega
    · rw [ite_eq_right hb1'Ne2', ite_eq_right h]; omega
  have hPermB0 : perm b0 = n + 1 := by
    dsimp only [perm, sw1, sw2, swapIdx]
    rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hb2'Lt), ite_eq_right (Nat.succ_ne_self n)]
  have hPermB2 : perm b2 = n := by
    dsimp only [perm, sw2, swapIdx]; rw [ite_eq_left rfl]
  have hPermRestLt : ∀ h ∈ allHalfEdges rest, c h = true → perm (ch.fId h) < n + 1 := by
    intro h hh hc
    have hD : h ∈ allHalfEdges (x1 :: x2 :: rest) := by
      simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))
    have h1 := hSw1LtOfNe (ch.fId h) (hmD ▸ ch.lt h hD hc) (hNoB0Rest h hh hc)
    unfold perm sw2 swapIdx
    dby_cases h' : sw1 (ch.fId h) = b2'
    · rw [ite_eq_left h']; exact Nat.lt_succ_self n
    · dby_cases h'' : sw1 (ch.fId h) = n
      · rw [ite_eq_right h', ite_eq_left h'']; exact hb2'Lt
      · rw [ite_eq_right h', ite_eq_right h'']; exact h1
  let A_rest : Mat := chartGoeritzList c (fun h => perm (ch.fId h)) rest
  have hArestSym : Sym (n + 1) A_rest := fun i _ j _ => chartGoeritzList_symm c _ rest i j
  have hRestPairsLt : ∀ y ∈ rest,
      (chartCrossingPair c (fun h => perm (ch.fId h)) y).1 < n + 1 ∧
      (chartCrossingPair c (fun h => perm (ch.fId h)) y).2 < n + 1 := by
    intro y hy
    have hcor := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal y
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have hm : ∀ h ∈ allHalfEdges [y], h ∈ allHalfEdges rest := fun h hm => mem_allHalfEdges_of_mem_xs hy h hm
    dsimp only [chartCrossingPair]
    cases hc0 : c (ccwHalfEdges y).1
    · have hc1 : c (ccwHalfEdges y).2.1 = true := by
        have h1' : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
        rw [hc0] at h1'; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1'; cases h1'; rfl
      have hc3 : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨hPermRestLt _ (hm _ (by simp [allHalfEdges])) hc1, hPermRestLt _ (hm _ (by simp [allHalfEdges])) hc3⟩
    · have hc2 : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0
      simp only [ite_true]
      exact ⟨hPermRestLt _ (hm _ (by simp [allHalfEdges])) hc0, hPermRestLt _ (hm _ (by simp [allHalfEdges])) hc2⟩
  have ⟨hZeroR, hZeroC⟩ := chartGoeritzList_zero_row_col c (fun h => perm (ch.fId h)) (n + 1) rest
    (fun y hy => ⟨Nat.ne_of_lt (hRestPairsLt y hy).1, Nat.ne_of_lt (hRestPairsLt y hy).2⟩)
  let A_merged : Mat := fun i j =>
    A_rest i j + (if i = k then A_rest n j else 0) +
      (if j = k then A_rest i n else 0) + (if i = k ∧ j = k then A_rest n n else 0)
  have hD'EqMerged : ∀ i, i < n → ∀ j, j < n →
      chartGoeritz ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' i j = A_merged i j := by
    intro i hi j hj
    let fId' := ch'.fId
    change chartGoeritzList c' fId' (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) i j = _
    rw [substCrossingList_r2_eq, ← chartGoeritzList_mapLabels_back (sf2 u1 u2 o1 o2) c' fId' rest i j]
    have hCong : chartGoeritzList (fun h => c' (mapHE (sf2 u1 u2 o1 o2) h))
        (fun h => fId' (mapHE (sf2 u1 u2 o1 o2) h)) rest i j =
        chartGoeritzList c (fun h => mergeIdx k n (perm (ch.fId h))) rest i j := by
      apply chartGoeritzList_congr_black
      intro y hy
      have hcor := valid_coloring_corners ⟨x1 :: x2 :: rest⟩ hV c hVal y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      have hm : ∀ h ∈ allHalfEdges [y], h ∈ allHalfEdges rest := fun h hm => mem_allHalfEdges_of_mem_xs hy h hm
      have h0m : (ccwHalfEdges y).1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
      have h1m : (ccwHalfEdges y).2.1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
      have h2m : (ccwHalfEdges y).2.2.1 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
      have h3m : (ccwHalfEdges y).2.2.2 ∈ allHalfEdges rest := hm _ (by simp [allHalfEdges])
      refine ⟨hColEq _ h0m, fun hc0 => ?_, fun hc0 => ?_⟩
      · have hc0' : c (ccwHalfEdges y).1 = true := (hColEq _ h0m).symm.trans hc0
        have hc2' : c (ccwHalfEdges y).2.2.1 = true := hcor.2.1.symm.trans hc0'
        exact ⟨hIdMerge _ h0m hc0', hIdMerge _ h2m hc2'⟩
      · have hc0' : c (ccwHalfEdges y).1 = false := (hColEq _ h0m).symm.trans hc0
        have hc1' : c (ccwHalfEdges y).2.1 = true := by
          have h1 : c (ccwHalfEdges y).1 = !(c (ccwHalfEdges y).2.1) := hcor.1
          rw [hc0'] at h1; cases h : c (ccwHalfEdges y).2.1; rw [h] at h1; cases h1; rfl
        have hc3' : c (ccwHalfEdges y).2.2.2 = true := hcor.2.2.symm.trans hc1'
        exact ⟨hIdMerge _ h1m hc1', hIdMerge _ h3m hc3'⟩
    rw [hCong]
    exact chartGoeritzList_mergeIdx c (fun h => perm (ch.fId h)) k n rest hRestPairsLt i j hi hj
  have hNegEpsNe0 : -ε ≠ 0 := fun h => hεNe0 (by
    have h0 : ∀ x : Int, -x = 0 → x = 0 := fun x hx => by omega
    exact h0 ε h)
  have hElim := sig_r2_black_bigon_elimination sylvesterSigLaws n k (-ε) A_rest hkLt
    hNegEpsNe0 hArestSym hZeroR hZeroC
  have hSw1 := matSig_swap sylvesterSigLaws ch.m b0 (n + 1) (chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch)
    (chartGoeritz_sym _ c ch) (hmD.symm ▸ hb0Lt) (by omega)
  have hSymSw1 : Sym ch.m (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 i) (sw1 j)) := fun i hi j hj =>
    chartGoeritz_sym _ c ch (sw1 i) (swapIdx_lt ch.m b0 (n + 1) i (hmD.symm ▸ hb0Lt) (by omega) hi)
      (sw1 j) (swapIdx_lt ch.m b0 (n + 1) j (hmD.symm ▸ hb0Lt) (by omega) hj)
  have hSw2 := matSig_swap sylvesterSigLaws ch.m b2' n
    (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 i) (sw1 j)) hSymSw1 (by omega) (by omega)
  have hSymSw2 : Sym (n + 2) (fun i j => chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 (sw2 i)) (sw1 (sw2 j))) :=
    fun i hi j hj =>
      hSymSw1 (sw2 i) (hmD.symm ▸ swapIdx_lt (n + 2) b2' n i (by omega) (by omega) hi)
        (sw2 j) (hmD.symm ▸ swapIdx_lt (n + 2) b2' n j (by omega) (by omega) hj)
  have hMatMatch : ∀ i, i < n + 2 → ∀ j, j < n + 2 →
      chartGoeritz ⟨x1 :: x2 :: rest⟩ c ch (sw1 (sw2 i)) (sw1 (sw2 j)) =
        A_rest i j + ((-ε) * ((if i = n + 1 then (1 : Int) else 0) - (if i = n then 1 else 0)) *
          ((if j = n + 1 then 1 else 0) - (if j = n then 1 else 0)) +
          (-(-ε)) * ((if i = n + 1 then (1 : Int) else 0) - (if i = k then 1 else 0)) *
          ((if j = n + 1 then 1 else 0) - (if j = k then 1 else 0))) := by
    intro i _ j _
    show chartGoeritzList c ch.fId (x1 :: x2 :: rest) (sw1 (sw2 i)) (sw1 (sw2 j)) = _
    rw [← chartGoeritzList_swapIdx c ch.fId b0 (n + 1) (x1 :: x2 :: rest),
        ← chartGoeritzList_swapIdx c (fun h => sw1 (ch.fId h)) b2' n (x1 :: x2 :: rest)]
    simp only [chartGoeritzList]
    have hq := hQuad (sw1 (sw2 i)) (sw1 (sw2 j))
    have hiff : ∀ u v : Nat, (u = perm v ↔ sw1 (sw2 u) = v) := fun u v => by
      dsimp only [perm, sw1, sw2]
      exact ⟨fun h => by rw [h, swapIdx_involutive, swapIdx_involutive],
             fun h => by rw [← h, swapIdx_involutive, swapIdx_involutive]⟩
    have hEqPerm : ∀ a b : Nat, (if sw1 (sw2 a) = b then (1 : Int) else 0) = if a = perm b then 1 else 0 := by
      intro a b
      dby_cases h : a = perm b
      · rw [ite_eq_left h, ite_eq_left ((hiff a b).mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hiff a b).mpr h'))]
    have hcp : ∀ (y : Crossing) (e : Int),
        crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) y).1
          (chartCrossingPair c (fun h => perm (ch.fId h)) y).2 e i j =
        crossingMatEntry (chartCrossingPair c ch.fId y).1 (chartCrossingPair c ch.fId y).2 e
          (sw1 (sw2 i)) (sw1 (sw2 j)) := by
      intro y e
      have hp1 : chartCrossingPair c (fun h => perm (ch.fId h)) y =
          (perm (chartCrossingPair c ch.fId y).1, perm (chartCrossingPair c ch.fId y).2) := by
        dsimp only [chartCrossingPair]; cases c (ccwHalfEdges y).1 <;> rfl
      rw [hp1, crossingMatEntry_as_rank1, crossingMatEntry_as_rank1, hEqPerm, hEqPerm, hEqPerm, hEqPerm]
    change crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) x1).1 _ (eta x1 c) i j +
      (crossingMatEntry (chartCrossingPair c (fun h => perm (ch.fId h)) x2).1 _ (eta x2 c) i j + A_rest i j) = _
    rw [hcp x1, hcp x2, ← Int.add_assoc, hq]
    dsimp only
    simp only [hEqPerm]
    change ε * ((if i = perm b0 then (1 : Int) else 0) - (if i = perm b1 then 1 else 0)) *
      ((if j = perm b0 then 1 else 0) - (if j = perm b1 then 1 else 0)) +
      (-ε) * ((if i = perm b0 then (1 : Int) else 0) - (if i = perm b2 then 1 else 0)) *
      ((if j = perm b0 then 1 else 0) - (if j = perm b2 then 1 else 0)) + A_rest i j = _
    rw [hPermB0, hPermB2, Int.neg_neg]
    have hComm3 : ∀ x y z : Int, (x + y) + z = z + (y + x) := fun x y z => by omega
    exact hComm3 _ _ _
  have hMuRest : muTotal ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' = muTotal ⟨rest⟩ c := by
    rw [substCrossingList_r2_eq, ← muTotal_mapLabels_back (sf2 u1 u2 o1 o2) c' rest]
    apply muTotal_congr_list
    intro y hy
    have hm : (y.a, false) ∈ allHalfEdges rest := mem_allHalfEdges_of_mem_xs hy _
      (by rcases y with ⟨a, b, d1, d2, pos⟩; cases pos <;> simp [allHalfEdges, ccwHalfEdges])
    exact hColEq (y.a, false) hm
  have hSymD' : Sym n (chartGoeritz ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch') := by
    rw [← hmD']; exact chartGoeritz_sym _ c' ch'
  unfold chartGLSig
  rw [hmD', sylvesterSigLaws.congr_mat n _ A_merged hSymD' hD'EqMerged,
      ← hSw1, ← hSw2, hmD, sylvesterSigLaws.congr_mat (n + 2) _ _ hSymSw2 hMatMatch, hElim,
      hMuRest, muTotal_cons, muTotal_cons]
  have hMuEq : ∀ a b c0 d : Int, a + b = 0 → d - c0 = d - (a + (b + c0)) := fun a b c0 d h => by omega
  exact hMuEq _ _ _ _ hMu

/-- Symmetry of `FaceReach` on any valid diagram (choice-free via `orbitReach_symm`). -/
theorem faceReach_symm (D : Diagram) (hV : D.Valid) {h₁ h₂ : HalfEdge}
    (hm₁ : h₁ ∈ allHalfEdges D.xs) (hr : FaceReach D.xs h₁ h₂) : FaceReach D.xs h₂ h₁ := by
  have hm₂ : h₂ ∈ allHalfEdges D.xs := by
    induction hr with
    | refl => exact hm₁
    | @step a b _ hs _ ih => exact ih (faceStep_mem_allHalfEdges D.xs a b hs)
  exact (orbitReach_iff_faceReach D hV hm₂).mp
    (orbitReach_symm (valid_faceFn_isBijOn D hV) hm₁ ((orbitReach_iff_faceReach D hV hm₁).mpr hr))

/-- Helper: splitting `h ∈ allHalfEdges (x1 :: x2 :: rest)` into `[x1, x2]` vs `rest`. -/
theorem mem_allHalfEdges_r2_split (x1 x2 : Crossing) (rest : List Crossing) (h : HalfEdge)
    (hm : h ∈ allHalfEdges (x1 :: x2 :: rest)) :
    h ∈ allHalfEdges [x1, x2] ∨ h ∈ allHalfEdges rest := by
  have hSplit : allHalfEdges (x1 :: x2 :: rest) = allHalfEdges [x1, x2] ++ allHalfEdges rest := by
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
  rw [hSplit] at hm
  exact List.mem_append.mp hm

theorem mem_allHalfEdges_of_rest (x1 x2 : Crossing) (rest : List Crossing) (h : HalfEdge)
    (hm : h ∈ allHalfEdges rest) : h ∈ allHalfEdges (x1 :: x2 :: rest) := by
  have hSplit : allHalfEdges (x1 :: x2 :: rest) = allHalfEdges [x1, x2] ++ allHalfEdges rest := by
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
  rw [hSplit]
  exact List.mem_append_right _ hm

theorem not_mem_rest_of_mem_x12 {x1 x2 : Crossing} {rest : List Crossing}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid) (h : HalfEdge) (hm : h ∈ allHalfEdges [x1, x2]) :
    h ∉ allHalfEdges rest := by
  have hnd := nodup_allHalfEdges_of_valid ⟨x1 :: x2 :: rest⟩ hV
  have hSplit : allHalfEdges (x1 :: x2 :: rest) = allHalfEdges [x1, x2] ++ allHalfEdges rest := by
    simp only [allHalfEdges, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append]
  rw [hSplit] at hnd
  have aux : ∀ (xs ys : List HalfEdge), NoDupList (xs ++ ys) → h ∈ xs → h ∉ ys := by
    intro xs; induction xs with
    | nil => intro _ _ hc; cases hc
    | cons a r ih =>
      intro ys ⟨hnot, hnd'⟩ hmem
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact fun hy => hnot (List.mem_append_right r hy)
      · exact ih ys hnd' hr
  exact aux _ _ hnd hm

/-- Helper: 2-gon isolation — any `OrbitReach` / `FaceReach` from `hB1` stays in `{hB1, hB2}`! -/
theorem r2_twogon_orbit {xs : List Crossing} {hB1 hB2 : HalfEdge}
    (hs1 : faceStep xs hB1 = some hB2) (hs2 : faceStep xs hB2 = some hB1) :
    ∀ {h : HalfEdge}, OrbitReach (faceFn xs) hB1 h → h = hB1 ∨ h = hB2 := by
  have hf1 : faceFn xs hB1 = hB2 := by unfold faceFn; rw [hs1]; rfl
  have hf2 : faceFn xs hB2 = hB1 := by unfold faceFn; rw [hs2]; rfl
  intro h ⟨k, hk⟩
  have aux : ∀ m, iter (faceFn xs) m hB1 = hB1 ∨ iter (faceFn xs) m hB1 = hB2 := by
    intro m; induction m with
    | zero => exact Or.inl rfl
    | succ m' ih =>
      rw [iter_succ_right]
      rcases ih with h1 | h2
      · rw [h1, hf1]; exact Or.inr rfl
      · rw [h2, hf2]; exact Or.inl rfl
  rw [← hk]; exact aux k

/-- **Case A Cycle-Count Core (`o2 ≠ u1`):**
    Proves that `fA := swapOut gA a₀ b₀` is the exact induced first-return map of `faceFn D.xs`
    on `A = allHalfEdges rest`, and derives BOTH `¬ OrbitReach fA a₀ b₀` (forward: `b1 ≠ b2`)
    AND `OrbitReach gA a₀ b₀` (backward: co-faciality in `D'`)! -/
theorem r2_caseA_cycle_core {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 ≠ u1)
    (pat : R2Pat)
    (hExh : ∀ h ∈ allHalfEdges [x1, x2],
      let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO)
    (hB1Mem : (r2PatTuple eu eo u1 u2 o1 o2 pat).1 ∈ allHalfEdges (x1 :: x2 :: rest))
    (hsB1 : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.1)
    (hsB2 : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).1)
    (hsA : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.1)
    (hsB : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.1)
    (hsPU : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.1)
    (hsOU : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.1)
    (hsPO : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.1)
    (hsOO : faceStep (x1 :: x2 :: rest) (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.1 =
      some (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.2) :
    let (_hB1, _hB2, hOppU, hOppO, a₀, hEa, b₀, hEb, pU, qU, pO, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
    let A := allHalfEdges rest
    let fD := faceFn (x1 :: x2 :: rest)
    let gA := gAOf rest u1 u2 o1 o2
    let fA := swapOut gA a₀ b₀
    a₀ ∈ A ∧ b₀ ∈ A ∧ pU ∈ A ∧ pO ∈ A ∧ a₀ ≠ b₀ ∧
    hEa ∉ A ∧ hEb ∉ A ∧ hOppU ∉ A ∧ hOppO ∉ A ∧ qU ∉ A ∧ qO ∉ A ∧
    IsBijOn fA A ∧
    (∀ h₁ ∈ A, ∀ h₂ ∈ A, OrbitReach fD h₁ h₂ ↔ OrbitReach fA h₁ h₂) ∧
    ¬ OrbitReach fA a₀ b₀ ∧ OrbitReach gA a₀ b₀ ∧
    (∀ y, OrbitReach gA a₀ y ↔ OrbitReach fA a₀ y ∨ OrbitReach fA b₀ y) ∧
    (∀ x ∈ A, ¬ OrbitReach fA a₀ x → ¬ OrbitReach fA b₀ x → ∀ y, OrbitReach fA x y ↔ OrbitReach gA x y) ∧
    (∀ h ∈ A, h ≠ a₀ → h ≠ b₀ → gA h = fA h) ∧
    phi2 u1 u2 o1 o2 a₀ = phi2 u1 u2 o1 o2 hEb ∧
    phi2 u1 u2 o1 o2 b₀ = phi2 u1 u2 o1 o2 hEa ∧
    phi2 u1 u2 o1 o2 pU = phi2 u1 u2 o1 o2 qU ∧
    phi2 u1 u2 o1 o2 pO = phi2 u1 u2 o1 o2 qO := by
  have ⟨⟨hu1o1, hu1eu, hu1eo, ho1eu, ho1eo, heueo⟩,
        ⟨hu2o2, hu2eu, hu2eo, ho2eu, ho2eo⟩,
        ⟨hu1NI, ho1NI, heuNI, heoNI⟩,
        ⟨hu2NO, ho2NO, heuNO, heoNO⟩⟩ := r2_arc_disjointness hV hBig
  have ⟨hBijGA, hCycGA, _, _, hNonPort, hCaseA_gA, _⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  rcases hCaseA_gA ho2u1 with ⟨hu1TA, hu2FA, ho1TA, ho2FA, hgU1T, hgU2F, hgO1T, hgO2F⟩
  have hsfU2 : sf2 u1 u2 o1 o2 u2 = u1 := by
    unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_false_of_ne (fun h => ho2u1 h.symm),
      Bool.false_eq_true, ite_false]
  have hsfO2 : sf2 u1 u2 o1 o2 o2 = o1 := by
    unfold sf2; rw [nat_beq_false_of_ne hu2o2.symm]; simp only [Bool.false_eq_true, ite_false,
      nat_beq_refl_pure, ite_true]
  have hsfU1 : sf2 u1 u2 o1 o2 u1 = u1 := by
    unfold sf2; rw [nat_beq_false_of_ne huNe]; simp only [Bool.false_eq_true, ite_false,
      nat_beq_false_of_ne (fun h => ho2u1 h.symm)]
  have hsfO1 : sf2 u1 u2 o1 o2 o1 = o1 := by
    unfold sf2; rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false,
      nat_beq_false_of_ne hoNe]
  have hNotA_in : ∀ e, e ∉ inArcs rest → (e, false) ∉ allHalfEdges rest := fun e hn hm =>
    hn ((mem_allHalfEdges_false_iff rest e).mp hm)
  have hNotA_out : ∀ e, e ∉ outArcs rest → (e, true) ∉ allHalfEdges rest := fun e hn hm =>
    hn ((mem_allHalfEdges_true_iff rest e).mp hm)
  have hNotA_u1F : (u1, false) ∉ allHalfEdges rest := hNotA_in u1 hu1NI
  have hNotA_o1F : (o1, false) ∉ allHalfEdges rest := hNotA_in o1 ho1NI
  have hNotA_euF : (eu, false) ∉ allHalfEdges rest := hNotA_in eu heuNI
  have hNotA_eoF : (eo, false) ∉ allHalfEdges rest := hNotA_in eo heoNI
  have hNotA_u2T : (u2, true) ∉ allHalfEdges rest := hNotA_out u2 hu2NO
  have hNotA_o2T : (o2, true) ∉ allHalfEdges rest := hNotA_out o2 ho2NO
  have hNotA_euT : (eu, true) ∉ allHalfEdges rest := hNotA_out eu heuNO
  have hNotA_eoT : (eo, true) ∉ allHalfEdges rest := hNotA_out eo heoNO
  let A := allHalfEdges rest
  let fD := faceFn (x1 :: x2 :: rest)
  let gA := gAOf rest u1 u2 o1 o2
  have hPatFacts :
      let (hB1, hB2, hOppU, hOppO, a₀, hEa, b₀, hEb, pU, qU, pO, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      a₀ ∈ A ∧ b₀ ∈ A ∧ pU ∈ A ∧ pO ∈ A ∧ a₀ ≠ b₀ ∧
      hB1 ∉ A ∧ hB2 ∉ A ∧ hEa ∉ A ∧ hEb ∉ A ∧ hOppU ∉ A ∧ hOppO ∉ A ∧ qU ∉ A ∧ qO ∉ A ∧
      gA a₀ = fD hEb ∧ gA b₀ = fD hEa ∧ gA pU = fD qU ∧ gA pO = fD qO ∧
      (∀ h ∈ A, h ≠ a₀ → h ≠ b₀ → h ≠ pU → h ≠ pO → (h.1, !h.2) ∈ A) ∧
      pU ≠ a₀ ∧ pU ≠ b₀ ∧ pO ≠ a₀ ∧ pO ≠ b₀ ∧
      phi2 u1 u2 o1 o2 a₀ = phi2 u1 u2 o1 o2 hEb ∧
      phi2 u1 u2 o1 o2 b₀ = phi2 u1 u2 o1 o2 hEa ∧
      phi2 u1 u2 o1 o2 pU = phi2 u1 u2 o1 o2 qU ∧
      phi2 u1 u2 o1 o2 pO = phi2 u1 u2 o1 o2 qO := by
    have hNonPort4 : ∀ h ∈ A, h ≠ (u1, true) → h ≠ (u2, false) → h ≠ (o1, true) → h ≠ (o2, false) →
        (h.1, !h.2) ∈ A := by
      intro h hh h1 h2 h3 h4
      have hoppD := valid_opp_mem_allHalfEdges ⟨x1 :: x2 :: rest⟩ hV h (mem_allHalfEdges_of_rest x1 x2 rest h hh)
      rcases mem_allHalfEdges_r2_split x1 x2 rest _ hoppD with hx | hr
      · exfalso
        have hEqOpp : ∀ u : HalfEdge, (h.1, !h.2) = u → h = (u.1, !u.2) := by
          intro u hu; rcases h with ⟨e, fl⟩; rcases u with ⟨e', fl'⟩
          simp only [Prod.mk.injEq] at hu ⊢; exact ⟨hu.1, by cases fl <;> cases fl' <;> simp_all⟩
        have hNotEu : h.1 ≠ eu := fun he => by
          rcases h with ⟨e, fl⟩; dsimp only at he; subst he
          cases fl; exact hNotA_euF hh; exact hNotA_euT hh
        have hNotEo : h.1 ≠ eo := fun he => by
          rcases h with ⟨e, fl⟩; dsimp only at he; subst he
          cases fl; exact hNotA_eoF hh; exact hNotA_eoT hh
        have hE := hExh _ hx
        cases pat <;> simp only [r2PatTuple] at hE <;>
          rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
          have hh' := hEqOpp _ hq <;>
          first | exact hNotEu (congrArg Prod.fst hh') | exact hNotEo (congrArg Prod.fst hh')
                | exact h1 hh' | exact h2 hh' | exact h3 hh' | exact h4 hh'
      · exact hr
    cases pat <;> simp only [r2PatTuple]
    · refine ⟨hu1TA, ho2FA, ho1TA, hu2FA, (by intro h; cases h),
        hNotA_euF, hNotA_eoT, hNotA_o1F, hNotA_u2T, hNotA_euT, hNotA_eoF, hNotA_o2T, hNotA_u1F,
        hgU1T, hgO2F, hgO1T, hgU2F,
        (fun h hh h1 h2 h3 h4 => hNonPort4 h hh h1 h4 h3 h2),
        (fun h => hu1o1 (Prod.mk.inj h).1.symm), (by intro h; cases h),
        (by intro h; cases h), (fun h => hu2o2 (Prod.mk.inj h).1),
        by unfold phi2 mapHE; dsimp only; rw [hsfU1, hsfU2],
        by unfold phi2 mapHE; dsimp only; rw [hsfO2, hsfO1],
        by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfO2],
        by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfU1]⟩
    · refine ⟨ho1TA, hu2FA, ho2FA, hu1TA, (by intro h; cases h),
        hNotA_euT, hNotA_eoF, hNotA_u1F, hNotA_o2T, hNotA_euF, hNotA_eoT, hNotA_o1F, hNotA_u2T,
        hgO1T, hgU2F, hgO2F, hgU1T,
        (fun h hh h1 h2 h3 h4 => hNonPort4 h hh h4 h2 h1 h3),
        (by intro h; cases h), (fun h => hu2o2 (Prod.mk.inj h).1.symm),
        (fun h => hu1o1 (Prod.mk.inj h).1), (by intro h; cases h),
        by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfO2],
        by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfU1],
        by unfold phi2 mapHE; dsimp only; rw [hsfO2, hsfO1],
        by unfold phi2 mapHE; dsimp only; rw [hsfU1, hsfU2]⟩
    · refine ⟨hu2FA, ho2FA, ho1TA, hu1TA, (fun h => hu2o2 (Prod.mk.inj h).1),
        hNotA_euT, hNotA_eoT, hNotA_o1F, hNotA_u1F, hNotA_euF, hNotA_eoF, hNotA_o2T, hNotA_u2T,
        hgU2F, hgO2F, hgO1T, hgU1T,
        (fun h hh h1 h2 h3 h4 => hNonPort4 h hh h4 h1 h3 h2),
        (by intro h; cases h), (by intro h; cases h),
        (by intro h; cases h), (by intro h; cases h),
        by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfU1],
        by unfold phi2 mapHE; dsimp only; rw [hsfO2, hsfO1],
        by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfO2],
        by unfold phi2 mapHE; dsimp only; rw [hsfU1, hsfU2]⟩
    · refine ⟨ho1TA, hu1TA, ho2FA, hu2FA, (fun h => hu1o1 (Prod.mk.inj h).1.symm),
        hNotA_euF, hNotA_eoF, hNotA_u2T, hNotA_o2T, hNotA_euT, hNotA_eoT, hNotA_o1F, hNotA_u1F,
        hgO1T, hgU1T, hgO2F, hgU2F,
        (fun h hh h1 h2 h3 h4 => hNonPort4 h hh h2 h4 h1 h3),
        (by intro h; cases h), (by intro h; cases h),
        (by intro h; cases h), (by intro h; cases h),
        by unfold phi2 mapHE; dsimp only; rw [hsfO1, hsfO2],
        by unfold phi2 mapHE; dsimp only; rw [hsfU1, hsfU2],
        by unfold phi2 mapHE; dsimp only; rw [hsfO2, hsfO1],
        by unfold phi2 mapHE; dsimp only; rw [hsfU2, hsfU1]⟩
  dsimp only at hPatFacts hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO ⊢
  let hB1 := (r2PatTuple eu eo u1 u2 o1 o2 pat).1
  let hB2 := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.1
  let hOppU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.1
  let hOppO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.1
  let a₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.1
  let hEa := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.1
  let b₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.1
  let hEb := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.1
  let pU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.1
  let qU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.1
  let pO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.1
  let qO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.2
  let fA := swapOut gA a₀ b₀
  rcases hPatFacts with ⟨ha0A, hb0A, hpUA, hpOA, habNe,
    hB1NA, hB2NA, hEaNA, hEbNA, hOUNA, hOONA, hQUNA, hQONA,
    hgA0, hgB0, hgPU, hgPO, hNonPortPat, hpUa, hpUb, hpOa, hpOb,
    hPhiA, hPhiB, hPhiPU, hPhiPO⟩
  have hfD_step : ∀ u v, faceStep (x1 :: x2 :: rest) u = some v → fD u = v := fun u v hs => by
    unfold fD faceFn; rw [hs]; rfl
  have hfA_eq : ∀ h, h ≠ a₀ → h ≠ b₀ → fA h = gA h := fun h h1 h2 => by
    unfold fA swapOut
    have hb1 : (h == a₀) = false := by cases q : (h == a₀); rfl; exact False.elim (h1 (he_eq_of_beq q))
    have hb2 : (h == b₀) = false := by cases q : (h == b₀); rfl; exact False.elim (h2 (he_eq_of_beq q))
    rw [hb1, hb2]; rfl
  have hfA_a0 : fA a₀ = gA b₀ := by unfold fA swapOut; rw [he_beq_refl]; rfl
  have hfA_b0 : fA b₀ = gA a₀ := by
    unfold fA swapOut
    have h1 : (b₀ == a₀) = false := by cases q : (b₀ == a₀); rfl; exact False.elim (habNe (he_eq_of_beq q).symm)
    rw [h1, he_beq_refl]; rfl
  have hFiltEq : (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h) = A :=
    filter_allHalfEdges_r2_rest hV
  have hBijD := valid_faceFn_isBijOn ⟨x1 :: x2 :: rest⟩ hV
  have hRet : ∀ x ∈ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h),
      ∃ k, 1 ≤ k ∧ iter fD k x = fA x ∧ fA x ∈ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h) ∧
      ∀ j, 1 ≤ j → j < k → iter fD j x ∉ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h) := by
    rw [hFiltEq]
    intro x hx
    dby_cases hxa : x = a₀
    · rw [hxa]
      refine ⟨2, by omega, ?_, hfA_a0.symm ▸ hBijGA.2.1 b₀ hb0A, fun j hj1 hjl => ?_⟩
      · change fD (fD a₀) = fA a₀; rw [hfD_step _ _ hsA, hfA_a0, hgB0]
      · have hjEq : j = 1 := by omega
        subst hjEq; change fD a₀ ∉ A; rw [hfD_step _ _ hsA]; exact hEaNA
    · dby_cases hxb : x = b₀
      · rw [hxb]
        refine ⟨2, by omega, ?_, hfA_b0.symm ▸ hBijGA.2.1 a₀ ha0A, fun j hj1 hjl => ?_⟩
        · change fD (fD b₀) = fA b₀; rw [hfD_step _ _ hsB, hfA_b0, hgA0]
        · have hjEq : j = 1 := by omega
          subst hjEq; change fD b₀ ∉ A; rw [hfD_step _ _ hsB]; exact hEbNA
      · dby_cases hxpu : x = pU
        · rw [hxpu]
          refine ⟨3, by omega, ?_, (hfA_eq pU hpUa hpUb).symm ▸ hBijGA.2.1 pU hpUA, fun j hj1 hjl => ?_⟩
          · change fD (fD (fD pU)) = fA pU; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfA_eq pU hpUa hpUb, hgPU]
          · dby_cases hj1' : j = 1
            · subst hj1'; change fD pU ∉ A; rw [hfD_step _ _ hsPU]; exact hOUNA
            · have hj2 : j = 2 := by omega
              subst hj2; change fD (fD pU) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU]; exact hQUNA
        · dby_cases hxpo : x = pO
          · rw [hxpo]
            refine ⟨3, by omega, ?_, (hfA_eq pO hpOa hpOb).symm ▸ hBijGA.2.1 pO hpOA, fun j hj1 hjl => ?_⟩
            · change fD (fD (fD pO)) = fA pO; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfA_eq pO hpOa hpOb, hgPO]
            · dby_cases hj1' : j = 1
              · subst hj1'; change fD pO ∉ A; rw [hfD_step _ _ hsPO]; exact hOONA
              · have hj2 : j = 2 := by omega
                subst hj2; change fD (fD pO) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO]; exact hQONA
          · have hopp := hNonPortPat x hx hxa hxb hxpu hxpo
            have ⟨hgx, hfxA⟩ := hNonPort x hx hopp
            refine ⟨1, by omega, ?_, ?_, fun j hj1 hjl => False.elim (by omega)⟩
            · change fD x = fA x; rw [hfA_eq x hxa hxb]; exact hgx.symm
            · rw [hfA_eq x hxa hxb]; change gAOf rest u1 u2 o1 o2 x ∈ A; rw [hgx]; exact hfxA
  have ⟨hBijFA_f, hOrbEq_f⟩ := inducedReturn_spec (fun h => A.contains h) hBijD hRet
  have hBijFA : IsBijOn fA A := hFiltEq ▸ hBijFA_f
  have hOrbEq : ∀ h₁ ∈ A, ∀ h₂ ∈ A, OrbitReach fD h₁ h₂ ↔ OrbitReach fA h₁ h₂ := by
    rw [hFiltEq] at hOrbEq_f; exact hOrbEq_f
  have hInd1 := cycCount_induce_1 (fun h => A.contains h) hBijD hBijFA_f hB1Mem
    (fun a ha hr => by
      rw [hFiltEq] at ha
      rcases r2_twogon_orbit hsB1 hsB2 hr with rfl | rfl
      · exact hB1NA ha
      · exact hB2NA ha)
    (fun x hx hNotB => by
      rw [hFiltEq]
      rcases mem_allHalfEdges_r2_split x1 x2 rest x hx with hx12 | hxA
      · rcases hExh x hx12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hNotB (orbitReach_refl fD _))
        · exact False.elim (hNotB ⟨1, hfD_step _ _ hsB1⟩)
        · exact ⟨pU, hpUA, ⟨1, hfD_step _ _ hsPU⟩⟩
        · exact ⟨pO, hpOA, ⟨1, hfD_step _ _ hsPO⟩⟩
        · exact ⟨a₀, ha0A, ⟨1, hfD_step _ _ hsA⟩⟩
        · exact ⟨b₀, hb0A, ⟨1, hfD_step _ _ hsB⟩⟩
        · exact ⟨pU, hpUA, ⟨2, by change fD (fD pU) = qU; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU]⟩⟩
        · exact ⟨pO, hpOA, ⟨2, by change fD (fD pO) = qO; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO]⟩⟩
      · exact ⟨x, hxA, orbitReach_refl fD x⟩)
    hOrbEq_f
  rw [hFiltEq] at hInd1
  have hDrop := r2_faceCount_drop hV hV' hBig huNe hu2o1
  rw [faceCount_eq_cycCount ⟨x1 :: x2 :: rest⟩ hV, hInd1, ← hCycGA] at hDrop
  change 1 + cycCount fA A = cycCount gA A + 2 at hDrop
  have hSwapBack : cycCount (swapOut fA a₀ b₀) A = cycCount gA A :=
    cycCount_congr_on (swapOut_isBijOn hBijFA ha0A hb0A) (fun x _ => swapOut_involutive gA a₀ b₀ x)
  have hCycDrop : cycCount (swapOut fA a₀ b₀) A + 1 = cycCount fA A := by rw [hSwapBack]; omega
  have ⟨hNotFA, hInGA_sw⟩ := swapOut_of_cycCount_drop hBijFA ha0A hb0A habNe hCycDrop
  have hSwEqGA : ∀ x, swapOut fA a₀ b₀ x = gA x := fun x => swapOut_involutive gA a₀ b₀ x
  have hOrbSwEq : ∀ u v, OrbitReach (swapOut fA a₀ b₀) u v ↔ OrbitReach gA u v := by
    have hIterEq : ∀ k u, iter (swapOut fA a₀ b₀) k u = iter gA k u := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k' ih => intro u; change iter (swapOut fA a₀ b₀) k' (swapOut fA a₀ b₀ u) = iter gA k' (gA u); rw [hSwEqGA, ih]
    intro u v; exact ⟨fun ⟨k, hk⟩ => ⟨k, (hIterEq k u).symm.trans hk⟩, fun ⟨k, hk⟩ => ⟨k, (hIterEq k u).trans hk⟩⟩
  have ⟨hOrbs1, hOrbs2⟩ := swapOut_diff_orbits hBijFA ha0A hb0A hNotFA
  refine ⟨ha0A, hb0A, hpUA, hpOA, habNe, hEaNA, hEbNA, hOUNA, hOONA, hQUNA, hQONA,
    hBijFA, hOrbEq, hNotFA, (hOrbSwEq a₀ b₀).mp hInGA_sw,
    fun y => (hOrbSwEq a₀ y).symm.trans (hOrbs1 y),
    fun x hx hna hnb y => (hOrbs2 x hx hna hnb y).trans (hOrbSwEq x y),
    fun h _ h1 h2 => (hfA_eq h h1 h2).symm,
    hPhiA, hPhiB, hPhiPU, hPhiPO⟩

/-- Universal step projection for any `x` whose opposite `(x.1, !x.2)` lies in `allHalfEdges rest`:
    `faceStep D.xs x = some y` implies `y ∈ allHalfEdges rest` and `faceStep D'.xs (phi2 x) = some (phi2 y)`! -/
theorem r2_step_rest_to_D' {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    {x y : HalfEdge} (hOppRest : (x.1, !x.2) ∈ allHalfEdges rest)
    (hs : faceStep (x1 :: x2 :: rest) x = some y) :
    y ∈ allHalfEdges rest ∧
    faceStep (substCrossingList o2 o1 (substCrossingList u2 u1 rest)) (phi2 u1 u2 o1 o2 x) =
      some (phi2 u1 u2 o1 o2 y) := by
  unfold faceStep at hs ⊢
  rw [cwNextInList_r2_rest_eq hV (x.1, !x.2) hOppRest] at hs
  have hyRest : y ∈ allHalfEdges rest := faceStep_mem_allHalfEdges rest x y (by unfold faceStep; exact hs)
  refine ⟨hyRest, ?_⟩
  rw [substCrossingList_r2_eq]
  change cwNextInList (rest.map (Crossing.mapLabels (sf2 u1 u2 o1 o2)))
    (mapHE (sf2 u1 u2 o1 o2) (x.1, !x.2)) = some (phi2 u1 u2 o1 o2 y)
  rw [cwNextInList_mapLabels_of_inj (sf2 u1 u2 o1 o2) rest (x.1, !x.2)
    (fun w hw hEq => phi2_inj_on_rest hV hBig w hw _ hOppRest hEq), hs]
  rfl

/-- Helper: `he == u = false` from `he ≠ u` (zero-Choice via `he_eq_of_beq`). -/
theorem he_beq_false_of_ne {a b : HalfEdge} (h : a ≠ b) : (a == b) = false := by
  cases q : (a == b)
  · rfl
  · exact False.elim (h (he_eq_of_beq q))

/-- **Case A Forward (`o2 ≠ u1`):** Full constructive transport `(c, ch) ↦ (c', ch')`. -/
theorem r2_caseA_forward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 ≠ u1)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
      ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ∧
      chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
        chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch := by
  let D : Diagram := ⟨x1 :: x2 :: rest⟩
  let D' : Diagram := ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩
  let A := allHalfEdges rest
  let fD := faceFn D.xs
  let gA := gAOf rest u1 u2 o1 o2
  rcases r2_extract_local_data hV hBig with
    ⟨pat, hExh, hB1Mem, hB2Mem, hsB1, hsB2, hsA, hsB, hsPU, hsOU, hsPO, hsOO, hColSpec⟩
  have hCore := r2_caseA_cycle_core hV hV' hBig huNe hoNe hu2o1 ho2u1 pat
    hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO
  let hB1 := (r2PatTuple eu eo u1 u2 o1 o2 pat).1
  let hB2 := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.1
  let hOppU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.1
  let hOppO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.1
  let a₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.1
  let hEa := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.1
  let b₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.1
  let hEb := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.1
  let pU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.1
  let qU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.1
  let pO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.1
  let qO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.2
  have hExh : ∀ h ∈ allHalfEdges [x1, x2],
      h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO := hExh
  have hsB1 : faceStep D.xs hB1 = some hB2 := hsB1
  have hsB2 : faceStep D.xs hB2 = some hB1 := hsB2
  have hsA : faceStep D.xs a₀ = some hEa := hsA
  have hsB : faceStep D.xs b₀ = some hEb := hsB
  have hsPU : faceStep D.xs pU = some hOppU := hsPU
  have hsOU : faceStep D.xs hOppU = some qU := hsOU
  have hsPO : faceStep D.xs pO = some hOppO := hsPO
  have hsOO : faceStep D.xs hOppO = some qO := hsOO
  let fA := swapOut gA a₀ b₀
  rcases hCore with ⟨ha0A, hb0A, hpUA, hpOA, habNe, hEaNA, hEbNA, hOUNA, hOONA, hQUNA, hQONA,
    hBijFA, hOrbEq, hNotFA, hInGA, hOrbsMerge, hOrbsOther, hGAeqFA,
    hPhiA, hPhiB, hPhiPU, hPhiPO⟩
  have habNe : a₀ ≠ b₀ := habNe
  have ha0A : a₀ ∈ A := ha0A
  have hb0A : b₀ ∈ A := hb0A
  have hpUA : pU ∈ A := hpUA
  have hpOA : pO ∈ A := hpOA
  have hEaNA : hEa ∉ A := hEaNA
  have hEbNA : hEb ∉ A := hEbNA
  have hPhiA : phi2 u1 u2 o1 o2 a₀ = phi2 u1 u2 o1 o2 hEb := hPhiA
  have hPhiB : phi2 u1 u2 o1 o2 b₀ = phi2 u1 u2 o1 o2 hEa := hPhiB
  have hPhiPU : phi2 u1 u2 o1 o2 pU = phi2 u1 u2 o1 o2 qU := hPhiPU
  have hPhiPO : phi2 u1 u2 o1 o2 pO = phi2 u1 u2 o1 o2 qO := hPhiPO
  have ⟨hBijGA, _, hConjGA, hOrbGA, _, hGA_A, _⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  rcases hColSpec c ch hVal with ⟨he2, he1pm, hmu, hcB2, hcEa, hcEb, hcOU, hcOO, hcqU, hcqO, hBlackQuad⟩
  have hcA0 : c a₀ = c hB1 := (hVal.1 a₀ (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A) hEa hsA).symm.trans hcEa
  have hcB0 : c b₀ = c hB1 := (hVal.1 b₀ (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A) hEb hsB).symm.trans hcEb
  have hcPU : c pU = !(c hB1) := (hVal.1 pU (mem_allHalfEdges_of_rest x1 x2 rest pU hpUA) hOppU hsPU).symm.trans hcOU
  have hcPO : c pO = !(c hB1) := (hVal.1 pO (mem_allHalfEdges_of_rest x1 x2 rest pO hpOA) hOppO hsPO).symm.trans hcOO
  let c' : HalfEdge → Bool := fun u => c (inv2 u1 u2 o1 o2 u)
  have hColEqRest : ∀ h ∈ A, c' (phi2 u1 u2 o1 o2 h) = c h := fun h hh => by
    dsimp only [c']; rw [inv2_phi2_rest hV hBig h hh]
  have hColGA : ∀ h ∈ A, c (gA h) = c h := by
    intro h hh
    dby_cases h1 : h = a₀
    · rw [h1]
      have hgb : gA a₀ = fA b₀ := by
        have := swapOut_involutive gA a₀ b₀ b₀
        unfold fA swapOut; rw [he_beq_false_of_ne habNe.symm, he_beq_refl]; rfl
      rw [hgb]
      have hrf : FaceReach D.xs b₀ (fA b₀) :=
        (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A)).mp
          ((hOrbEq b₀ hb0A (fA b₀) (hBijFA.2.1 b₀ hb0A)).mpr ⟨1, rfl⟩)
      exact (coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A) hrf).trans
        (hcB0.trans hcA0.symm)
    · dby_cases h2 : h = b₀
      · rw [h2]
        have hga : gA b₀ = fA a₀ := by unfold fA swapOut; rw [he_beq_refl]; rfl
        rw [hga]
        have hrf : FaceReach D.xs a₀ (fA a₀) :=
          (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A)).mp
            ((hOrbEq a₀ ha0A (fA a₀) (hBijFA.2.1 a₀ ha0A)).mpr ⟨1, rfl⟩)
        exact (coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A) hrf).trans
          (hcA0.trans hcB0.symm)
      · have hEqF : gA h = fA h := hGAeqFA h hh h1 h2
        rw [hEqF]
        have hrf : FaceReach D.xs h (fA h) :=
          (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest h hh)).mp
            ((hOrbEq h hh (fA h) (hBijFA.2.1 h hh)).mpr ⟨1, rfl⟩)
        exact coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest h hh) hrf
  have hVal' : ColoringValid D' c' := by
    refine ⟨?_, ?_⟩
    · intro u hmu v hsv
      have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
      have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
      have hvEq : v = phi2 u1 u2 o1 o2 (gA (inv2 u1 u2 o1 o2 u)) := by
        rw [← hfg, ← hPhiU, ← hConjGA _ huRest, hPhiU]
      rw [hvEq, hColEqRest _ (hBijGA.2.1 _ huRest)]
      exact hColGA _ huRest
    · intro e he
      have ⟨⟨hu1o1, _⟩, _, ⟨hu1NI, ho1NI, _⟩, _⟩ := r2_arc_disjointness hV hBig
      have hU_opp : c (u1, true) = !(c (u2, false)) := by
        have h1 : c a₀ = c hB1 := hcA0
        have h2 : c b₀ = c hB1 := hcB0
        have h3 : c pO = !(c hB1) := hcPO
        dsimp only [a₀, b₀, pO, hB1] at h1 h2 h3
        cases pat <;> dsimp only [r2PatTuple] at h1 h2 h3
        · rw [h1, h3]; cases c (eu, false) <;> rfl
        · rw [h3, h2]
        · rw [h3, h1]
        · rw [h2, h3]; cases c (eu, false) <;> rfl
      have hO_opp : c (o1, true) = !(c (o2, false)) := by
        have h1 : c a₀ = c hB1 := hcA0
        have h2 : c b₀ = c hB1 := hcB0
        have h3 : c pU = !(c hB1) := hcPU
        dsimp only [a₀, b₀, pU, hB1] at h1 h2 h3
        cases pat <;> dsimp only [r2PatTuple] at h1 h2 h3
        · rw [h3, h2]
        · rw [h1, h3]; cases c (eu, true) <;> rfl
        · rw [h3, h2]
        · rw [h1, h3]; cases c (eu, false) <;> rfl
      unfold c' inv2; dsimp only [ite_true, Bool.false_eq_true, ite_false]
      rw [nat_beq_false_of_ne ho2u1]; simp only [Bool.false_eq_true, ite_false]
      dby_cases heu1 : e = u1
      · rw [heu1, nat_beq_refl_pure]; simp only [ite_true]; exact hU_opp
      · rw [nat_beq_false_of_ne heu1]; simp only [Bool.false_eq_true, ite_false]
        dby_cases heo1 : e = o1
        · rw [heo1, nat_beq_refl_pure]; simp only [ite_true]; exact hO_opp
        · rw [nat_beq_false_of_ne heo1]; simp only [Bool.false_eq_true, ite_false]
          have hmemF : (e, false) ∈ allHalfEdges D'.xs := (mem_allHalfEdges_false_iff D'.xs e).mpr he
          have hinv := (inv2_mem_and_phi2 hV hBig (e, false) hmemF).1
          have hinvEq : inv2 u1 u2 o1 o2 (e, false) = (e, false) := by
            unfold inv2; dsimp only [Bool.false_eq_true, ite_false]
            rw [nat_beq_false_of_ne ho2u1, nat_beq_false_of_ne heu1, nat_beq_false_of_ne heo1]; rfl
          rw [hinvEq] at hinv
          have heInD : e ∈ inArcs D.xs := (mem_allHalfEdges_false_iff D.xs e).mp (mem_allHalfEdges_of_rest x1 x2 rest _ hinv)
          exact hVal.2 e heInD
  have hNotB0 : ∀ h ∈ allHalfEdges D.xs, h ≠ hB1 → h ≠ hB2 → c h = true → c hB1 = true → ch.fId h ≠ ch.fId hB1 := by
    intro h hm hne1 hne2 hch hcB hfid
    have hr := ch.distinct_faces hB1 hB1Mem h hm hcB hch hfid.symm
    rcases r2_twogon_orbit hsB1 hsB2 ((orbitReach_iff_faceReach D hV hB1Mem).mpr hr) with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl
  cases hcB1 : c hB1
  ·
    let ch' : BlackChart D' c' := {
      m := ch.m
      fId := fun u => ch.fId (inv2 u1 u2 o1 o2 u)
      lt := fun u hmu hcu => ch.lt _ (mem_allHalfEdges_of_rest x1 x2 rest _ (inv2_mem_and_phi2 hV hBig u hmu).1) hcu
      step_eq := fun u hmu v hsv hcu => by
        have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
        have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
        have hvInv : inv2 u1 u2 o1 o2 v = gA (inv2 u1 u2 o1 o2 u) := by
          unfold gA gAOf; rw [hPhiU]; exact congrArg (inv2 u1 u2 o1 o2) hfg.symm
        rw [hvInv]
        have hneA : inv2 u1 u2 o1 o2 u ≠ a₀ := fun h => by
          have hc : c a₀ = true := h ▸ hcu; rw [hcA0, hcB1] at hc; cases hc
        have hneB : inv2 u1 u2 o1 o2 u ≠ b₀ := fun h => by
          have hc : c b₀ = true := h ▸ hcu; rw [hcB0, hcB1] at hc; cases hc
        have hEqF : gA (inv2 u1 u2 o1 o2 u) = fA (inv2 u1 u2 o1 o2 u) := hGAeqFA _ huRest hneA hneB
        rw [hEqF]
        have hrf : FaceReach D.xs (inv2 u1 u2 o1 o2 u) (fA (inv2 u1 u2 o1 o2 u)) :=
          (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ huRest)).mp
            ((hOrbEq _ huRest _ (hBijFA.2.1 _ huRest)).mpr ⟨1, rfl⟩)
        exact blackChart_faceReach hVal ch (mem_allHalfEdges_of_rest x1 x2 rest _ huRest) hcu hrf
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hcu₁ hcu₂ hfid => by
        have ⟨h1A, hPhi1⟩ := inv2_mem_and_phi2 hV hBig u₁ hm₁
        have ⟨h2A, hPhi2⟩ := inv2_mem_and_phi2 hV hBig u₂ hm₂
        have hrD := ch.distinct_faces _ (mem_allHalfEdges_of_rest x1 x2 rest _ h1A) _
          (mem_allHalfEdges_of_rest x1 x2 rest _ h2A) hcu₁ hcu₂ hfid
        have hrFA := (hOrbEq _ h1A _ h2A).mp ((orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ h1A)).mpr hrD)
        have hna : ¬ OrbitReach fA a₀ (inv2 u1 u2 o1 o2 u₁) := fun hr => by
          have hrf := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A)).mp
            ((hOrbEq a₀ ha0A _ h1A).mpr hr)
          have hcol := coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A) hrf
          dsimp only [c'] at hcu₁; rw [hcu₁, hcA0, hcB1] at hcol; cases hcol
        have hnb : ¬ OrbitReach fA b₀ (inv2 u1 u2 o1 o2 u₁) := fun hr => by
          have hrf := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A)).mp
            ((hOrbEq b₀ hb0A _ h1A).mpr hr)
          have hcol := coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A) hrf
          dsimp only [c'] at hcu₁; rw [hcu₁, hcB0, hcB1] at hcol; cases hcol
        have hrGA := (hOrbsOther _ h1A hna hnb _).mp hrFA
        rw [← hPhi1, ← hPhi2]
        exact (hOrbGA _ h1A _ h2A).mp hrGA
    }
    refine ⟨c', ch', hVal', r2_white_glSig_from_rest hV hBig c ch hVal c' ch' rfl hColEqRest
      (fun h hh _ => by dsimp only [ch']; rw [inv2_phi2_rest hV hBig h hh]) ?_⟩
    intro xB1 xB2 hx1 hx2 hxs1 _
    have hEU_only : xB1 = hB1 ∨ xB1 = hOppU := by
      have hB1Fst : hB1.1 = eu := by dsimp only [hB1]; cases pat <;> rfl
      have hOUFst : hOppU = (eu, !hB1.2) := by dsimp only [hB1, hOppU]; cases pat <;> rfl
      rcases xB1 with ⟨e, fl⟩; dsimp only at hx1; subst hx1
      rw [hOUFst]; rcases hB1 with ⟨e1, fl1⟩; dsimp only at hB1Fst; subst hB1Fst
      cases fl <;> cases fl1 <;> simp
    rcases hEU_only with rfl | rfl
    · exact hcB1
    · have hs' : faceStep (x1 :: x2 :: rest) hOppU = some qU := hsOU
      rw [hs'] at hxs1; cases hxs1
      have hqUNeEo : qU.1 ≠ eo := by
        have ⟨⟨_, _, hu1eo, _, ho1eo, _⟩, ⟨_, _, hu2eo, _, ho2eo⟩, _, _⟩ := r2_arc_disjointness hV hBig
        dsimp only [qU]; cases pat <;> assumption
      exact False.elim (hqUNeEo hx2)
  ·
    rcases hBlackQuad hcB1 with ⟨ε, hεPM, hQuad⟩
    have hεNe0 : ε ≠ 0 := by rcases hεPM with rfl | rfl <;> decide
    have ha0MemD : a₀ ∈ allHalfEdges D.xs := mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A
    have hb0MemD : b₀ ∈ allHalfEdges D.xs := mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A
    have hEaMemD : hEa ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs a₀ hEa hsA
    have hEbMemD : hEb ∈ allHalfEdges D.xs := faceStep_mem_allHalfEdges D.xs b₀ hEb hsB
    have hcA0T : c a₀ = true := hcA0.trans hcB1
    have hcB0T : c b₀ = true := hcB0.trans hcB1
    have hcEaT : c hEa = true := hcEa.trans hcB1
    have hcEbT : c hEb = true := hcEb.trans hcB1
    let b0 := ch.fId hB1
    let b1 := ch.fId hEa
    let b2 := ch.fId hEb
    have hb1EqA0 : ch.fId a₀ = b1 := (ch.step_eq a₀ ha0MemD hEa hsA hcA0T).symm
    have hb2EqB0 : ch.fId b₀ = b2 := (ch.step_eq b₀ hb0MemD hEb hsB hcB0T).symm
    have hb0Lt : b0 < ch.m := ch.lt hB1 hB1Mem hcB1
    have hb1Lt : b1 < ch.m := ch.lt hEa hEaMemD hcEaT
    have hb2Lt : b2 < ch.m := ch.lt hEb hEbMemD hcEbT
    have hNoB0Rest : ∀ h ∈ A, c h = true → ch.fId h ≠ b0 := fun h hh hch =>
      hNotB0 h (mem_allHalfEdges_of_rest x1 x2 rest h hh)
        (fun hEq => by
          have : h.1 = eu := hEq ▸ (by cases pat <;> rfl)
          exact freshIn_not_mem_allHalfEdges eu rest hFreshU h hh this)
        (fun hEq => by
          have : h.1 = eo := hEq ▸ (by cases pat <;> rfl)
          exact freshIn_not_mem_allHalfEdges eo rest hFreshO h hh this)
        hch hcB1
    have hb1Ne0 : b1 ≠ b0 := hb1EqA0 ▸ hNoB0Rest a₀ ha0A hcA0T
    have hb2Ne0 : b2 ≠ b0 := hb2EqB0 ▸ hNoB0Rest b₀ hb0A hcB0T
    have hb12 : b1 ≠ b2 := fun hEq => by
      have hrD := ch.distinct_faces a₀ ha0MemD b₀ hb0MemD hcA0T hcB0T (hb1EqA0.trans (hEq.trans hb2EqB0.symm))
      exact hNotFA ((hOrbEq a₀ ha0A b₀ hb0A).mp ((orbitReach_iff_faceReach D hV ha0MemD).mpr hrD))
    let n := ch.m - 2
    have hmn : ch.m = n + 2 := by omega
    let sw1 := swapIdx b0 (n + 1)
    let sw2 := swapIdx (sw1 b2) n
    let perm : Nat → Nat := fun a => sw2 (sw1 a)
    let k := perm b1
    have hSw1Lt : ∀ a, a < n + 2 → a ≠ b0 → sw1 a < n + 1 := by
      intro a ha hne; unfold sw1 swapIdx
      dby_cases h : a = n + 1
      · rw [ite_eq_right hne, ite_eq_left h]; omega
      · rw [ite_eq_right hne, ite_eq_right h]; omega
    have hb2'Lt : sw1 b2 < n + 1 := hSw1Lt b2 (hmn ▸ hb2Lt) hb2Ne0
    have hb1'Ne2' : sw1 b1 ≠ sw1 b2 := fun h => by
      have h' := congrArg sw1 h; dsimp only [sw1] at h'
      rw [swapIdx_involutive, swapIdx_involutive] at h'; exact hb12 h'
    have hkLt : k < n := by
      unfold k perm sw2 swapIdx
      have hb1'Lt := hSw1Lt b1 (hmn ▸ hb1Lt) hb1Ne0
      dby_cases h : sw1 b1 = n
      · rw [ite_eq_right hb1'Ne2', ite_eq_left h]; omega
      · rw [ite_eq_right hb1'Ne2', ite_eq_right h]; omega
    have hPermB2 : perm b2 = n := by dsimp only [perm, sw2, swapIdx]; rw [ite_eq_left rfl]
    have hPermInj : ∀ x y, perm x = perm y → x = y := fun x y hEq => by
      have h1 := congrArg sw2 hEq; dsimp only [perm, sw2] at h1
      rw [swapIdx_involutive, swapIdx_involutive] at h1
      have h2 := congrArg sw1 h1; dsimp only [sw1] at h2
      rw [swapIdx_involutive, swapIdx_involutive] at h2; exact h2
    have hPermRestLt : ∀ h ∈ A, c h = true → perm (ch.fId h) < n + 1 := by
      intro h hh hch
      have h1 := hSw1Lt (ch.fId h) (hmn ▸ ch.lt h (mem_allHalfEdges_of_rest x1 x2 rest h hh) hch) (hNoB0Rest h hh hch)
      unfold perm sw2 swapIdx
      dby_cases h' : sw1 (ch.fId h) = sw1 b2
      · rw [ite_eq_left h']; exact Nat.lt_succ_self n
      · dby_cases h'' : sw1 (ch.fId h) = n
        · rw [ite_eq_right h', ite_eq_left h'']; exact hb2'Lt
        · rw [ite_eq_right h', ite_eq_right h'']; exact h1
    let ch' : BlackChart D' c' := {
      m := n
      fId := fun u => mergeIdx k n (perm (ch.fId (inv2 u1 u2 o1 o2 u)))
      lt := fun u hmu hcu => by
        have hlt := hPermRestLt _ (inv2_mem_and_phi2 hV hBig u hmu).1 hcu
        unfold mergeIdx
        dby_cases h : perm (ch.fId (inv2 u1 u2 o1 o2 u)) = n
        · rw [ite_eq_left h]; exact hkLt
        · rw [ite_eq_right h]; omega
      step_eq := fun u hmu v hsv hcu => by
        have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
        have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
        have hvInv : inv2 u1 u2 o1 o2 v = gA (inv2 u1 u2 o1 o2 u) := by
          unfold gA gAOf; rw [hPhiU]; exact congrArg (inv2 u1 u2 o1 o2) hfg.symm
        rw [hvInv]
        dby_cases h1 : inv2 u1 u2 o1 o2 u = a₀
        · rw [h1]
          have hgb : gA a₀ = fA b₀ := by unfold fA swapOut; rw [he_beq_false_of_ne habNe.symm, he_beq_refl]; rfl
          rw [hgb]
          have hrf : FaceReach D.xs b₀ (fA b₀) :=
            (orbitReach_iff_faceReach D hV hb0MemD).mp ((hOrbEq b₀ hb0A (fA b₀) (hBijFA.2.1 b₀ hb0A)).mpr ⟨1, rfl⟩)
          rw [blackChart_faceReach hVal ch hb0MemD hcB0T hrf, hb2EqB0, hb1EqA0, hPermB2]
          unfold mergeIdx; rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hkLt)]
        · dby_cases h2 : inv2 u1 u2 o1 o2 u = b₀
          · rw [h2]
            have hga : gA b₀ = fA a₀ := by unfold fA swapOut; rw [he_beq_refl]; rfl
            rw [hga]
            have hrf : FaceReach D.xs a₀ (fA a₀) :=
              (orbitReach_iff_faceReach D hV ha0MemD).mp ((hOrbEq a₀ ha0A (fA a₀) (hBijFA.2.1 a₀ ha0A)).mpr ⟨1, rfl⟩)
            rw [blackChart_faceReach hVal ch ha0MemD hcA0T hrf, hb1EqA0, hb2EqB0, hPermB2]
            unfold mergeIdx; rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hkLt)]
          · have hEqF : gA (inv2 u1 u2 o1 o2 u) = fA (inv2 u1 u2 o1 o2 u) := hGAeqFA _ huRest h1 h2
            rw [hEqF]
            have hrf : FaceReach D.xs (inv2 u1 u2 o1 o2 u) (fA (inv2 u1 u2 o1 o2 u)) :=
              (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ huRest)).mp
                ((hOrbEq _ huRest _ (hBijFA.2.1 _ huRest)).mpr ⟨1, rfl⟩)
            rw [blackChart_faceReach hVal ch (mem_allHalfEdges_of_rest x1 x2 rest _ huRest) hcu hrf]
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hcu₁ hcu₂ hfid => by
        have ⟨h1A, hPhi1⟩ := inv2_mem_and_phi2 hV hBig u₁ hm₁
        have ⟨h2A, hPhi2⟩ := inv2_mem_and_phi2 hV hBig u₂ hm₂
        rw [← hPhi1, ← hPhi2]
        apply (hOrbGA _ h1A _ h2A).mp
        have hInOrbMerge : ∀ h ∈ A, c h = true →
            (ch.fId h = b1 ∨ ch.fId h = b2) → OrbitReach gA a₀ h := by
          intro h hh hch hor
          apply (hOrbsMerge h).mpr
          rcases hor with hEq | hEq
          · left; exact (hOrbEq a₀ ha0A h hh).mp ((orbitReach_iff_faceReach D hV ha0MemD).mpr
              (ch.distinct_faces a₀ ha0MemD h (mem_allHalfEdges_of_rest x1 x2 rest h hh) hcA0T hch (hb1EqA0.trans hEq.symm)))
          · right; exact (hOrbEq b₀ hb0A h hh).mp ((orbitReach_iff_faceReach D hV hb0MemD).mpr
              (ch.distinct_faces b₀ hb0MemD h (mem_allHalfEdges_of_rest x1 x2 rest h hh) hcB0T hch (hb2EqB0.trans hEq.symm)))
        dby_cases hM1 : ch.fId (inv2 u1 u2 o1 o2 u₁) = b1 ∨ ch.fId (inv2 u1 u2 o1 o2 u₁) = b2
        · have hf1EqK : mergeIdx k n (perm (ch.fId (inv2 u1 u2 o1 o2 u₁))) = k := by
            rcases hM1 with h | h <;> rw [h]
            · unfold mergeIdx; rw [ite_eq_right (Nat.ne_of_lt hkLt)]
            · rw [hPermB2]; unfold mergeIdx; rw [ite_eq_left rfl]
          have hf2EqK : mergeIdx k n (perm (ch.fId (inv2 u1 u2 o1 o2 u₂))) = k := hfid.symm.trans hf1EqK
          have hM2 : ch.fId (inv2 u1 u2 o1 o2 u₂) = b1 ∨ ch.fId (inv2 u1 u2 o1 o2 u₂) = b2 := by
            unfold mergeIdx at hf2EqK
            dby_cases h : perm (ch.fId (inv2 u1 u2 o1 o2 u₂)) = n
            · exact Or.inr (hPermInj _ _ (h.trans hPermB2.symm))
            · rw [ite_eq_right h] at hf2EqK; exact Or.inl (hPermInj _ _ hf2EqK)
          exact orbitReach_trans (orbitReach_symm hBijGA ha0A (hInOrbMerge _ h1A hcu₁ hM1))
            (hInOrbMerge _ h2A hcu₂ hM2)
        · have hneB1 : ch.fId (inv2 u1 u2 o1 o2 u₁) ≠ b1 := fun h => hM1 (Or.inl h)
          have hneB2 : ch.fId (inv2 u1 u2 o1 o2 u₁) ≠ b2 := fun h => hM1 (Or.inr h)
          have hneN1 : perm (ch.fId (inv2 u1 u2 o1 o2 u₁)) ≠ n := fun h => hneB2 (hPermInj _ _ (h.trans hPermB2.symm))
          have hneK1 : perm (ch.fId (inv2 u1 u2 o1 o2 u₁)) ≠ k := fun h => hneB1 (hPermInj _ _ h)
          have hneN2 : perm (ch.fId (inv2 u1 u2 o1 o2 u₂)) ≠ n := fun h => by
            unfold mergeIdx at hfid
            rw [ite_eq_right hneN1, ite_eq_left h] at hfid
            exact hneK1 hfid
          unfold mergeIdx at hfid
          rw [ite_eq_right hneN1, ite_eq_right hneN2] at hfid
          have hIdEq : ch.fId (inv2 u1 u2 o1 o2 u₁) = ch.fId (inv2 u1 u2 o1 o2 u₂) := hPermInj _ _ hfid
          have hrD := ch.distinct_faces _ (mem_allHalfEdges_of_rest x1 x2 rest _ h1A) _
            (mem_allHalfEdges_of_rest x1 x2 rest _ h2A) hcu₁ hcu₂ hIdEq
          have hrFA := (hOrbEq _ h1A _ h2A).mp ((orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ h1A)).mpr hrD)
          have hna : ¬ OrbitReach fA a₀ (inv2 u1 u2 o1 o2 u₁) := fun hr => by
            have hrf := (orbitReach_iff_faceReach D hV ha0MemD).mp ((hOrbEq a₀ ha0A _ h1A).mpr hr)
            exact hneB1 ((blackChart_faceReach hVal ch ha0MemD hcA0T hrf).trans hb1EqA0)
          have hnb : ¬ OrbitReach fA b₀ (inv2 u1 u2 o1 o2 u₁) := fun hr => by
            have hrf := (orbitReach_iff_faceReach D hV hb0MemD).mp ((hOrbEq b₀ hb0A _ h1A).mpr hr)
            exact hneB2 ((blackChart_faceReach hVal ch hb0MemD hcB0T hrf).trans hb2EqB0)
          exact (hOrbsOther _ h1A hna hnb _).mp hrFA
    }
    refine ⟨c', ch', hVal', r2_black_glSig_from_merge hV c ch hVal c' ch' n b0 b1 b2 ε hmn rfl
      (hmn ▸ hb0Lt) (hmn ▸ hb1Lt) (hmn ▸ hb2Lt) hb1Ne0 hb2Ne0 hb12 hεNe0 hmu hQuad hColEqRest hNoB0Rest
      (fun h hh _ => by dsimp only [ch']; rw [inv2_phi2_rest hV hBig h hh])⟩

/-- **Case A Backward (`o2 ≠ u1`):** Full constructive lift `(c', ch') ↦ (c, ch)`. -/
theorem r2_caseA_backward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 ≠ u1)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (hVal' : ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c') :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
      ColoringValid ⟨x1 :: x2 :: rest⟩ c ∧
      chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch =
        chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' := by
  let D : Diagram := ⟨x1 :: x2 :: rest⟩
  let D' : Diagram := ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩
  let A := allHalfEdges rest
  let fD := faceFn D.xs
  let gA := gAOf rest u1 u2 o1 o2
  rcases r2_extract_local_data hV hBig with
    ⟨pat, hExh, hB1Mem, hB2Mem, hsB1, hsB2, hsA, hsB, hsPU, hsOU, hsPO, hsOO, hColSpec⟩
  have hCore := r2_caseA_cycle_core hV hV' hBig huNe hoNe hu2o1 ho2u1 pat
    hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO
  let hB1 := (r2PatTuple eu eo u1 u2 o1 o2 pat).1
  let hB2 := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.1
  let hOppU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.1
  let hOppO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.1
  let a₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.1
  let hEa := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.1
  let b₀ := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.1
  let hEb := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.1
  let pU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.1
  let qU := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.1
  let pO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.1
  let qO := (r2PatTuple eu eo u1 u2 o1 o2 pat).2.2.2.2.2.2.2.2.2.2.2
  have hExh : ∀ h ∈ allHalfEdges [x1, x2],
      h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO := hExh
  have hsB1 : faceStep D.xs hB1 = some hB2 := hsB1
  have hsB2 : faceStep D.xs hB2 = some hB1 := hsB2
  have hsA : faceStep D.xs a₀ = some hEa := hsA
  have hsB : faceStep D.xs b₀ = some hEb := hsB
  have hsPU : faceStep D.xs pU = some hOppU := hsPU
  have hsOU : faceStep D.xs hOppU = some qU := hsOU
  have hsPO : faceStep D.xs pO = some hOppO := hsPO
  have hsOO : faceStep D.xs hOppO = some qO := hsOO
  let fA := swapOut gA a₀ b₀
  rcases hCore with ⟨ha0A, hb0A, hpUA, hpOA, habNe, hEaNA, hEbNA, hOUNA, hOONA, hQUNA, hQONA,
    hBijFA, hOrbEq, hNotFA, hInGA, hOrbsMerge, hOrbsOther, hGAeqFA,
    hPhiA, hPhiB, hPhiPU, hPhiPO⟩
  have habNe : a₀ ≠ b₀ := habNe
  have ha0A : a₀ ∈ A := ha0A
  have hb0A : b₀ ∈ A := hb0A
  have hpUA : pU ∈ A := hpUA
  have hpOA : pO ∈ A := hpOA
  have hEaNA : hEa ∉ A := hEaNA
  have hEbNA : hEb ∉ A := hEbNA
  have hPhiA : phi2 u1 u2 o1 o2 a₀ = phi2 u1 u2 o1 o2 hEb := hPhiA
  have hPhiB : phi2 u1 u2 o1 o2 b₀ = phi2 u1 u2 o1 o2 hEa := hPhiB
  have hPhiPU : phi2 u1 u2 o1 o2 pU = phi2 u1 u2 o1 o2 qU := hPhiPU
  have hPhiPO : phi2 u1 u2 o1 o2 pO = phi2 u1 u2 o1 o2 qO := hPhiPO
  have ⟨hBijGA, _, _, hOrbGA, _, hGA_A, _⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  have ⟨⟨hu1o1, hu1eu, hu1eo, ho1eu, ho1eo, heueo⟩,
        ⟨hu2o2, hu2eu, hu2eo, ho2eu, ho2eo⟩, _, _⟩ := r2_arc_disjointness hV hBig
  have hPhiMem : ∀ h ∈ A, phi2 u1 u2 o1 o2 h ∈ allHalfEdges D'.xs := fun h hh => by
    change phi2 u1 u2 o1 o2 h ∈ allHalfEdges (substCrossingList o2 o1 (substCrossingList u2 u1 rest))
    rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]
    exact List.mem_map_of_mem hh
  have hReachD'AB : FaceReach D'.xs (phi2 u1 u2 o1 o2 a₀) (phi2 u1 u2 o1 o2 b₀) :=
    (hOrbGA a₀ ha0A b₀ hb0A).mp hInGA
  have hc'AB : c' (phi2 u1 u2 o1 o2 b₀) = c' (phi2 u1 u2 o1 o2 a₀) :=
    coloringValid_faceReach hVal' (hPhiMem a₀ ha0A) hReachD'AB
  let v := c' (phi2 u1 u2 o1 o2 a₀)
  have hu1InD' : u1 ∈ inArcs D'.xs := by
    have hmem : phi2 u1 u2 o1 o2 (u2, false) ∈ allHalfEdges D'.xs := hPhiMem _ (hGA_A ho2u1).2.1
    have hsfU2 : sf2 u1 u2 o1 o2 u2 = u1 := by
      unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_false_of_ne (fun h => ho2u1 h.symm), Bool.false_eq_true, ite_false]
    change (sf2 u1 u2 o1 o2 u2, false) ∈ allHalfEdges D'.xs at hmem
    rw [hsfU2] at hmem; exact (mem_allHalfEdges_false_iff D'.xs u1).mp hmem
  have ho1InD' : o1 ∈ inArcs D'.xs := by
    have hmem : phi2 u1 u2 o1 o2 (o2, false) ∈ allHalfEdges D'.xs := hPhiMem _ (hGA_A ho2u1).2.2.2.1
    have hsfO2 : sf2 u1 u2 o1 o2 o2 = o1 := by
      unfold sf2; rw [nat_beq_false_of_ne hu2o2.symm]; simp only [Bool.false_eq_true, ite_false, nat_beq_refl_pure, ite_true]
    change (sf2 u1 u2 o1 o2 o2, false) ∈ allHalfEdges D'.xs at hmem
    rw [hsfO2] at hmem; exact (mem_allHalfEdges_false_iff D'.xs o1).mp hmem
  have hU1Opp' := hVal'.2 u1 hu1InD'
  have hO1Opp' := hVal'.2 o1 ho1InD'
  have hsfU2 : sf2 u1 u2 o1 o2 u2 = u1 := by
    unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_false_of_ne (fun h => ho2u1 h.symm), Bool.false_eq_true, ite_false]
  have hsfO2 : sf2 u1 u2 o1 o2 o2 = o1 := by
    unfold sf2; rw [nat_beq_false_of_ne hu2o2.symm]; simp only [Bool.false_eq_true, ite_false, nat_beq_refl_pure, ite_true]
  have hsfU1 : sf2 u1 u2 o1 o2 u1 = u1 := by
    unfold sf2; rw [nat_beq_false_of_ne huNe]; simp only [Bool.false_eq_true, ite_false, nat_beq_false_of_ne (fun h => ho2u1 h.symm)]
  have hsfO1 : sf2 u1 u2 o1 o2 o1 = o1 := by
    unfold sf2; rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false, nat_beq_false_of_ne hoNe]
  have hNotEqB : ∀ x y : Bool, x = !y → y = !x := fun x y h => by cases x <;> cases y <;> cases h <;> rfl
  have hc'PU_PO : c' (phi2 u1 u2 o1 o2 pU) = !v ∧ c' (phi2 u1 u2 o1 o2 pO) = !v := by
    dsimp only [v, pU, pO, a₀, b₀] at hc'AB ⊢
    cases pat <;> simp only [r2PatTuple, phi2, mapHE, hsfU1, hsfU2, hsfO1, hsfO2] at hc'AB ⊢
    · exact ⟨hc'AB ▸ hO1Opp', hNotEqB _ _ hU1Opp'⟩
    · exact ⟨hNotEqB _ _ hO1Opp', hc'AB ▸ hU1Opp'⟩
    · exact ⟨hc'AB ▸ hO1Opp', hU1Opp'⟩
    · exact ⟨hNotEqB _ _ hO1Opp', hNotEqB _ _ (hc'AB ▸ hU1Opp')⟩
  let c : HalfEdge → Bool := fun h =>
    if h == hB1 || h == hB2 then v
    else if h == hOppU || h == hOppO then !v
    else c' (phi2 u1 u2 o1 o2 h)
  have hIntFst : hB1.1 = eu ∧ hB2.1 = eo ∧ hOppU.1 = eu ∧ hOppO.1 = eo := by
    dsimp only [hB1, hB2, hOppU, hOppO]; cases pat <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hExtNotInt : ∀ h : HalfEdge, h.1 ≠ eu → h.1 ≠ eo → c h = c' (phi2 u1 u2 o1 o2 h) := by
    intro h hnu hno; dsimp only [c]
    have h1 : (h == hB1) = false := he_beq_false_of_ne (fun he => hnu ((congrArg Prod.fst he).trans hIntFst.1))
    have h2 : (h == hB2) = false := he_beq_false_of_ne (fun he => hno ((congrArg Prod.fst he).trans hIntFst.2.1))
    have h3 : (h == hOppU) = false := he_beq_false_of_ne (fun he => hnu ((congrArg Prod.fst he).trans hIntFst.2.2.1))
    have h4 : (h == hOppO) = false := he_beq_false_of_ne (fun he => hno ((congrArg Prod.fst he).trans hIntFst.2.2.2))
    rw [h1, h2, h3, h4]; rfl
  have hColEqRest : ∀ h ∈ A, c' (phi2 u1 u2 o1 o2 h) = c h := fun h hh =>
    (hExtNotInt h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hh)
      (freshIn_not_mem_allHalfEdges eo rest hFreshO h hh)).symm
  have hcB1V : c hB1 = v := by dsimp only [c]; rw [he_beq_refl]; rfl
  have hcB2V : c hB2 = v := by dsimp only [c]; rw [he_beq_refl, Bool.or_true]; rfl
  have hB1NeOU : hB1 ≠ hOppU := by intro h; dsimp only [hB1, hOppU] at h; cases pat <;> cases h
  have hB2NeOO : hB2 ≠ hOppO := by intro h; dsimp only [hB2, hOppO] at h; cases pat <;> cases h
  have hcOUV : c hOppU = !v := by
    dsimp only [c]
    rw [he_beq_false_of_ne hB1NeOU.symm,
        he_beq_false_of_ne (fun h => heueo (hIntFst.2.2.1.symm.trans ((congrArg Prod.fst h).trans hIntFst.2.1))),
        he_beq_refl]; rfl
  have hcOOV : c hOppO = !v := by
    dsimp only [c]
    rw [he_beq_false_of_ne (fun h => heueo (hIntFst.1.symm.trans ((congrArg Prod.fst h.symm).trans hIntFst.2.2.2))),
        he_beq_false_of_ne hB2NeOO.symm, he_beq_refl, Bool.or_true]; rfl
  have hBoundaryNotInt : hEa.1 ≠ eu ∧ hEa.1 ≠ eo ∧ hEb.1 ≠ eu ∧ hEb.1 ≠ eo ∧
      qU.1 ≠ eu ∧ qU.1 ≠ eo ∧ qO.1 ≠ eu ∧ qO.1 ≠ eo := by
    dsimp only [hEa, hEb, qU, qO]; cases pat <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
  have hcEaV : c hEa = v := by
    rw [hExtNotInt hEa hBoundaryNotInt.1 hBoundaryNotInt.2.1, ← hPhiB, hc'AB]
  have hcEbV : c hEb = v := by
    rw [hExtNotInt hEb hBoundaryNotInt.2.2.1 hBoundaryNotInt.2.2.2.1, ← hPhiA]
  have hcqUV : c qU = !v := by
    rw [hExtNotInt qU hBoundaryNotInt.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.1, ← hPhiPU, hc'PU_PO.1]
  have hcqOV : c qO = !v := by
    rw [hExtNotInt qO hBoundaryNotInt.2.2.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.2.2, ← hPhiPO, hc'PU_PO.2]
  have hStepSplit : ∀ h ∈ allHalfEdges D.xs,
      (h.1, !h.2) ∈ A ∨ h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = a₀ ∨ h = b₀ ∨ h = pU ∨ h = pO := by
    intro h hm
    have hopp := valid_opp_mem_allHalfEdges D hV h hm
    rcases mem_allHalfEdges_r2_split x1 x2 rest _ hopp with hx | hr
    · right
      have hEqOpp : ∀ u : HalfEdge, (h.1, !h.2) = u → h = (u.1, !u.2) := by
        intro u hu; rcases h with ⟨e, fl⟩; rcases u with ⟨e', fl'⟩
        have ⟨h1, h2⟩ := Prod.mk.inj hu
        exact Prod.ext h1 (by cases fl <;> cases fl' <;> first | rfl | exact Bool.noConfusion h2)
      have hE := hExh _ hx
      dsimp only [hB1, hB2, hOppU, hOppO, a₀, b₀, pU, pO, hEa, hEb, qU, qO] at hE ⊢
      cases pat <;> simp only [r2PatTuple] at hE ⊢ <;>
        rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
        (have hh := hEqOpp _ hq; subst hh;
         first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · exact Or.inl hr
  have hVal : ColoringValid D c := by
    refine ⟨?_, ?_⟩
    · intro x hmx y hsy
      rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
        have hxNotInt : x.1 ≠ eu ∧ x.1 ≠ eo := by
          exact ⟨fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA he,
                 fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA he⟩
        have hPhiXMem : phi2 u1 u2 o1 o2 x ∈ allHalfEdges D'.xs :=
          valid_opp_mem_allHalfEdges D' hV' _ (hPhiMem _ hOppA) |> fun h => by
            simpa only [phi2, mapHE, Bool.not_not] using h
        rw [hExtNotInt x hxNotInt.1 hxNotInt.2, ← hColEqRest y hyA]
        exact hVal'.1 _ hPhiXMem _ hsD'
      · rw [hsB1] at hsy; cases hsy; rw [hcB1V, hcB2V]
      · rw [hsB2] at hsy; cases hsy; rw [hcB1V, hcB2V]
      · rw [hsOU] at hsy; cases hsy; rw [hcOUV, hcqUV]
      · rw [hsOO] at hsy; cases hsy; rw [hcOOV, hcqOV]
      · rw [hsA] at hsy; cases hsy; rw [← hColEqRest a₀ ha0A, hcEaV]
      · rw [hsB] at hsy; cases hsy; rw [← hColEqRest b₀ hb0A, hcEbV, hc'AB]
      · rw [hsPU] at hsy; cases hsy; rw [← hColEqRest pU hpUA, hcOUV, hc'PU_PO.1]
      · rw [hsPO] at hsy; cases hsy; rw [← hColEqRest pO hpOA, hcOOV, hc'PU_PO.2]
    · intro e he
      dby_cases heu : e = eu
      · subst heu
        dsimp only [hB1, hOppU] at hcB1V hcOUV
        cases pat <;> simp only [r2PatTuple] at hcB1V hcOUV
        · rw [hcOUV, hcB1V]
        · rw [hcB1V, hcOUV]; cases v <;> rfl
        · rw [hcB1V, hcOUV]; cases v <;> rfl
        · rw [hcOUV, hcB1V]
      · dby_cases heo : e = eo
        · subst heo
          dsimp only [hB2, hOppO] at hcB2V hcOOV
          cases pat <;> simp only [r2PatTuple] at hcB2V hcOOV
          · rw [hcB2V, hcOOV]; cases v <;> rfl
          · rw [hcOOV, hcB2V]
          · rw [hcB2V, hcOOV]; cases v <;> rfl
          · rw [hcOOV, hcB2V]
        · rw [hExtNotInt (e, true) heu heo, hExtNotInt (e, false) heu heo]
          have hsfeInD' : sf2 u1 u2 o1 o2 e ∈ inArcs D'.xs := by
            dby_cases heu1 : e = u1
            · rw [heu1, hsfU1]; exact hu1InD'
            · dby_cases heo1 : e = o1
              · rw [heo1, hsfO1]; exact ho1InD'
              · have hInRest : (e, false) ∈ A := by
                  have hmD := (mem_allHalfEdges_false_iff D.xs e).mpr he
                  rcases mem_allHalfEdges_r2_split x1 x2 rest (e, false) hmD with hx | hr
                  · exfalso; have hE := hExh _ hx
                    dsimp only [hB1, hB2, hOppU, hOppO, hEa, hEb, qU, qO] at hE
                    cases pat <;> simp only [r2PatTuple] at hE <;>
                      rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
                      first | exact heu (Prod.mk.inj hq).1 | exact heo (Prod.mk.inj hq).1
                            | exact heu1 (Prod.mk.inj hq).1 | exact heo1 (Prod.mk.inj hq).1
                            | exact Bool.noConfusion (Prod.mk.inj hq).2
                  · exact hr
                exact (mem_allHalfEdges_false_iff D'.xs _).mp (hPhiMem (e, false) hInRest)
          exact hVal'.2 (sf2 u1 u2 o1 o2 e) hsfeInD'
  cases hv : v
  ·
    let projW : HalfEdge → HalfEdge := fun h =>
      if h == hOppU then phi2 u1 u2 o1 o2 pU
      else if h == hOppO then phi2 u1 u2 o1 o2 pO
      else phi2 u1 u2 o1 o2 h
    have hProjW_ext : ∀ h : HalfEdge, h.1 ≠ eu → h.1 ≠ eo → projW h = phi2 u1 u2 o1 o2 h := fun h h1 h2 => by
      dsimp only [projW]
      rw [he_beq_false_of_ne (fun he => h1 ((congrArg Prod.fst he).trans hIntFst.2.2.1)),
          he_beq_false_of_ne (fun he => h2 ((congrArg Prod.fst he).trans hIntFst.2.2.2))]; rfl
    have hProjW_OU : projW hOppU = phi2 u1 u2 o1 o2 pU := by dsimp only [projW]; rw [he_beq_refl]; rfl
    have hProjW_OO : projW hOppO = phi2 u1 u2 o1 o2 pO := by
      dsimp only [projW]
      rw [he_beq_false_of_ne (fun h => heueo (hIntFst.2.2.1.symm.trans ((congrArg Prod.fst h.symm).trans hIntFst.2.2.2))),
          he_beq_refl]; rfl
    have hProjW_mem_col : ∀ h ∈ allHalfEdges D.xs, c h = true →
        projW h ∈ allHalfEdges D'.xs ∧ c' (projW h) = true ∧
        FaceReach D.xs h (inv2 u1 u2 o1 o2 (projW h)) := by
      intro h hm hch
      rcases mem_allHalfEdges_r2_split x1 x2 rest h hm with hx | hr
      · rcases hExh h hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hcB1V, hv] at hch; cases hch
        · rw [hcB2V, hv] at hch; cases hch
        · rw [hProjW_OU, inv2_phi2_rest hV hBig pU hpUA]
          exact ⟨hPhiMem pU hpUA, by rw [hc'PU_PO.1, hv]; rfl,
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest pU hpUA) (.step hsPU (.refl _))⟩
        · rw [hProjW_OO, inv2_phi2_rest hV hBig pO hpOA]
          exact ⟨hPhiMem pO hpOA, by rw [hc'PU_PO.2, hv]; rfl,
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest pO hpOA) (.step hsPO (.refl _))⟩
        · rw [hcEaV, hv] at hch; cases hch
        · rw [hcEbV, hv] at hch; cases hch
        · rw [hProjW_ext qU hBoundaryNotInt.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.1, ← hPhiPU, inv2_phi2_rest hV hBig pU hpUA]
          exact ⟨hPhiMem pU hpUA, by rw [hc'PU_PO.1, hv]; rfl,
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest pU hpUA) (.step hsPU (.step hsOU (.refl _)))⟩
        · rw [hProjW_ext qO hBoundaryNotInt.2.2.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.2.2, ← hPhiPO, inv2_phi2_rest hV hBig pO hpOA]
          exact ⟨hPhiMem pO hpOA, by rw [hc'PU_PO.2, hv]; rfl,
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest pO hpOA) (.step hsPO (.step hsOO (.refl _)))⟩
      · rw [hProjW_ext h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hr) (freshIn_not_mem_allHalfEdges eo rest hFreshO h hr),
            inv2_phi2_rest hV hBig h hr]
        exact ⟨hPhiMem h hr, (hColEqRest h hr).trans hch, .refl _⟩
    let ch : BlackChart D c := {
      m := ch'.m
      fId := fun h => ch'.fId (projW h)
      lt := fun h hm hch => by
        have ⟨hpm, hpc, _⟩ := hProjW_mem_col h hm hch
        exact ch'.lt _ hpm hpc
      step_eq := fun x hmx y hsy hcx => by
        rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
          have hxNotInt : x.1 ≠ eu ∧ x.1 ≠ eo :=
            ⟨fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA he,
             fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA he⟩
          have ⟨hpm, hpc, _⟩ := hProjW_mem_col x hmx hcx
          rw [hProjW_ext x hxNotInt.1 hxNotInt.2] at hpm hpc ⊢
          rw [hProjW_ext y (freshIn_not_mem_allHalfEdges eu rest hFreshU y hyA) (freshIn_not_mem_allHalfEdges eo rest hFreshO y hyA)]
          exact ch'.step_eq _ hpm _ hsD' hpc
        · rw [hcB1V, hv] at hcx; cases hcx
        · rw [hcB2V, hv] at hcx; cases hcx
        · rw [hsOU] at hsy; cases hsy
          rw [hProjW_OU, hProjW_ext qU hBoundaryNotInt.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.1, hPhiPU]
        · rw [hsOO] at hsy; cases hsy
          rw [hProjW_OO, hProjW_ext qO hBoundaryNotInt.2.2.2.2.2.2.1 hBoundaryNotInt.2.2.2.2.2.2.2, hPhiPO]
        · have hv' : c' (phi2 u1 u2 o1 o2 a₀) = false := hv
          rw [← hColEqRest a₀ ha0A, hv'] at hcx; cases hcx
        · have hv' : c' (phi2 u1 u2 o1 o2 a₀) = false := hv
          rw [← hColEqRest b₀ hb0A, hc'AB, hv'] at hcx; cases hcx
        · rw [hsPU] at hsy; cases hsy
          rw [hProjW_OU, hProjW_ext pU (freshIn_not_mem_allHalfEdges eu rest hFreshU pU hpUA)
            (freshIn_not_mem_allHalfEdges eo rest hFreshO pU hpUA)]
        · rw [hsPO] at hsy; cases hsy
          rw [hProjW_OO, hProjW_ext pO (freshIn_not_mem_allHalfEdges eu rest hFreshU pO hpOA)
            (freshIn_not_mem_allHalfEdges eo rest hFreshO pO hpOA)]
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        have ⟨hp1m, hp1c, hr1⟩ := hProjW_mem_col h₁ hm₁ hc₁
        have ⟨hp2m, hp2c, hr2⟩ := hProjW_mem_col h₂ hm₂ hc₂
        have ⟨ha1, hPhi1⟩ := inv2_mem_and_phi2 hV hBig _ hp1m
        have ⟨ha2, hPhi2⟩ := inv2_mem_and_phi2 hV hBig _ hp2m
        have hrD' := ch'.distinct_faces _ hp1m _ hp2m hp1c hp2c hfid
        have hrGA : OrbitReach gA (inv2 u1 u2 o1 o2 (projW h₁)) (inv2 u1 u2 o1 o2 (projW h₂)) :=
          (hOrbGA _ ha1 _ ha2).mpr (by rw [hPhi1, hPhi2]; exact hrD')
        have hv' : c' (phi2 u1 u2 o1 o2 a₀) = false := hv
        have hna : ¬ OrbitReach fA a₀ (inv2 u1 u2 o1 o2 (projW h₁)) := fun hr => by
          have hrf := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A)).mp
            ((hOrbEq a₀ ha0A _ ha1).mpr hr)
          have hcol := coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A) hrf
          rw [← hColEqRest _ ha1, hPhi1, hp1c, ← hColEqRest a₀ ha0A, hv'] at hcol; cases hcol
        have hnb : ¬ OrbitReach fA b₀ (inv2 u1 u2 o1 o2 (projW h₁)) := fun hr => by
          have hrf := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A)).mp
            ((hOrbEq b₀ hb0A _ ha1).mpr hr)
          have hcol := coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A) hrf
          rw [← hColEqRest _ ha1, hPhi1, hp1c, ← hColEqRest b₀ hb0A, hc'AB, hv'] at hcol; cases hcol
        have hrFA := (hOrbsOther _ ha1 hna hnb _).mpr hrGA
        have hrMid := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ ha1)).mp
          ((hOrbEq _ ha1 _ ha2).mpr hrFA)
        exact hr1.trans (hrMid.trans (faceReach_symm D hV hm₂ hr2))
    }
    refine ⟨c, ch, hVal, (r2_white_glSig_from_rest hV hBig c ch hVal c' ch' rfl hColEqRest
      (fun h hh _ => by
        dsimp only [ch]
        rw [hProjW_ext h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hh)
          (freshIn_not_mem_allHalfEdges eo rest hFreshO h hh)]) ?_).symm⟩
    intro xB1 xB2 hx1 hx2 hxs1 hxs2
    have hEU_only : xB1 = hB1 ∨ xB1 = hOppU := by
      have hB1Fst : hB1.1 = eu := hIntFst.1
      have hOUFst : hOppU = (eu, !hB1.2) := by dsimp only [hB1, hOppU]; cases pat <;> rfl
      rcases xB1 with ⟨e, fl⟩; dsimp only at hx1; subst hx1
      rw [hOUFst]; rcases hB1 with ⟨e1, fl1⟩; dsimp only at hB1Fst; subst hB1Fst
      cases fl <;> cases fl1 <;> simp
    rcases hEU_only with rfl | rfl
    · rw [hcB1V, hv]
    · rw [hsOU] at hxs1; cases hxs1; exact False.elim (hBoundaryNotInt.2.2.2.2.2.1 hx2)
  ·
    let n := ch'.m
    let k := ch'.fId (phi2 u1 u2 o1 o2 a₀)
    have hkLt : k < n := ch'.lt _ (hPhiMem a₀ ha0A) hv
    have hkEqB0 : ch'.fId (phi2 u1 u2 o1 o2 b₀) = k :=
      blackChart_faceReach hVal' ch' (hPhiMem a₀ ha0A) hv hReachD'AB
    let orbB := orbitList fA b₀ (A.length + 1) b₀ [b₀]
    have hOrbB_iff : ∀ h, h ∈ orbB ↔ OrbitReach fA b₀ h :=
      orbitList_mem_iff_reach hBijFA (Nat.le_succ _) hb0A
    have hOrbB_con : ∀ h, orbB.contains h = true ↔ OrbitReach fA b₀ h := fun h =>
      ⟨fun hc => (hOrbB_iff h).mp (List.contains_iff_mem.mp hc),
       fun hr => List.contains_iff_mem.mpr ((hOrbB_iff h).mpr hr)⟩
    have hOrbB_subA : ∀ h, OrbitReach fA b₀ h → h ∈ A := by
      rintro h ⟨m, rfl⟩; exact iter_mem hBijFA m hb0A
    let fIdD : HalfEdge → Nat := fun h =>
      if h == hB1 || h == hB2 then n + 1
      else if h == hEb || orbB.contains h then n
      else if h == hEa then k
      else ch'.fId (phi2 u1 u2 o1 o2 h)
    have hfB1 : fIdD hB1 = n + 1 := by dsimp only [fIdD]; rw [he_beq_refl]; rfl
    have hfB2 : fIdD hB2 = n + 1 := by dsimp only [fIdD]; rw [he_beq_refl, Bool.or_true]; rfl
    have hfEb : fIdD hEb = n := by
      dsimp only [fIdD]
      rw [he_beq_false_of_ne (fun h => hBoundaryNotInt.2.2.1 ((congrArg Prod.fst h).trans hIntFst.1)),
          he_beq_false_of_ne (fun h => hBoundaryNotInt.2.2.2.1 ((congrArg Prod.fst h).trans hIntFst.2.1)), he_beq_refl]; rfl
    have hEaNeEb : hEa ≠ hEb := by
      dsimp only [hEa, hEb]; cases pat
      · intro h; cases h
      · intro h; cases h
      · intro h; exact hu1o1 (Prod.mk.inj h).1.symm
      · intro h; exact hu2o2 (Prod.mk.inj h).1
    have hfEa : fIdD hEa = k := by
      dsimp only [fIdD]
      have hNotOrb : orbB.contains hEa = false := by
        cases q : orbB.contains hEa
        · rfl
        · exact False.elim (hEaNA (hOrbB_subA hEa ((hOrbB_con hEa).mp q)))
      rw [he_beq_false_of_ne (fun h => hBoundaryNotInt.1 ((congrArg Prod.fst h).trans hIntFst.1)),
          he_beq_false_of_ne (fun h => hBoundaryNotInt.2.1 ((congrArg Prod.fst h).trans hIntFst.2.1)),
          he_beq_false_of_ne hEaNeEb, hNotOrb, he_beq_refl]; rfl
    have hfA_eval : ∀ h ∈ A, fIdD h = if orbB.contains h then n else ch'.fId (phi2 u1 u2 o1 o2 h) := by
      intro h hh; dsimp only [fIdD]
      have h1 : (h == hB1) = false := he_beq_false_of_ne (fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU h hh ((congrArg Prod.fst he).trans hIntFst.1))
      have h2 : (h == hB2) = false := he_beq_false_of_ne (fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO h hh ((congrArg Prod.fst he).trans hIntFst.2.1))
      have h3 : (h == hEb) = false := he_beq_false_of_ne (fun he => hEbNA (by rw [← he]; exact hh))
      have h4 : (h == hEa) = false := he_beq_false_of_ne (fun he => hEaNA (by rw [← he]; exact hh))
      rw [h1, h2, h3, h4]; simp only [Bool.or_self, Bool.false_or, Bool.false_eq_true, ite_false]
    have hfA0 : fIdD a₀ = k := by
      rw [hfA_eval a₀ ha0A]
      have hNot : orbB.contains a₀ = false := by
        cases q : orbB.contains a₀
        · rfl
        · exact False.elim (hNotFA (orbitReach_symm hBijFA hb0A ((hOrbB_con a₀).mp q)))
      rw [hNot]; rfl
    have hfB0 : fIdD b₀ = n := by
      rw [hfA_eval b₀ hb0A, (hOrbB_con b₀).mpr (orbitReach_refl fA b₀)]; rfl
    have hBlackA_or_ext : ∀ h ∈ allHalfEdges D.xs, c h = true →
        h ∈ A ∨ h = hB1 ∨ h = hB2 ∨ h = hEa ∨ h = hEb := by
      intro h hm hch
      rcases mem_allHalfEdges_r2_split x1 x2 rest h hm with hx | hr
      · rcases hExh h hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · have h' : c hOppU = !v := hcOUV; rw [h', hv] at hch; cases hch
        · have h' : c hOppO = !v := hcOOV; rw [h', hv] at hch; cases hch
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · have h' : c qU = !v := hcqUV; rw [h', hv] at hch; cases hch
        · have h' : c qO = !v := hcqOV; rw [h', hv] at hch; cases hch
      · exact Or.inl hr
    let ch : BlackChart D c := {
      m := n + 2
      fId := fIdD
      lt := fun h hm hch => by
        rcases hBlackA_or_ext h hm hch with hA | rfl | rfl | rfl | rfl
        · rw [hfA_eval h hA]
          cases orbB.contains h
          · simp only [Bool.false_eq_true, ite_false]
            exact Nat.lt_trans (ch'.lt _ (hPhiMem h hA) ((hColEqRest h hA).trans hch)) (by omega)
          · simp only [ite_true]; omega
        · rw [hfB1]; exact Nat.lt_succ_self (n + 1)
        · rw [hfB2]; exact Nat.lt_succ_self (n + 1)
        · rw [hfEa]; exact Nat.lt_trans hkLt (by omega)
        · rw [hfEb]; omega
      step_eq := fun x hmx y hsy hcx => by
        rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
          rcases hBlackA_or_ext x hmx hcx with hxA | rfl | rfl | rfl | rfl
          · have hfx : fD x = y := by unfold fD faceFn; rw [hsy]; rfl
            have hOrbXY : OrbitReach fA x y := (hOrbEq x hxA y hyA).mp ⟨1, hfx⟩
            rw [hfA_eval x hxA, hfA_eval y hyA]
            cases qx : orbB.contains x
            · have qy : orbB.contains y = false := by
                cases q : orbB.contains y
                · rfl
                · have hrx := orbitReach_trans ((hOrbB_con y).mp q) (orbitReach_symm hBijFA hxA hOrbXY)
                  rw [(hOrbB_con x).mpr hrx] at qx; cases qx
              rw [qy]; simp only [Bool.false_eq_true, ite_false]
              exact ch'.step_eq _ (hPhiMem x hxA) _ hsD' ((hColEqRest x hxA).trans hcx)
            · have qy : orbB.contains y = true :=
                (hOrbB_con y).mpr (orbitReach_trans ((hOrbB_con x).mp qx) hOrbXY)
              rw [qy]; rfl
          · exfalso; exact freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA hIntFst.1
          · exfalso; exact freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA hIntFst.2.1
          · have hfy : fD hEa = y := by unfold fD faceFn; rw [hsy]; rfl
            have hfa0 : fD a₀ = hEa := by unfold fD faceFn; rw [hsA]; rfl
            have hyOrbA : OrbitReach fA a₀ y :=
              (hOrbEq a₀ ha0A y hyA).mp ⟨2, by change fD (fD a₀) = y; rw [hfa0, hfy]⟩
            have hyNotB : orbB.contains y = false := by
              cases q : orbB.contains y
              · rfl
              · exact False.elim (hNotFA (orbitReach_trans hyOrbA (orbitReach_symm hBijFA hb0A ((hOrbB_con y).mp q))))
            rw [hfEa, hfA_eval y hyA, hyNotB]; simp only [Bool.false_eq_true, ite_false]
            rw [← hPhiB] at hsD'
            exact (ch'.step_eq _ (hPhiMem b₀ hb0A) _ hsD' (hc'AB.trans hv)).trans hkEqB0
          · have hfy : fD hEb = y := by unfold fD faceFn; rw [hsy]; rfl
            have hfb0 : fD b₀ = hEb := by unfold fD faceFn; rw [hsB]; rfl
            have hyOrbB : OrbitReach fA b₀ y :=
              (hOrbEq b₀ hb0A y hyA).mp ⟨2, by change fD (fD b₀) = y; rw [hfb0, hfy]⟩
            rw [hfEb, hfA_eval y hyA, (hOrbB_con y).mpr hyOrbB]; rfl
        · have hs' : faceStep (x1 :: x2 :: rest) hB1 = some hB2 := hsB1
          rw [hs'] at hsy; cases hsy; rw [hfB1, hfB2]
        · have hs' : faceStep (x1 :: x2 :: rest) hB2 = some hB1 := hsB2
          rw [hs'] at hsy; cases hsy; rw [hfB1, hfB2]
        · have h' : c hOppU = !v := hcOUV; rw [h', hv] at hcx; cases hcx
        · have h' : c hOppO = !v := hcOOV; rw [h', hv] at hcx; cases hcx
        · have hs' : faceStep (x1 :: x2 :: rest) a₀ = some hEa := hsA
          rw [hs'] at hsy; cases hsy; rw [hfEa, hfA0]
        · have hs' : faceStep (x1 :: x2 :: rest) b₀ = some hEb := hsB
          rw [hs'] at hsy; cases hsy; rw [hfEb, hfB0]
        · rw [← hColEqRest pU hpUA, hc'PU_PO.1, hv] at hcx; cases hcx
        · rw [← hColEqRest pO hpOA, hc'PU_PO.2, hv] at hcx; cases hcx
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        have hFstClass : ∀ h ∈ allHalfEdges D.xs, c h = true →
            (fIdD h = n + 1 → FaceReach D.xs hB1 h) ∧
            (fIdD h = n → FaceReach D.xs b₀ h) ∧
            (fIdD h < n → ∃ a ∈ A, ¬ OrbitReach fA b₀ a ∧ FaceReach D.xs a h ∧ ch'.fId (phi2 u1 u2 o1 o2 a) = fIdD h) := by
          intro h hm hch
          rcases hBlackA_or_ext h hm hch with hA | rfl | rfl | rfl | rfl
          · rw [hfA_eval h hA]
            cases q : orbB.contains h
            · simp only [Bool.false_eq_true, ite_false]
              have hlt := ch'.lt _ (hPhiMem h hA) ((hColEqRest h hA).trans hch)
              refine ⟨fun he => False.elim (by omega), fun he => False.elim (by omega), fun _ => ?_⟩
              exact ⟨h, hA, (fun hr => by rw [(hOrbB_con h).mpr hr] at q; cases q), .refl _, rfl⟩
            · simp only [ite_true]
              refine ⟨fun he => False.elim (by omega), fun _ => ?_, fun hlt => False.elim (by omega)⟩
              exact (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A)).mp
                ((hOrbEq b₀ hb0A h hA).mpr ((hOrbB_con h).mp q))
          · rw [hfB1]; exact ⟨fun _ => .refl _, fun he => False.elim (by omega), fun hlt => False.elim (by omega)⟩
          · rw [hfB2]; exact ⟨fun _ => .step hsB1 (.refl _), fun he => False.elim (by omega), fun hlt => False.elim (by omega)⟩
          · rw [hfEa]
            exact ⟨fun he => False.elim (by omega), fun he => False.elim (by omega),
              fun _ => ⟨a₀, ha0A, (fun hr => hNotFA (orbitReach_symm hBijFA hb0A hr)), .step hsA (.refl _), rfl⟩⟩
          · rw [hfEb]
            exact ⟨fun he => False.elim (by omega), fun _ => .step hsB (.refl _), fun hlt => False.elim (by omega)⟩
        have hC1 := hFstClass h₁ hm₁ hc₁
        have hC2 := hFstClass h₂ hm₂ hc₂
        dby_cases hN1 : fIdD h₁ = n + 1
        · exact (faceReach_symm D hV hB1Mem (hC1.1 hN1)).trans (hC2.1 (hfid.symm.trans hN1))
        · dby_cases hN : fIdD h₁ = n
          · exact (faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest b₀ hb0A) (hC1.2.1 hN)).trans
              (hC2.2.1 (hfid.symm.trans hN))
          · have hlt1 : fIdD h₁ < n := by
              have hlt := ch'.lt _ (hPhiMem a₀ ha0A) hv
              rcases hBlackA_or_ext h₁ hm₁ hc₁ with hA | rfl | rfl | rfl | rfl
              · rw [hfA_eval h₁ hA] at hN ⊢
                cases q : orbB.contains h₁
                · simp only [Bool.false_eq_true, ite_false]
                  exact ch'.lt _ (hPhiMem h₁ hA) ((hColEqRest h₁ hA).trans hc₁)
                · rw [q] at hN; exact False.elim (hN rfl)
              · rw [hfB1] at hN1; exact False.elim (hN1 rfl)
              · rw [hfB2] at hN1; exact False.elim (hN1 rfl)
              · rw [hfEa]; exact hkLt
              · rw [hfEb] at hN; exact False.elim (hN rfl)
            rcases hC1.2.2 hlt1 with ⟨a1, ha1, hnb1, hra1, hfid1⟩
            rcases hC2.2.2 (hfid ▸ hlt1) with ⟨a2, ha2, hnb2, hra2, hfid2⟩
            have hca1 : c' (phi2 u1 u2 o1 o2 a1) = true := by
              rw [hColEqRest a1 ha1]
              exact (coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1) hra1).symm.trans hc₁
            have hca2 : c' (phi2 u1 u2 o1 o2 a2) = true := by
              rw [hColEqRest a2 ha2]
              exact (coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a2 ha2) hra2).symm.trans hc₂
            have hrD' := ch'.distinct_faces _ (hPhiMem a1 ha1) _ (hPhiMem a2 ha2) hca1 hca2
              (hfid1.trans (hfid.trans hfid2.symm))
            have hrGA := (hOrbGA a1 ha1 a2 ha2).mpr hrD'
            rcases orbitReach_decidable hBijFA ha0A a1 with hInA1 | hNotA1
            · have hInGA2 : OrbitReach gA a₀ a2 :=
                orbitReach_trans ((hOrbsMerge a1).mpr (Or.inl hInA1)) hrGA
              rcases (hOrbsMerge a2).mp hInGA2 with hInA2 | hInB2
              · have hrFA := orbitReach_trans (orbitReach_symm hBijFA ha0A hInA1) hInA2
                have hrMid := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1)).mp
                  ((hOrbEq a1 ha1 a2 ha2).mpr hrFA)
                exact (faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1) hra1).trans (hrMid.trans hra2)
              · exact False.elim (hnb2 hInB2)
            · have hrFA := (hOrbsOther a1 ha1 hNotA1 hnb1 a2).mpr hrGA
              have hrMid := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1)).mp
                ((hOrbEq a1 ha1 a2 ha2).mpr hrFA)
              exact (faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1) hra1).trans (hrMid.trans hra2)
    }
    rcases hColSpec c ch hVal with ⟨_, _, hmu, _, _, _, _, _, _, _, hBlackQuad⟩
    rcases hBlackQuad (hcB1V.trans hv) with ⟨ε, hεPM, hQuad⟩
    have hQuad' : ∀ i j : Nat,
        crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
          ε * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD hEa then 1 else 0)) *
              ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD hEa then 1 else 0)) +
          (-ε) * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD hEb then 1 else 0)) *
                 ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD hEb then 1 else 0)) := hQuad
    have hεNe0 : ε ≠ 0 := by rcases hεPM with rfl | rfl <;> decide
    have hSwSelf : ∀ a x : Nat, swapIdx a a x = x := fun a x => by
      unfold swapIdx; dby_cases h : x = a; rw [ite_eq_left h, h]; rw [ite_eq_right h, ite_eq_right h]
    refine ⟨c, ch, hVal, (r2_black_glSig_from_merge hV c ch hVal c' ch' n (n + 1) k n ε rfl rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.ne_of_lt hkLt) hεNe0 hmu
      (fun i j => by have hq := hQuad' i j; rw [hfB1, hfEa, hfEb] at hq; exact hq)
      hColEqRest
      (fun h hh hch => by
        change fIdD h ≠ n + 1; rw [hfA_eval h hh]
        cases orbB.contains h
        · simp only [Bool.false_eq_true, ite_false]
          have hlt := ch'.lt _ (hPhiMem h hh) ((hColEqRest h hh).trans hch)
          omega
        · simp only [ite_true]; omega)
      (fun h hh hch => by
        dsimp only [ch]
        rw [hSwSelf (n + 1) n, hSwSelf (n + 1) k, hSwSelf n k, hSwSelf (n + 1) (fIdD h), hSwSelf n (fIdD h),
            hfA_eval h hh]
        cases q : orbB.contains h
        · simp only [Bool.false_eq_true, ite_false]
          have hlt := ch'.lt _ (hPhiMem h hh) ((hColEqRest h hh).trans hch)
          unfold mergeIdx; rw [ite_eq_right (Nat.ne_of_lt hlt)]
        · simp only [ite_true]; unfold mergeIdx; rw [ite_eq_left rfl]
          exact blackChart_faceReach hVal' ch' (hPhiMem a₀ ha0A) hv ((hOrbGA a₀ ha0A h hh).mp ((hOrbsMerge h).mpr (Or.inr ((hOrbB_con h).mp q)))))).symm⟩

/-! ## Section 3B: Case B (`o2 = u1`, `pat = P1 ∨ pat = P2` — Parallel Impossibility) -/

/-- A fixed point of `faceStep` only reaches itself under `FaceReach`. -/
theorem faceReach_fixed_point (xs : List Crossing) {x y : HalfEdge}
    (hfix : faceStep xs x = some x) (hr : FaceReach xs x y) : y = x := by
  induction hr with
  | refl => rfl
  | step h1 _ ih =>
    rw [hfix] at h1; cases h1; exact ih hfix

/-- **Case B Forward (`o2 = u1`, `P1 ∨ P2`):** Impossible — contradicts `ColoringValid D c`. -/
theorem r2_caseB_forward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (ho2u1 : o2 = u1)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (pat : R2Pat) (hPat : pat = .P1 ∨ pat = .P2)
    (hsA : let (_, _, _, _, a₀, hEa, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) a₀ = some hEa)
    (hsPU : let (_, _, hOppU, _, _, _, _, _, pU, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pU = some hOppU)
    (hsOU : let (_, _, hOppU, _, _, _, _, _, _, qU, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppU = some qU)
    (hColSpec : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        eta x2 c = -eta x1 c ∧ (eta x1 c = 1 ∨ eta x1 c = -1) ∧
        muTerm x1 c + muTerm x2 c = 0 ∧
        c hB2 = c hB1 ∧ c hEa = c hB1 ∧ c hEb = c hB1 ∧
        c hOppU = !(c hB1) ∧ c hOppO = !(c hB1) ∧ c qU = !(c hB1) ∧ c qO = !(c hB1) ∧
        (c hB1 = true →
          ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧ ∀ i j : Nat,
            let b0 := ch.fId hB1; let b1 := ch.fId hEa; let b2 := ch.fId hEb
            let v1 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b1 then 1 else 0)
            let v2 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b2 then 1 else 0)
            crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
            crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
              ε * v1 i * v1 j + (-ε) * v2 i * v2 j)) :
    False := by
  subst o2
  rcases hPat with rfl | rfl
  · rcases hColSpec c ch hVal with ⟨_, _, _, _, hcEa, _, _, _, hcqU, _, _⟩
    have hm : (u1, true) ∈ allHalfEdges (x1 :: x2 :: rest) := cwNextInList_mem_allHalfEdges _ _ _ hsOU
    have h1 := hVal.1 _ hm _ hsA
    rw [hcEa, hcqU] at h1
    cases q : c (eu, false) <;> rw [q] at h1 <;> cases h1
  · rcases hColSpec c ch hVal with ⟨_, _, _, _, hcEa, _, hcOU, _, _, _, _⟩
    have hm : (u1, false) ∈ allHalfEdges (x1 :: x2 :: rest) := cwNextInList_mem_allHalfEdges _ _ _ hsA
    have h1 := hVal.1 _ hm _ hsPU
    rw [hcOU, hcEa] at h1
    cases q : c (eu, true) <;> rw [q] at h1 <;> cases h1

/-- **Case B Backward (`o2 = u1`, `P1 ∨ P2`):** Impossible — cycle-count drop forces
    `FaceReach D'.xs (o1, true) (o1, false)`, contradicting `ColoringValid D' c'`. -/
theorem r2_caseB_backward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 = u1)
    (c' : HalfEdge → Bool)
    (hVal' : ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (pat : R2Pat) (hPat : pat = .P1 ∨ pat = .P2)
    (hExh : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ h ∈ allHalfEdges [x1, x2],
        h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO)
    (hB1Mem : (r2PatTuple eu eo u1 u2 o1 o2 pat).1 ∈ allHalfEdges (x1 :: x2 :: rest))
    (hsB1 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB1 = some hB2)
    (hsB2 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB2 = some hB1)
    (hsA : let (_, _, _, _, a₀, hEa, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) a₀ = some hEa)
    (hsB : let (_, _, _, _, _, _, b₀, hEb, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) b₀ = some hEb)
    (hsPU : let (_, _, hOppU, _, _, _, _, _, pU, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pU = some hOppU)
    (hsOU : let (_, _, hOppU, _, _, _, _, _, _, qU, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppU = some qU)
    (hsPO : let (_, _, _, hOppO, _, _, _, _, _, _, pO, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pO = some hOppO)
    (hsOO : let (_, _, _, hOppO, _, _, _, _, _, _, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppO = some qO) :
    False := by
  subst o2
  let D : Diagram := ⟨x1 :: x2 :: rest⟩
  let D' : Diagram := ⟨substCrossingList u1 o1 (substCrossingList u2 u1 rest)⟩
  let A := allHalfEdges rest
  let fD := faceFn D.xs
  let gA := gAOf rest u1 u2 o1 u1
  let p1 : HalfEdge := (o1, true)
  let p2 : HalfEdge := (u2, false)
  let fA := swapOut gA p1 p2
  have ⟨hBijGA, hCycGA, _, hOrbGA, hNonPort, _, hGA_C⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  have ⟨ho1tA, hu2fA, hu1fNA, hu1tNA, hgO1t, hgU2f⟩ := hGA_C rfl
  have hgO1t' : gA p1 = fD (u2, true) := hgO1t
  have hgU2f' : gA p2 = fD (o1, false) := hgU2f
  have hp12Ne : p1 ≠ p2 := fun h => hu2o1 (Prod.mk.inj h).1.symm
  have hFiltEq := filter_allHalfEdges_r2_rest hV
  have hfD_step : ∀ u v, faceStep (x1 :: x2 :: rest) u = some v → fD u = v := fun u v h => by
    unfold fD faceFn; rw [h]; rfl
  have hNA_x12 : ∀ h, h ∈ allHalfEdges [x1, x2] → h ∉ A := not_mem_rest_of_mem_x12 hV
  have hNotA_of_step : ∀ u v, faceStep (x1 :: x2 :: rest) u = some v →
      (v = (r2PatTuple eu eo u1 u2 o1 u1 pat).1 ∨ v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.1 ∨
       v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.1 ∨ v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.1 ∨
       v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.1 ∨ v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.1 ∨
       v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.1 ∨ v = (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.2.2) →
      v ∉ A := by
    intro u v _ hv
    have ⟨_, _, ⟨hu1NI, ho1NI, heuNI, heoNI⟩, ⟨hu2NO, ho2NO, heuNO, heoNO⟩⟩ := r2_arc_disjointness hV hBig
    intro hA
    have hm := (mem_allHalfEdges_iff_in_out rest v).mp hA
    rcases hPat with rfl | rfl <;> simp only [r2PatTuple] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [Bool.false_eq_true, ite_false, ite_true] at hm <;>
      first | exact heuNI hm | exact heoNI hm | exact heuNO hm | exact heoNO hm
            | exact ho1NI hm | exact hu2NO hm | exact hu1NI hm | exact ho2NO hm
  have hNonPortB : ∀ x ∈ A, x ≠ p1 → x ≠ p2 → (x.1, !x.2) ∈ A := by
    intro x hx hne1 hne2
    have hopp := valid_opp_mem_allHalfEdges D hV x (mem_allHalfEdges_of_rest x1 x2 rest x hx)
    rcases mem_allHalfEdges_r2_split x1 x2 rest _ hopp with hx12 | hr
    · exfalso
      have hE := hExh _ hx12
      rcases x with ⟨e, fl⟩
      have hEqOpp : ∀ e' fl', (e, !fl) = (e', fl') → (e, fl) = (e', !fl') := fun e' fl' hq => by
        have ⟨h1, h2⟩ := Prod.mk.inj hq
        exact Prod.ext h1 (by cases fl <;> cases fl' <;> first | rfl | exact Bool.noConfusion h2)
      rcases hPat with rfl | rfl <;> dsimp only at hE <;>
        rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
        have hxeq := hEqOpp _ _ hq <;> rw [hxeq] at hx hne1 hne2
      all_goals
        first
        | exact hne1 rfl
        | exact hne2 rfl
        | exact hu1fNA hx
        | exact hu1tNA hx
        | (have ⟨_, _, ⟨_, _, heuNI, heoNI⟩, ⟨_, _, heuNO, heoNO⟩⟩ := r2_arc_disjointness hV hBig;
           have hm := (mem_allHalfEdges_iff_in_out rest _).mp hx;
           dsimp only [Bool.false_eq_true, ite_false, ite_true] at hm;
           first | exact heuNI hm | exact heoNI hm | exact heuNO hm | exact heoNO hm)
    · exact hr
  have hfA_p1 : fA p1 = gA p2 := by unfold fA swapOut; rw [he_beq_refl]; rfl
  have hfA_p2 : fA p2 = gA p1 := by unfold fA swapOut; rw [he_beq_false_of_ne hp12Ne.symm, he_beq_refl]; rfl
  have hfA_eq : ∀ x, x ≠ p1 → x ≠ p2 → fA x = gA x := fun x h1 h2 => by
    unfold fA swapOut; rw [he_beq_false_of_ne h1, he_beq_false_of_ne h2]; rfl
  have hBijD := valid_faceFn_isBijOn D hV
  have hRet : ∀ x ∈ (allHalfEdges D.xs).filter (fun h => A.contains h),
      ∃ k, 1 ≤ k ∧ iter fD k x = fA x ∧ fA x ∈ (allHalfEdges D.xs).filter (fun h => A.contains h) ∧
      ∀ j, 1 ≤ j → j < k → iter fD j x ∉ (allHalfEdges D.xs).filter (fun h => A.contains h) := by
    rw [hFiltEq]; intro x hx
    dby_cases hx1 : x = p1
    · rw [hx1]
      refine ⟨4, by omega, ?_, hfA_p1.symm ▸ hBijGA.2.1 p2 hu2fA, fun j hj1 hjl => ?_⟩
      · rcases hPat with rfl | rfl
        · change fD (fD (fD (fD (o1, true)))) = fA p1
          rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsA, hfA_p1, hgU2f']
        · change fD (fD (fD (fD (o1, true)))) = fA p1
          rw [hfD_step _ _ hsA, hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfA_p1, hgU2f']
      · have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl <;> rcases hPat with rfl | rfl
        · change fD (o1, true) ∉ A; rw [hfD_step _ _ hsPU]
          exact hNotA_of_step _ _ hsPU (Or.inr (Or.inr (Or.inl rfl)))
        · change fD (o1, true) ∉ A; rw [hfD_step _ _ hsA]; exact hu1fNA
        · change fD (fD (o1, true)) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU]; exact hu1tNA
        · change fD (fD (o1, true)) ∉ A; rw [hfD_step _ _ hsA, hfD_step _ _ hsPU]
          exact hNotA_of_step _ _ hsPU (Or.inr (Or.inr (Or.inl rfl)))
        · change fD (fD (fD (o1, true))) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsA]
          exact hNotA_of_step _ _ hsA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · change fD (fD (fD (o1, true))) ∉ A; rw [hfD_step _ _ hsA, hfD_step _ _ hsPU, hfD_step _ _ hsOU]
          exact hNotA_of_step _ _ hsOU (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · dby_cases hx2 : x = p2
      · rw [hx2]
        refine ⟨4, by omega, ?_, hfA_p2.symm ▸ hBijGA.2.1 p1 ho1tA, fun j hj1 hjl => ?_⟩
        · rcases hPat with rfl | rfl
          · change fD (fD (fD (fD (u2, false)))) = fA p2
            rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsB, hfA_p2, hgO1t']
          · change fD (fD (fD (fD (u2, false)))) = fA p2
            rw [hfD_step _ _ hsB, hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfA_p2, hgO1t']
        · have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj123 with rfl | rfl | rfl <;> rcases hPat with rfl | rfl
          · change fD (u2, false) ∉ A; rw [hfD_step _ _ hsPO]
            exact hNotA_of_step _ _ hsPO (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · change fD (u2, false) ∉ A; rw [hfD_step _ _ hsB]; exact hu1tNA
          · change fD (fD (u2, false)) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO]; exact hu1fNA
          · change fD (fD (u2, false)) ∉ A; rw [hfD_step _ _ hsB, hfD_step _ _ hsPO]
            exact hNotA_of_step _ _ hsPO (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · change fD (fD (fD (u2, false))) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsB]
            exact hNotA_of_step _ _ hsB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · change fD (fD (fD (u2, false))) ∉ A; rw [hfD_step _ _ hsB, hfD_step _ _ hsPO, hfD_step _ _ hsOO]
            exact hNotA_of_step _ _ hsOO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · have hopp := hNonPortB x hx hx1 hx2
        have ⟨hgx, hfxA⟩ := hNonPort x hx hopp
        refine ⟨1, by omega, ?_, ?_, fun j hj1 hjl => False.elim (by omega)⟩
        · change fD x = fA x; rw [hfA_eq x hx1 hx2]; exact hgx.symm
        · rw [hfA_eq x hx1 hx2]; change gAOf rest u1 u2 o1 u1 x ∈ A; rw [hgx]; exact hfxA
  have ⟨hBijFA_f, hOrbEq_f⟩ := inducedReturn_spec (fun h => A.contains h) hBijD hRet
  have hBijFA : IsBijOn fA A := by rw [hFiltEq] at hBijFA_f; exact hBijFA_f
  have hInd1 := cycCount_induce_1 (fun h => A.contains h) hBijD hBijFA_f hB1Mem
    (fun a ha hr => by
      rw [hFiltEq] at ha
      rcases r2_twogon_orbit hsB1 hsB2 hr with rfl | rfl
      · exact hNotA_of_step _ _ hsB2 (Or.inl rfl) ha
      · exact hNotA_of_step _ _ hsB1 (Or.inr (Or.inl rfl)) ha)
    (fun x hx hNotB => by
      rw [hFiltEq]
      rcases mem_allHalfEdges_r2_split x1 x2 rest x hx with hx12 | hxA
      · rcases hPat with rfl | rfl
        · rcases hExh x hx12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hNotB (orbitReach_refl fD _))
          · exact False.elim (hNotB ⟨1, hfD_step _ _ hsB1⟩)
          · exact ⟨p1, ho1tA, ⟨1, hfD_step _ _ hsPU⟩⟩
          · exact ⟨p2, hu2fA, ⟨1, hfD_step _ _ hsPO⟩⟩
          · exact ⟨p1, ho1tA, ⟨3, by change fD (fD (fD (o1, true))) = (o1, false); rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsA]⟩⟩
          · exact ⟨p2, hu2fA, ⟨3, by change fD (fD (fD (u2, false))) = (u2, true); rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsB]⟩⟩
          · exact ⟨p1, ho1tA, ⟨2, by change fD (fD (o1, true)) = (u1, true); rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU]⟩⟩
          · exact ⟨p2, hu2fA, ⟨2, by change fD (fD (u2, false)) = (u1, false); rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO]⟩⟩
        · rcases hExh x hx12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hNotB (orbitReach_refl fD _))
          · exact False.elim (hNotB ⟨1, hfD_step _ _ hsB1⟩)
          · exact ⟨p1, ho1tA, ⟨2, by change fD (fD (o1, true)) = (eu, false); rw [hfD_step _ _ hsA, hfD_step _ _ hsPU]⟩⟩
          · exact ⟨p2, hu2fA, ⟨2, by change fD (fD (u2, false)) = (eo, true); rw [hfD_step _ _ hsB, hfD_step _ _ hsPO]⟩⟩
          · exact ⟨p1, ho1tA, ⟨1, hfD_step _ _ hsA⟩⟩
          · exact ⟨p2, hu2fA, ⟨1, hfD_step _ _ hsB⟩⟩
          · exact ⟨p1, ho1tA, ⟨3, by change fD (fD (fD (o1, true))) = (o1, false); rw [hfD_step _ _ hsA, hfD_step _ _ hsPU, hfD_step _ _ hsOU]⟩⟩
          · exact ⟨p2, hu2fA, ⟨3, by change fD (fD (fD (u2, false))) = (u2, true); rw [hfD_step _ _ hsB, hfD_step _ _ hsPO, hfD_step _ _ hsOO]⟩⟩
      · exact ⟨x, hxA, orbitReach_refl fD x⟩)
    hOrbEq_f
  rw [hFiltEq] at hInd1
  have hDrop := r2_faceCount_drop hV hV' hBig huNe hu2o1
  rw [faceCount_eq_cycCount D hV, hInd1, ← hCycGA] at hDrop
  change 1 + cycCount fA A = cycCount gA A + 2 at hDrop
  have hSwapBack : cycCount (swapOut fA p1 p2) A = cycCount gA A :=
    cycCount_congr_on (swapOut_isBijOn hBijFA ho1tA hu2fA) (fun x _ => swapOut_involutive gA p1 p2 x)
  have hCycDrop : cycCount (swapOut fA p1 p2) A + 1 = cycCount fA A := by rw [hSwapBack]; omega
  have ⟨_, hInSw⟩ := swapOut_of_cycCount_drop hBijFA ho1tA hu2fA hp12Ne hCycDrop
  have hInGA : OrbitReach gA p1 p2 := by
    rcases hInSw with ⟨k, hk⟩
    have hIterEq : ∀ m u, iter (swapOut fA p1 p2) m u = iter gA m u := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih => intro u; change iter (swapOut fA p1 p2) m' (swapOut fA p1 p2 u) = iter gA m' (gA u); rw [swapOut_involutive gA p1 p2 u, ih]
    exact ⟨k, (hIterEq k p1).symm.trans hk⟩
  have hReachD' := (hOrbGA p1 ho1tA p2 hu2fA).mp hInGA
  have hPhiP1 : phi2 u1 u2 o1 u1 p1 = (o1, true) := by
    unfold p1 phi2 mapHE sf2
    rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false]
    rw [nat_beq_false_of_ne hoNe]; rfl
  have hPhiP2 : phi2 u1 u2 o1 u1 p2 = (o1, false) := by
    unfold p2 phi2 mapHE sf2
    rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_refl_pure]
  rw [hPhiP1, hPhiP2] at hReachD'
  have ho1tMem : (o1, true) ∈ allHalfEdges D'.xs := by
    rw [← hPhiP1]; change phi2 u1 u2 o1 u1 p1 ∈ allHalfEdges (substCrossingList u1 o1 (substCrossingList u2 u1 rest))
    rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]; exact List.mem_map_of_mem ho1tA
  have ho1InD' : o1 ∈ inArcs D'.xs := by
    have hm : (o1, false) ∈ allHalfEdges D'.xs := by
      rw [← hPhiP2]; change phi2 u1 u2 o1 u1 p2 ∈ allHalfEdges (substCrossingList u1 o1 (substCrossingList u2 u1 rest))
      rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]; exact List.mem_map_of_mem hu2fA
    exact (mem_allHalfEdges_false_iff D'.xs o1).mp hm
  have hEqCol := coloringValid_faceReach hVal' ho1tMem hReachD'
  have hOppCol := hVal'.2 o1 ho1InD'
  rw [hEqCol] at hOppCol
  cases q : c' (o1, true) <;> rw [q] at hOppCol <;> cases hOppCol

/-! ## Section 3C: Case C (`o2 = u1`, `pat = P3 ∨ pat = P4` — Antiparallel 2-gon + 1-gon) -/

/-- **Case C Cycle Core (`o2 = u1`, `P3 ∨ P4`):**
    `gA` itself is the induced return map of `fD` on `A` (no transposition), and `b₀ = hEb`
    is a 1-gon fixed point of `faceStep D.xs`. -/
theorem r2_caseC_orbit_eq {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList u1 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 u1)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ u1) (hu2o1 : u2 ≠ o1)
    (pat : R2Pat) (hPat : pat = .P3 ∨ pat = .P4)
    (hExh : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 u1 pat
      ∀ h ∈ allHalfEdges [x1, x2],
        h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO)
    (hsA : let (_, _, _, _, a₀, hEa, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 u1 pat
      faceStep (x1 :: x2 :: rest) a₀ = some hEa)
    (hsPU : let (_, _, hOppU, _, _, _, _, _, pU, _, _, _) := r2PatTuple eu eo u1 u2 o1 u1 pat
      faceStep (x1 :: x2 :: rest) pU = some hOppU)
    (hsOU : let (_, _, hOppU, _, _, _, _, _, _, qU, _, _) := r2PatTuple eu eo u1 u2 o1 u1 pat
      faceStep (x1 :: x2 :: rest) hOppU = some qU)
    (hsPO : let (_, _, _, hOppO, _, _, _, _, _, _, pO, _) := r2PatTuple eu eo u1 u2 o1 u1 pat
      faceStep (x1 :: x2 :: rest) pO = some hOppO)
    (hsOO : let (_, _, _, hOppO, _, _, _, _, _, _, _, qO) := r2PatTuple eu eo u1 u2 o1 u1 pat
      faceStep (x1 :: x2 :: rest) hOppO = some qO) :
    ∀ h₁ ∈ allHalfEdges rest, ∀ h₂ ∈ allHalfEdges rest,
      OrbitReach (faceFn (x1 :: x2 :: rest)) h₁ h₂ ↔ OrbitReach (gAOf rest u1 u2 o1 u1) h₁ h₂ := by
  let A := allHalfEdges rest
  let fD := faceFn (x1 :: x2 :: rest)
  let gA := gAOf rest u1 u2 o1 u1
  have ⟨hBijGA, _, _, _, hNonPort, _, hGA_C⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  have ⟨ho1tA, hu2fA, hu1fNA, hu1tNA, hgO1t, hgU2f⟩ := hGA_C rfl
  have hgO1t' : gA (o1, true) = fD (u2, true) := hgO1t
  have hgU2f' : gA (u2, false) = fD (o1, false) := hgU2f
  have ⟨_, _, ⟨hu1NI, ho1NI, heuNI, heoNI⟩, ⟨hu2NO, ho2NO, heuNO, heoNO⟩⟩ := r2_arc_disjointness hV hBig
  have hFiltEq := filter_allHalfEdges_r2_rest hV
  have hfD_step : ∀ u v, faceStep (x1 :: x2 :: rest) u = some v → fD u = v := fun u v h => by
    unfold fD faceFn; rw [h]; rfl
  have hNA_mem : ∀ v : HalfEdge,
      (v = (eu, false) ∨ v = (eu, true) ∨ v = (eo, false) ∨ v = (eo, true) ∨
       v = (u1, false) ∨ v = (u1, true) ∨ v = (o1, false) ∨ v = (u2, true)) → v ∉ A := by
    intro v hv hA
    have hm := (mem_allHalfEdges_iff_in_out rest v).mp hA
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [Bool.false_eq_true, ite_false, ite_true] at hm
    · exact heuNI hm
    · exact heuNO hm
    · exact heoNI hm
    · exact heoNO hm
    · exact hu1NI hm
    · exact ho2NO hm
    · exact ho1NI hm
    · exact hu2NO hm
  have hNonPortC : ∀ x ∈ A, x ≠ (o1, true) → x ≠ (u2, false) → (x.1, !x.2) ∈ A := by
    intro x hx hne1 hne2
    have hopp := valid_opp_mem_allHalfEdges ⟨x1 :: x2 :: rest⟩ hV x (mem_allHalfEdges_of_rest x1 x2 rest x hx)
    rcases mem_allHalfEdges_r2_split x1 x2 rest _ hopp with hx12 | hr
    · exfalso
      have hE := hExh _ hx12
      rcases x with ⟨e, fl⟩
      have hEqOpp : ∀ e' fl', (e, !fl) = (e', fl') → (e, fl) = (e', !fl') := fun e' fl' hq => by
        have ⟨h1, h2⟩ := Prod.mk.inj hq
        exact Prod.ext h1 (by cases fl <;> cases fl' <;> first | rfl | exact Bool.noConfusion h2)
      rcases hPat with rfl | rfl <;> dsimp only at hE <;>
        rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
        have hxeq := hEqOpp _ _ hq <;> rw [hxeq] at hx hne1 hne2
      all_goals
        first
        | exact hne1 rfl
        | exact hne2 rfl
        | exact hNA_mem _ (Or.inl rfl) hx
        | exact hNA_mem _ (Or.inr (Or.inl rfl)) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inl rfl))) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hx
        | exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) hx
    · exact hr
  have hBijD := valid_faceFn_isBijOn ⟨x1 :: x2 :: rest⟩ hV
  have hRet : ∀ x ∈ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h),
      ∃ k, 1 ≤ k ∧ iter fD k x = gA x ∧ gA x ∈ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h) ∧
      ∀ j, 1 ≤ j → j < k → iter fD j x ∉ (allHalfEdges (x1 :: x2 :: rest)).filter (fun h => A.contains h) := by
    rw [hFiltEq]; intro x hx
    dby_cases hx1 : x = (o1, true)
    · rw [hx1]
      rcases hPat with rfl | rfl
      ·
        refine ⟨5, by omega, ?_, hBijGA.2.1 _ ho1tA, fun j hj1 hjl => ?_⟩
        · change fD (fD (fD (fD (fD (o1, true))))) = gA (o1, true)
          rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsPO, hfD_step _ _ hsOO, hgO1t']
        · have hj14 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases hj14 with rfl | rfl | rfl | rfl
          · change fD (o1, true) ∉ A; rw [hfD_step _ _ hsPU]; exact hNA_mem _ (Or.inl rfl)
          · change fD (fD (o1, true)) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU]; exact hu1tNA
          · change fD (fD (fD (o1, true))) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsPO]
            exact hNA_mem _ (Or.inr (Or.inr (Or.inl rfl)))
          · change fD (fD (fD (fD (o1, true)))) ∉ A; rw [hfD_step _ _ hsPU, hfD_step _ _ hsOU, hfD_step _ _ hsPO, hfD_step _ _ hsOO]
            exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      ·
        refine ⟨2, by omega, ?_, hBijGA.2.1 _ ho1tA, fun j hj1 hjl => ?_⟩
        · change fD (fD (o1, true)) = gA (o1, true); rw [hfD_step _ _ hsA, hgO1t']
        · have hj1' : j = 1 := by omega
          subst hj1'
          change fD (o1, true) ∉ A; rw [hfD_step _ _ hsA]
          exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · dby_cases hx2 : x = (u2, false)
      · rw [hx2]
        rcases hPat with rfl | rfl
        ·
          refine ⟨2, by omega, ?_, hBijGA.2.1 _ hu2fA, fun j hj1 hjl => ?_⟩
          · change fD (fD (u2, false)) = gA (u2, false); rw [hfD_step _ _ hsA, hgU2f']
          · have hj1' : j = 1 := by omega
            subst hj1'
            change fD (u2, false) ∉ A; rw [hfD_step _ _ hsA]
            exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        ·
          refine ⟨5, by omega, ?_, hBijGA.2.1 _ hu2fA, fun j hj1 hjl => ?_⟩
          · change fD (fD (fD (fD (fD (u2, false))))) = gA (u2, false)
            rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsPU, hfD_step _ _ hsOU, hgU2f']
          · have hj14 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hj14 with rfl | rfl | rfl | rfl
            · change fD (u2, false) ∉ A; rw [hfD_step _ _ hsPO]
              exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · change fD (fD (u2, false)) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO]; exact hu1fNA
            · change fD (fD (fD (u2, false))) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsPU]
              exact hNA_mem _ (Or.inr (Or.inl rfl))
            · change fD (fD (fD (fD (u2, false)))) ∉ A; rw [hfD_step _ _ hsPO, hfD_step _ _ hsOO, hfD_step _ _ hsPU, hfD_step _ _ hsOU]
              exact hNA_mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · have hopp := hNonPortC x hx hx1 hx2
        have ⟨hgx, hfxA⟩ := hNonPort x hx hopp
        refine ⟨1, by omega, ?_, ?_, fun j hj1 hjl => False.elim (by omega)⟩
        · change fD x = gA x; exact hgx.symm
        · change gAOf rest u1 u2 o1 u1 x ∈ A; rw [hgx]; exact hfxA
  have ⟨_, hOrbEq_f⟩ := inducedReturn_spec (fun h => A.contains h) hBijD hRet
  rw [hFiltEq] at hOrbEq_f
  exact hOrbEq_f

/-- **Case C Forward (`o2 = u1`, `P3 ∨ P4`):** Full constructive transport `(c, ch) ↦ (c', ch')`. -/
theorem r2_caseC_forward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 = u1)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c)
    (pat : R2Pat) (hPat : pat = .P3 ∨ pat = .P4)
    (hExh : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ h ∈ allHalfEdges [x1, x2],
        h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO)
    (hB1Mem : (r2PatTuple eu eo u1 u2 o1 o2 pat).1 ∈ allHalfEdges (x1 :: x2 :: rest))
    (hsB1 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB1 = some hB2)
    (hsB2 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB2 = some hB1)
    (hsA : let (_, _, _, _, a₀, hEa, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) a₀ = some hEa)
    (hsB : let (_, _, _, _, _, _, b₀, hEb, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) b₀ = some hEb)
    (hsPU : let (_, _, hOppU, _, _, _, _, _, pU, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pU = some hOppU)
    (hsOU : let (_, _, hOppU, _, _, _, _, _, _, qU, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppU = some qU)
    (hsPO : let (_, _, _, hOppO, _, _, _, _, _, _, pO, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pO = some hOppO)
    (hsOO : let (_, _, _, hOppO, _, _, _, _, _, _, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppO = some qO)
    (hColSpec : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        eta x2 c = -eta x1 c ∧ (eta x1 c = 1 ∨ eta x1 c = -1) ∧
        muTerm x1 c + muTerm x2 c = 0 ∧
        c hB2 = c hB1 ∧ c hEa = c hB1 ∧ c hEb = c hB1 ∧
        c hOppU = !(c hB1) ∧ c hOppO = !(c hB1) ∧ c qU = !(c hB1) ∧ c qO = !(c hB1) ∧
        (c hB1 = true →
          ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧ ∀ i j : Nat,
            let b0 := ch.fId hB1; let b1 := ch.fId hEa; let b2 := ch.fId hEb
            let v1 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b1 then 1 else 0)
            let v2 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b2 then 1 else 0)
            crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
            crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
              ε * v1 i * v1 j + (-ε) * v2 i * v2 j)) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
      ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ∧
      chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
        chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch := by
  subst o2
  let D : Diagram := ⟨x1 :: x2 :: rest⟩
  let D' : Diagram := ⟨substCrossingList u1 o1 (substCrossingList u2 u1 rest)⟩
  let A := allHalfEdges rest
  let gA := gAOf rest u1 u2 o1 u1
  let hB1 := (r2PatTuple eu eo u1 u2 o1 u1 pat).1
  let hB2 := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.1
  let hOppU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.1
  let hOppO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.1
  let a₀ := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.1
  let hEa := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.1
  let b₀ := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.1
  let hEb := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.1
  let pU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.1
  let qU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.1
  let pO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.2.1
  let qO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.2.2
  have hOrbEq := r2_caseC_orbit_eq hV hV' hBig huNe hoNe hu2o1 pat hPat hExh hsA hsPU hsOU hsPO hsOO
  have hsB1 : faceStep D.xs hB1 = some hB2 := hsB1
  have hsB2 : faceStep D.xs hB2 = some hB1 := hsB2
  have hsA : faceStep D.xs a₀ = some hEa := hsA
  have hsB : faceStep D.xs b₀ = some hEb := hsB
  have hB0EqEb : hEb = b₀ := by rcases hPat with rfl | rfl <;> rfl
  have hsBFix : faceStep D.xs b₀ = some b₀ := by rw [hB0EqEb] at hsB; exact hsB
  have ⟨hBijGA, _, hConjGA, hOrbGA, _, _, hGA_C⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  have ⟨ho1tA, hu2fA, hu1fNA, hu1tNA, _, _⟩ := hGA_C rfl
  rcases hColSpec c ch hVal with ⟨_, _, hmu, _, hcEa, hcEb, hcOU, hcOO, _, _, hBlackQuad⟩
  have hColEqGA : ∀ h ∈ A, c (gA h) = c h := fun h hh => by
    have hrf : FaceReach D.xs h (gA h) :=
      (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest h hh)).mp
        ((hOrbEq h hh (gA h) (hBijGA.2.1 h hh)).mpr ⟨1, rfl⟩)
    exact coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest h hh) hrf
  let c' : HalfEdge → Bool := fun u => c (inv2 u1 u2 o1 u1 u)
  have hColEqRest : ∀ h ∈ A, c' (phi2 u1 u2 o1 u1 h) = c h := fun h hh => by
    dsimp only [c']; rw [inv2_phi2_rest hV hBig h hh]
  have hO1Opp : c (o1, true) = !(c (u2, false)) := by
    have hcA0 : c a₀ = c hB1 := by
      have ha0A : a₀ ∈ A := by rcases hPat with rfl | rfl; exact hu2fA; exact ho1tA
      exact (hVal.1 _ (mem_allHalfEdges_of_rest x1 x2 rest a₀ ha0A) _ hsA).symm.trans hcEa
    rcases hPat with rfl | rfl
    · have h1 : c (o1, true) = !(c (eu, true)) :=
        (hVal.1 _ (mem_allHalfEdges_of_rest x1 x2 rest _ ho1tA) _ hsPU).symm.trans hcOU
      have h2 : c (u2, false) = c (eu, true) := hcA0
      rw [h1, h2]
    · have h1 : c (u2, false) = !(c (eu, false)) :=
        (hVal.1 _ (mem_allHalfEdges_of_rest x1 x2 rest _ hu2fA) _ hsPO).symm.trans hcOO
      have h2 : c (o1, true) = c (eu, false) := hcA0
      rw [h2, h1]; cases c (eu, false) <;> rfl
  have hVal' : ColoringValid D' c' := by
    refine ⟨?_, ?_⟩
    · intro u hmu v hsv
      have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
      have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
      have hvEq : v = phi2 u1 u2 o1 u1 (gA (inv2 u1 u2 o1 u1 u)) := by
        rw [← hfg, ← hPhiU, ← hConjGA _ huRest, hPhiU]
      rw [hvEq, hColEqRest _ (hBijGA.2.1 _ huRest)]
      exact hColEqGA _ huRest
    · intro e he
      unfold c' inv2; rw [nat_beq_refl_pure]; simp only [ite_true, Bool.false_eq_true, ite_false]
      dby_cases heo1 : e = o1
      · rw [heo1, nat_beq_refl_pure]; simp only [ite_true]; exact hO1Opp
      · rw [nat_beq_false_of_ne heo1]; simp only [Bool.false_eq_true, ite_false]
        have hmemF : (e, false) ∈ allHalfEdges D'.xs := (mem_allHalfEdges_false_iff D'.xs e).mpr he
        have hinv := (inv2_mem_and_phi2 hV hBig (e, false) hmemF).1
        have hinvEq : inv2 u1 u2 o1 u1 (e, false) = (e, false) := by
          unfold inv2; rw [nat_beq_refl_pure, nat_beq_false_of_ne heo1]; rfl
        rw [hinvEq] at hinv
        exact hVal.2 e ((mem_allHalfEdges_false_iff D.xs e).mp (mem_allHalfEdges_of_rest x1 x2 rest _ hinv))
  cases hcb : c hB1
  ·
    let ch' : BlackChart D' c' := {
      m := ch.m
      fId := fun u => ch.fId (inv2 u1 u2 o1 u1 u)
      lt := fun u hmu hcu =>
        ch.lt _ (mem_allHalfEdges_of_rest x1 x2 rest _ (inv2_mem_and_phi2 hV hBig u hmu).1) hcu
      step_eq := fun u hmu v hsv hcu => by
        have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
        have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
        have hvInv : inv2 u1 u2 o1 u1 v = gA (inv2 u1 u2 o1 u1 u) := by
          unfold gA gAOf; rw [hPhiU]; exact congrArg (inv2 u1 u2 o1 u1) hfg.symm
        rw [hvInv]
        have hrf : FaceReach D.xs (inv2 u1 u2 o1 u1 u) (gA (inv2 u1 u2 o1 u1 u)) :=
          (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ huRest)).mp
            ((hOrbEq _ huRest _ (hBijGA.2.1 _ huRest)).mpr ⟨1, rfl⟩)
        exact blackChart_faceReach hVal ch (mem_allHalfEdges_of_rest x1 x2 rest _ huRest) hcu hrf
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hc₁ hc₂ hfid => by
        have ⟨h1A, hPhi1⟩ := inv2_mem_and_phi2 hV hBig u₁ hm₁
        have ⟨h2A, hPhi2⟩ := inv2_mem_and_phi2 hV hBig u₂ hm₂
        have hrD := ch.distinct_faces _ (mem_allHalfEdges_of_rest x1 x2 rest _ h1A) _
          (mem_allHalfEdges_of_rest x1 x2 rest _ h2A) hc₁ hc₂ hfid
        have hrGA := (hOrbEq _ h1A _ h2A).mp
          ((orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ h1A)).mpr hrD)
        rw [← hPhi1, ← hPhi2]
        exact (hOrbGA _ h1A _ h2A).mp hrGA
    }
    refine ⟨c', ch', hVal', r2_white_glSig_from_rest hV hBig c ch hVal c' ch' rfl hColEqRest
      (fun h hh _ => by dsimp only [ch']; rw [inv2_phi2_rest hV hBig h hh]) ?_⟩
    intro xB1 xB2 hx1 hx2 hxs1 _
    have hEU_only : xB1 = hB1 ∨ xB1 = hOppU := by
      rcases xB1 with ⟨e, fl⟩; dsimp only at hx1; subst hx1
      rcases hPat with rfl | rfl <;> dsimp only [hB1, hOppU, r2PatTuple] <;> cases fl <;> simp
    rcases hEU_only with rfl | rfl
    · exact hcb
    · have hsOU' : faceStep D.xs hOppU = some qU := hsOU
      rw [hsOU'] at hxs1; cases hxs1
      have ⟨⟨_, _, hu1eo, _, _, _⟩, _⟩ := r2_arc_disjointness hV hBig
      rcases hPat with rfl | rfl
      · exact False.elim (hu1eo hx2)
      · have ⟨⟨_, _, _, _, ho1eo, _⟩, _⟩ := r2_arc_disjointness hV hBig
        exact False.elim (ho1eo hx2)
  ·
    rcases hBlackQuad hcb with ⟨ε, hεPM, hQuad⟩
    have hεNe0 : ε ≠ 0 := by rcases hεPM with rfl | rfl <;> decide
    have hb0Mem : b₀ ∈ allHalfEdges D.xs := cwNextInList_mem_allHalfEdges _ _ _ hsBFix
    have hEaMem : hEa ∈ allHalfEdges D.xs := cwNextInList_mem_allHalfEdges _ _ _ hsA
    let b0 := ch.fId hB1
    let b1 := ch.fId hEa
    let b2 := ch.fId b₀
    have hcEaT : c hEa = true := hcEa.trans hcb
    have hcB0T : c b₀ = true := by
      have h1 : c b₀ = c hB1 := by rw [← hB0EqEb]; exact hcEb
      exact h1.trans hcb
    have hb0Lt : b0 < ch.m := ch.lt _ hB1Mem hcb
    have hb1Lt : b1 < ch.m := ch.lt _ hEaMem hcEaT
    have hb2Lt : b2 < ch.m := ch.lt _ hb0Mem hcB0T
    have hNotEqB0 : ∀ x ∈ allHalfEdges D.xs, c x = true → x ≠ hB1 → x ≠ hB2 → ch.fId x ≠ b0 := by
      intro x hmx hcx hne1 hne2 heq
      have hr := ch.distinct_faces _ hB1Mem _ hmx hcb hcx heq.symm
      have horb := (orbitReach_iff_faceReach D hV hB1Mem).mpr hr
      rcases r2_twogon_orbit hsB1 hsB2 horb with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl
    have hNotEqB2 : ∀ x ∈ allHalfEdges D.xs, c x = true → x ≠ b₀ → ch.fId x ≠ b2 := by
      intro x hmx hcx hne heq
      have hr := ch.distinct_faces _ hb0Mem _ hmx hcB0T hcx heq.symm
      exact hne (faceReach_fixed_point D.xs hsBFix hr)
    have ⟨⟨hu1o1, hu1eu, hu1eo, ho1eu, ho1eo, _⟩, ⟨_, hu2eu, hu2eo, _, _⟩, ⟨_, _, heuNI, heoNI⟩, ⟨_, _, heuNO, heoNO⟩⟩ :=
      r2_arc_disjointness hV hBig
    have hb1Ne0 : b1 ≠ b0 := hNotEqB0 hEa hEaMem hcEaT
      (fun h => by rcases hPat with rfl | rfl; exact ho1eu (Prod.mk.inj h).1; exact hu2eu (Prod.mk.inj h).1)
      (fun h => by rcases hPat with rfl | rfl; exact ho1eo (Prod.mk.inj h).1; exact hu2eo (Prod.mk.inj h).1)
    have hb2Ne0 : b2 ≠ b0 := hNotEqB0 b₀ hb0Mem hcB0T
      (fun h => by rcases hPat with rfl | rfl <;> exact hu1eu (Prod.mk.inj h).1)
      (fun h => by rcases hPat with rfl | rfl <;> exact hu1eo (Prod.mk.inj h).1)
    have hb1Ne2 : b1 ≠ b2 := hNotEqB2 hEa hEaMem hcEaT
      (fun h => by rcases hPat with rfl | rfl; exact hu1o1 (Prod.mk.inj h).1.symm; exact huNe (Prod.mk.inj h).1.symm)
    have hNoB0Rest : ∀ h ∈ A, c h = true → ch.fId h ≠ b0 := fun h hh hch =>
      hNotEqB0 h (mem_allHalfEdges_of_rest x1 x2 rest h hh) hch
        (fun heq => by
          rw [heq] at hh; have hm := (mem_allHalfEdges_iff_in_out rest _).mp hh
          rcases hPat with rfl | rfl <;> dsimp only [hB1, r2PatTuple, Bool.false_eq_true, ite_false, ite_true] at hm
          · exact heuNO hm
          · exact heuNI hm)
        (fun heq => by
          rw [heq] at hh; have hm := (mem_allHalfEdges_iff_in_out rest _).mp hh
          rcases hPat with rfl | rfl <;> dsimp only [hB2, r2PatTuple, Bool.false_eq_true, ite_false, ite_true] at hm
          · exact heoNO hm
          · exact heoNI hm)
    have hNoB2Rest : ∀ h ∈ A, c h = true → ch.fId h ≠ b2 := fun h hh hch =>
      hNotEqB2 h (mem_allHalfEdges_of_rest x1 x2 rest h hh) hch
        (fun heq => by rw [heq] at hh; rcases hPat with rfl | rfl; exact hu1fNA hh; exact hu1tNA hh)
    have hmGe2 : 2 ≤ ch.m := by
      have h3 : ∀ a b c m : Nat, a < m → b < m → c < m → a ≠ b → a ≠ c → b ≠ c → 2 ≤ m := by
        intro a b c m ha hb hc hab hac hbc; omega
      exact h3 b0 b1 b2 ch.m hb0Lt hb1Lt hb2Lt hb1Ne0.symm hb2Ne0.symm hb1Ne2
    let n := ch.m - 2
    have hmn : ch.m = n + 2 := by omega
    let perm : Nat → Nat := fun x => swapIdx (swapIdx b0 (n + 1) b2) n (swapIdx b0 (n + 1) x)
    have hSwapInj : ∀ a b x y : Nat, swapIdx a b x = swapIdx a b y → x = y := fun a b x y h => by
      rw [← swapIdx_involutive a b x, ← swapIdx_involutive a b y, h]
    have hPermInj : ∀ x y, perm x = perm y → x = y := fun x y h =>
      hSwapInj b0 (n + 1) _ _ (hSwapInj _ n _ _ h)
    have hPermLt : ∀ x, x < n + 2 → x ≠ b0 → x ≠ b2 → perm x < n := fun x hx h0 h2 => by
      have h1 : swapIdx b0 (n + 1) x < n + 1 := by
        unfold swapIdx; dby_cases hxb : x = b0
        · exact False.elim (h0 hxb)
        · rw [ite_eq_right hxb]; dby_cases hxn : x = n + 1
          · rw [ite_eq_left hxn]; omega
          · rw [ite_eq_right hxn]; omega
      have hne : swapIdx b0 (n + 1) x ≠ swapIdx b0 (n + 1) b2 := fun h => h2 (hSwapInj b0 (n + 1) _ _ h)
      have hb2'Lt : swapIdx b0 (n + 1) b2 < n + 1 := by
        unfold swapIdx; rw [ite_eq_right hb2Ne0]
        dby_cases h2n : b2 = n + 1
        · rw [ite_eq_left h2n]; omega
        · rw [ite_eq_right h2n]; omega
      have hOuter : ∀ a y : Nat, a < n + 1 → y < n + 1 → y ≠ a → swapIdx a n y < n := fun a y ha hy hne => by
        unfold swapIdx; rw [ite_eq_right hne]
        dby_cases hyn : y = n
        · rw [ite_eq_left hyn]; omega
        · rw [ite_eq_right hyn]; omega
      exact hOuter _ _ hb2'Lt h1 hne
    let ch' : BlackChart D' c' := {
      m := n
      fId := fun u => perm (ch.fId (inv2 u1 u2 o1 u1 u))
      lt := fun u hmu hcu => by
        have huA := (inv2_mem_and_phi2 hV hBig u hmu).1
        exact hPermLt _ (hmn ▸ ch.lt _ (mem_allHalfEdges_of_rest x1 x2 rest _ huA) hcu)
          (hNoB0Rest _ huA hcu) (hNoB2Rest _ huA hcu)
      step_eq := fun u hmu v hsv hcu => by
        have ⟨huRest, hPhiU⟩ := inv2_mem_and_phi2 hV hBig u hmu
        have hfg : faceFn D'.xs u = v := by unfold faceFn; rw [hsv]; rfl
        have hvInv : inv2 u1 u2 o1 u1 v = gA (inv2 u1 u2 o1 u1 u) := by
          unfold gA gAOf; rw [hPhiU]; exact congrArg (inv2 u1 u2 o1 u1) hfg.symm
        rw [hvInv]
        have hrf : FaceReach D.xs (inv2 u1 u2 o1 u1 u) (gA (inv2 u1 u2 o1 u1 u)) :=
          (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ huRest)).mp
            ((hOrbEq _ huRest _ (hBijGA.2.1 _ huRest)).mpr ⟨1, rfl⟩)
        exact congrArg perm (blackChart_faceReach hVal ch (mem_allHalfEdges_of_rest x1 x2 rest _ huRest) hcu hrf)
      distinct_faces := fun u₁ hm₁ u₂ hm₂ hc₁ hc₂ hfid => by
        have ⟨h1A, hPhi1⟩ := inv2_mem_and_phi2 hV hBig u₁ hm₁
        have ⟨h2A, hPhi2⟩ := inv2_mem_and_phi2 hV hBig u₂ hm₂
        have hrD := ch.distinct_faces _ (mem_allHalfEdges_of_rest x1 x2 rest _ h1A) _
          (mem_allHalfEdges_of_rest x1 x2 rest _ h2A) hc₁ hc₂ (hPermInj _ _ hfid)
        have hrGA := (hOrbEq _ h1A _ h2A).mp
          ((orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ h1A)).mpr hrD)
        rw [← hPhi1, ← hPhi2]
        exact (hOrbGA _ h1A _ h2A).mp hrGA
    }
    have hQuad' : ∀ i j : Nat,
        crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
          ε * ((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0)) *
              ((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0)) +
          (-ε) * ((if i = b0 then (1 : Int) else 0) - (if i = b2 then 1 else 0)) *
                 ((if j = b0 then 1 else 0) - (if j = b2 then 1 else 0)) := fun i j => by
      have hq : crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
          ε * ((if i = b0 then (1 : Int) else 0) - (if i = b1 then 1 else 0)) *
              ((if j = b0 then 1 else 0) - (if j = b1 then 1 else 0)) +
          (-ε) * ((if i = b0 then (1 : Int) else 0) - (if i = ch.fId hEb then 1 else 0)) *
                 ((if j = b0 then 1 else 0) - (if j = ch.fId hEb then 1 else 0)) := hQuad i j
      rw [hB0EqEb] at hq; exact hq
    refine ⟨c', ch', hVal', r2_black_glSig_from_merge hV c ch hVal c' ch' n b0 b1 b2 ε hmn rfl
      (hmn ▸ hb0Lt) (hmn ▸ hb1Lt) (hmn ▸ hb2Lt) hb1Ne0 hb2Ne0 hb1Ne2 hεNe0 hmu hQuad' hColEqRest hNoB0Rest
      (fun h hh hch => by
        dsimp only [ch']
        rw [inv2_phi2_rest hV hBig h hh]
        have hlt := hPermLt _ (hmn ▸ ch.lt _ (mem_allHalfEdges_of_rest x1 x2 rest h hh) hch)
          (hNoB0Rest h hh hch) (hNoB2Rest h hh hch)
        unfold mergeIdx; exact (ite_eq_right (Nat.ne_of_lt hlt)).symm)⟩

/-- **Case C Backward (`o2 = u1`, `P3 ∨ P4`):** Full constructive lift `(c', ch') ↦ (c, ch)`. -/
theorem r2_caseC_backward {x1 x2 : Crossing} {rest : List Crossing} {eu eo u1 u2 o1 o2 : Nat}
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1) (ho2u1 : o2 = u1)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (hVal' : ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (pat : R2Pat) (hPat : pat = .P3 ∨ pat = .P4)
    (hExh : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ h ∈ allHalfEdges [x1, x2],
        h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO)
    (hB1Mem : (r2PatTuple eu eo u1 u2 o1 o2 pat).1 ∈ allHalfEdges (x1 :: x2 :: rest))
    (hsB1 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB1 = some hB2)
    (hsB2 : let (hB1, hB2, _, _, _, _, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hB2 = some hB1)
    (hsA : let (_, _, _, _, a₀, hEa, _, _, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) a₀ = some hEa)
    (hsB : let (_, _, _, _, _, _, b₀, hEb, _, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) b₀ = some hEb)
    (hsPU : let (_, _, hOppU, _, _, _, _, _, pU, _, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pU = some hOppU)
    (hsOU : let (_, _, hOppU, _, _, _, _, _, _, qU, _, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppU = some qU)
    (hsPO : let (_, _, _, hOppO, _, _, _, _, _, _, pO, _) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) pO = some hOppO)
    (hsOO : let (_, _, _, hOppO, _, _, _, _, _, _, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      faceStep (x1 :: x2 :: rest) hOppO = some qO)
    (hColSpec : let (hB1, hB2, hOppU, hOppO, _, hEa, _, hEb, _, qU, _, qO) := r2PatTuple eu eo u1 u2 o1 o2 pat
      ∀ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
        ColoringValid ⟨x1 :: x2 :: rest⟩ c →
        eta x2 c = -eta x1 c ∧ (eta x1 c = 1 ∨ eta x1 c = -1) ∧
        muTerm x1 c + muTerm x2 c = 0 ∧
        c hB2 = c hB1 ∧ c hEa = c hB1 ∧ c hEb = c hB1 ∧
        c hOppU = !(c hB1) ∧ c hOppO = !(c hB1) ∧ c qU = !(c hB1) ∧ c qO = !(c hB1) ∧
        (c hB1 = true →
          ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧ ∀ i j : Nat,
            let b0 := ch.fId hB1; let b1 := ch.fId hEa; let b2 := ch.fId hEb
            let v1 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b1 then 1 else 0)
            let v2 := fun a => (if a = b0 then (1 : Int) else 0) - (if a = b2 then 1 else 0)
            crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
            crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
              ε * v1 i * v1 j + (-ε) * v2 i * v2 j)) :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
      ColoringValid ⟨x1 :: x2 :: rest⟩ c ∧
      chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch =
        chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' := by
  subst o2
  let D : Diagram := ⟨x1 :: x2 :: rest⟩
  let D' : Diagram := ⟨substCrossingList u1 o1 (substCrossingList u2 u1 rest)⟩
  let A := allHalfEdges rest
  let gA := gAOf rest u1 u2 o1 u1
  let hB1 := (r2PatTuple eu eo u1 u2 o1 u1 pat).1
  let hB2 := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.1
  let hOppU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.1
  let hOppO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.1
  let a₀ := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.1
  let hEa := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.1
  let b₀ := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.1
  let hEb := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.1
  let pU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.1
  let qU := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.1
  let pO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.2.1
  let qO := (r2PatTuple eu eo u1 u2 o1 u1 pat).2.2.2.2.2.2.2.2.2.2.2
  have hOrbEq := r2_caseC_orbit_eq hV hV' hBig huNe hoNe hu2o1 pat hPat hExh hsA hsPU hsOU hsPO hsOO
  have hExh : ∀ h ∈ allHalfEdges [x1, x2],
      h = hB1 ∨ h = hB2 ∨ h = hOppU ∨ h = hOppO ∨ h = hEa ∨ h = hEb ∨ h = qU ∨ h = qO := hExh
  have hsB1 : faceStep D.xs hB1 = some hB2 := hsB1
  have hsB2 : faceStep D.xs hB2 = some hB1 := hsB2
  have hsA : faceStep D.xs a₀ = some hEa := hsA
  have hsB : faceStep D.xs b₀ = some hEb := hsB
  have hsPU : faceStep D.xs pU = some hOppU := hsPU
  have hsOU : faceStep D.xs hOppU = some qU := hsOU
  have hsPO : faceStep D.xs pO = some hOppO := hsPO
  have hsOO : faceStep D.xs hOppO = some qO := hsOO
  have hB0EqEb : hEb = b₀ := by rcases hPat with rfl | rfl <;> rfl
  have hsBFix : faceStep D.xs b₀ = some b₀ := by rw [hB0EqEb] at hsB; exact hsB
  let qMid : HalfEdge := (u1, !b₀.2)
  let pOther : HalfEdge := match pat with | .P3 => (o1, true) | _ => (u2, false)
  let qEnd : HalfEdge := match pat with | .P3 => (u2, true) | _ => (o1, false)
  have ⟨hBijGA, _, _, hOrbGA, _, _, hGA_C⟩ := r2_gA_bridge hV hV' hBig huNe hoNe hu2o1
  have ⟨ho1tA, hu2fA, hu1fNA, hu1tNA, _, _⟩ := hGA_C rfl
  have ⟨⟨hu1o1, hu1eu, hu1eo, ho1eu, ho1eo, heueo⟩, ⟨_, hu2eu, hu2eo, _, _⟩, _, _⟩ := r2_arc_disjointness hV hBig
  have hPhiMem : ∀ h ∈ A, phi2 u1 u2 o1 u1 h ∈ allHalfEdges D'.xs := fun h hh => by
    change phi2 u1 u2 o1 u1 h ∈ allHalfEdges (substCrossingList u1 o1 (substCrossingList u2 u1 rest))
    rw [substCrossingList_r2_eq, allHalfEdges_mapLabels_eq]; exact List.mem_map_of_mem hh
  have ha0A : a₀ ∈ A := by rcases hPat with rfl | rfl; exact hu2fA; exact ho1tA
  have hpOtherA : pOther ∈ A := by rcases hPat with rfl | rfl; exact ho1tA; exact hu2fA
  have hsfU2 : sf2 u1 u2 o1 u1 u2 = o1 := by unfold sf2; rw [nat_beq_refl_pure]; simp only [ite_true, nat_beq_refl_pure]
  have hsfO1 : sf2 u1 u2 o1 u1 o1 = o1 := by
    unfold sf2; rw [nat_beq_false_of_ne hu2o1.symm]; simp only [Bool.false_eq_true, ite_false]
    rw [nat_beq_false_of_ne hoNe]; rfl
  have ho1InD' : o1 ∈ inArcs D'.xs := by
    have hm := hPhiMem (u2, false) hu2fA
    change (sf2 u1 u2 o1 u1 u2, false) ∈ allHalfEdges D'.xs at hm
    rw [hsfU2] at hm; exact (mem_allHalfEdges_false_iff D'.xs o1).mp hm
  have hO1Opp' : c' (o1, true) = !(c' (o1, false)) := hVal'.2 o1 ho1InD'
  let v := c' (phi2 u1 u2 o1 u1 a₀)
  have hPhiA : phi2 u1 u2 o1 u1 hEa = phi2 u1 u2 o1 u1 a₀ := by
    unfold phi2 mapHE
    rcases hPat with rfl | rfl <;> dsimp only [hEa, a₀, r2PatTuple] <;> rw [hsfO1, hsfU2]
  have hPhiEnd : phi2 u1 u2 o1 u1 qEnd = phi2 u1 u2 o1 u1 pOther := by
    unfold phi2 mapHE
    rcases hPat with rfl | rfl <;> dsimp only [qEnd, pOther] <;> rw [hsfO1, hsfU2]
  have hc'Other : c' (phi2 u1 u2 o1 u1 pOther) = !v := by
    have hvEq : v = c' (phi2 u1 u2 o1 u1 a₀) := rfl
    rw [hvEq]; unfold phi2 mapHE
    rcases hPat with rfl | rfl <;> dsimp only [pOther, a₀, r2PatTuple] <;> rw [hsfO1, hsfU2]
    · exact hO1Opp'
    · rw [hO1Opp']; cases c' (o1, false) <;> rfl
  let c : HalfEdge → Bool := fun h =>
    if h == hB1 || h == hB2 || h == b₀ then v
    else if h == hOppU || h == hOppO || h == qMid then !v
    else c' (phi2 u1 u2 o1 u1 h)
  have hIntFst : hB1.1 = eu ∧ hB2.1 = eo ∧ hOppU.1 = eu ∧ hOppO.1 = eo ∧ b₀.1 = u1 ∧ qMid.1 = u1 := by
    rcases hPat with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hExtNotInt : ∀ h : HalfEdge, h.1 ≠ eu → h.1 ≠ eo → h.1 ≠ u1 → c h = c' (phi2 u1 u2 o1 u1 h) := by
    intro h h1 h2 h3; dsimp only [c]
    rw [he_beq_false_of_ne (fun he => h1 ((congrArg Prod.fst he).trans hIntFst.1)),
        he_beq_false_of_ne (fun he => h2 ((congrArg Prod.fst he).trans hIntFst.2.1)),
        he_beq_false_of_ne (fun he => h3 ((congrArg Prod.fst he).trans hIntFst.2.2.2.2.1)),
        he_beq_false_of_ne (fun he => h1 ((congrArg Prod.fst he).trans hIntFst.2.2.1)),
        he_beq_false_of_ne (fun he => h2 ((congrArg Prod.fst he).trans hIntFst.2.2.2.1)),
        he_beq_false_of_ne (fun he => h3 ((congrArg Prod.fst he).trans hIntFst.2.2.2.2.2))]
    rfl
  have hNotU1Rest : ∀ h ∈ A, h.1 ≠ u1 := fun h hh he => by
    rcases h with ⟨e, fl⟩; dsimp only at he; subst he
    cases fl; exact hu1fNA hh; exact hu1tNA hh
  have hColEqRest : ∀ h ∈ A, c' (phi2 u1 u2 o1 u1 h) = c h := fun h hh =>
    (hExtNotInt h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hh)
      (freshIn_not_mem_allHalfEdges eo rest hFreshO h hh) (hNotU1Rest h hh)).symm
  have hcB1V : c hB1 = v := by dsimp only [c]; rw [he_beq_refl]; rfl
  have hcB2V : c hB2 = v := by dsimp only [c]; rw [he_beq_refl, Bool.or_true]; rfl
  have hcB0V : c b₀ = v := by dsimp only [c]; rw [he_beq_refl, Bool.or_true]; rfl
  have hcOUV : c hOppU = !v := by
    dsimp only [c]
    have h1 : hOppU ≠ hB1 := by intro h; rcases hPat with rfl | rfl <;> exact Bool.noConfusion (Prod.mk.inj h).2
    have h2 : hOppU ≠ hB2 := fun h => heueo (hIntFst.2.2.1.symm.trans ((congrArg Prod.fst h).trans hIntFst.2.1))
    have h3 : hOppU ≠ b₀ := fun h => hu1eu ((hIntFst.2.2.2.2.1.symm.trans (congrArg Prod.fst h).symm).trans hIntFst.2.2.1)
    rw [he_beq_false_of_ne h1, he_beq_false_of_ne h2, he_beq_false_of_ne h3, he_beq_refl]; rfl
  have hcOOV : c hOppO = !v := by
    dsimp only [c]
    have h1 : hOppO ≠ hB1 := fun h => heueo ((hIntFst.1.symm.trans (congrArg Prod.fst h).symm).trans hIntFst.2.2.2.1)
    have h2 : hOppO ≠ hB2 := by intro h; rcases hPat with rfl | rfl <;> exact Bool.noConfusion (Prod.mk.inj h).2
    have h3 : hOppO ≠ b₀ := fun h => hu1eo ((hIntFst.2.2.2.2.1.symm.trans (congrArg Prod.fst h).symm).trans hIntFst.2.2.2.1)
    rw [he_beq_false_of_ne h1, he_beq_false_of_ne h2, he_beq_false_of_ne h3, he_beq_refl, Bool.or_true]; rfl
  have hcQMidV : c qMid = !v := by
    dsimp only [c]
    have h1 : qMid ≠ hB1 := fun h => hu1eu (hIntFst.2.2.2.2.2.symm.trans ((congrArg Prod.fst h).trans hIntFst.1))
    have h2 : qMid ≠ hB2 := fun h => hu1eo (hIntFst.2.2.2.2.2.symm.trans ((congrArg Prod.fst h).trans hIntFst.2.1))
    have h3 : qMid ≠ b₀ := by intro h; rcases hPat with rfl | rfl <;> exact Bool.noConfusion (Prod.mk.inj h).2
    rw [he_beq_false_of_ne h1, he_beq_false_of_ne h2, he_beq_false_of_ne h3, he_beq_refl, Bool.or_true]; rfl
  have hEaNotInt : hEa.1 ≠ eu ∧ hEa.1 ≠ eo ∧ hEa.1 ≠ u1 := by
    rcases hPat with rfl | rfl
    · exact ⟨ho1eu, ho1eo, hu1o1.symm⟩
    · exact ⟨hu2eu, hu2eo, huNe.symm⟩
  have hEndNotInt : qEnd.1 ≠ eu ∧ qEnd.1 ≠ eo ∧ qEnd.1 ≠ u1 := by
    rcases hPat with rfl | rfl
    · exact ⟨hu2eu, hu2eo, huNe.symm⟩
    · exact ⟨ho1eu, ho1eo, hu1o1.symm⟩
  have hcEaV : c hEa = v := by
    rw [hExtNotInt hEa hEaNotInt.1 hEaNotInt.2.1 hEaNotInt.2.2, hPhiA]
  have hcEndV : c qEnd = !v := by
    rw [hExtNotInt qEnd hEndNotInt.1 hEndNotInt.2.1 hEndNotInt.2.2, hPhiEnd, hc'Other]
  have hStepSplit : ∀ h ∈ allHalfEdges D.xs,
      (h.1, !h.2) ∈ A ∨ h = hB1 ∨ h = hB2 ∨ h = b₀ ∨ h = hOppU ∨ h = hOppO ∨ h = qMid ∨ h = a₀ ∨ h = pOther := by
    intro h hm
    have hopp := valid_opp_mem_allHalfEdges D hV h hm
    rcases mem_allHalfEdges_r2_split x1 x2 rest _ hopp with hx | hr
    · right
      have hEqOpp : ∀ u : HalfEdge, (h.1, !h.2) = u → h = (u.1, !u.2) := by
        intro u hu; rcases h with ⟨e, fl⟩; rcases u with ⟨e', fl'⟩
        have ⟨h1, h2⟩ := Prod.mk.inj hu
        exact Prod.ext h1 (by cases fl <;> cases fl' <;> first | rfl | exact Bool.noConfusion h2)
      have hE := hExh _ hx
      dsimp only [hB1, hB2, b₀, hOppU, hOppO, qMid, a₀, pOther, hEa, hEb, qU, qO] at hE ⊢
      rcases hPat with rfl | rfl <;> simp only [r2PatTuple] at hE ⊢ <;>
        rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
        (have hh := hEqOpp _ hq; subst hh;
         first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · exact Or.inl hr
  have hVal : ColoringValid D c := by
    refine ⟨?_, ?_⟩
    · intro x hmx y hsy
      rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
        have hxNotInt : x.1 ≠ eu ∧ x.1 ≠ eo ∧ x.1 ≠ u1 :=
          ⟨fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA he,
           fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA he,
           fun he => hNotU1Rest _ hOppA he⟩
        have hPhiXMem : phi2 u1 u2 o1 u1 x ∈ allHalfEdges D'.xs :=
          valid_opp_mem_allHalfEdges D' hV' _ (hPhiMem _ hOppA) |> fun h => by
            simpa only [phi2, mapHE, Bool.not_not] using h
        rw [hExtNotInt x hxNotInt.1 hxNotInt.2.1 hxNotInt.2.2, ← hColEqRest y hyA]
        exact hVal'.1 _ hPhiXMem _ hsD'
      · rw [hsB1] at hsy; cases hsy; rw [hcB1V, hcB2V]
      · rw [hsB2] at hsy; cases hsy; rw [hcB1V, hcB2V]
      · rw [hsBFix] at hsy; cases hsy; rfl
      · rw [hsOU] at hsy; have hy := Option.some.inj hsy; subst hy
        rcases hPat with rfl | rfl
        · change c qMid = c hOppU; rw [hcOUV, hcQMidV]
        · change c qEnd = c hOppU; rw [hcOUV, hcEndV]
      · rw [hsOO] at hsy; have hy := Option.some.inj hsy; subst hy
        rcases hPat with rfl | rfl
        · change c qEnd = c hOppO; rw [hcOOV, hcEndV]
        · change c qMid = c hOppO; rw [hcOOV, hcQMidV]
      · rcases hPat with rfl | rfl
        · have hs' : faceStep D.xs qMid = some hOppO := hsPO
          rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [hcQMidV, hcOOV]
        · have hs' : faceStep D.xs qMid = some hOppU := hsPU
          rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [hcQMidV, hcOUV]
      · rw [hsA] at hsy; have hy := Option.some.inj hsy; subst hy; rw [← hColEqRest a₀ ha0A, hcEaV]
      · rcases hPat with rfl | rfl
        · have hs' : faceStep D.xs pOther = some hOppU := hsPU
          rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [← hColEqRest pOther hpOtherA, hcOUV, hc'Other]
        · have hs' : faceStep D.xs pOther = some hOppO := hsPO
          rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [← hColEqRest pOther hpOtherA, hcOOV, hc'Other]
    · intro e he
      dby_cases heu : e = eu
      · subst heu; rcases hPat with rfl | rfl
        · change c hB1 = !(c hOppU); rw [hcB1V, hcOUV]; cases v <;> rfl
        · change c hOppU = !(c hB1); rw [hcOUV, hcB1V]
      · dby_cases heo : e = eo
        · subst heo; rcases hPat with rfl | rfl
          · change c hB2 = !(c hOppO); rw [hcB2V, hcOOV]; cases v <;> rfl
          · change c hOppO = !(c hB2); rw [hcOOV, hcB2V]
        · dby_cases heu1 : e = u1
          · subst heu1; rcases hPat with rfl | rfl
            · change c qMid = !(c b₀); rw [hcQMidV, hcB0V]
            · change c b₀ = !(c qMid); rw [hcB0V, hcQMidV]; cases v <;> rfl
          · rw [hExtNotInt (e, true) heu heo heu1, hExtNotInt (e, false) heu heo heu1]
            have hsfeInD' : sf2 u1 u2 o1 u1 e ∈ inArcs D'.xs := by
              dby_cases heo1 : e = o1
              · rw [heo1, hsfO1]; exact ho1InD'
              · have hInRest : (e, false) ∈ A := by
                  have hmD := (mem_allHalfEdges_false_iff D.xs e).mpr he
                  rcases mem_allHalfEdges_r2_split x1 x2 rest (e, false) hmD with hx | hr
                  · exfalso; have hE := hExh _ hx
                    dsimp only [hB1, hB2, hOppU, hOppO, hEa, hEb, qU, qO] at hE
                    rcases hPat with rfl | rfl <;> simp only [r2PatTuple] at hE <;>
                      rcases hE with hq | hq | hq | hq | hq | hq | hq | hq <;>
                      first | exact heu (Prod.mk.inj hq).1 | exact heo (Prod.mk.inj hq).1
                            | exact heu1 (Prod.mk.inj hq).1 | exact heo1 (Prod.mk.inj hq).1
                            | exact Bool.noConfusion (Prod.mk.inj hq).2
                  · exact hr
                exact (mem_allHalfEdges_false_iff D'.xs _).mp (hPhiMem (e, false) hInRest)
            exact hVal'.2 (sf2 u1 u2 o1 u1 e) hsfeInD'
  cases hv : v
  ·
    let projW : HalfEdge → HalfEdge := fun h =>
      if h == hOppU || h == hOppO || h == qMid then phi2 u1 u2 o1 u1 pOther
      else phi2 u1 u2 o1 u1 h
    have hProjW_ext : ∀ h : HalfEdge, h.1 ≠ eu → h.1 ≠ eo → h.1 ≠ u1 → projW h = phi2 u1 u2 o1 u1 h := fun h h1 h2 h3 => by
      dsimp only [projW]
      rw [he_beq_false_of_ne (fun he => h1 ((congrArg Prod.fst he).trans hIntFst.2.2.1)),
          he_beq_false_of_ne (fun he => h2 ((congrArg Prod.fst he).trans hIntFst.2.2.2.1)),
          he_beq_false_of_ne (fun he => h3 ((congrArg Prod.fst he).trans hIntFst.2.2.2.2.2))]
      rfl
    have hProjW_OU : projW hOppU = phi2 u1 u2 o1 u1 pOther := by dsimp only [projW]; rw [he_beq_refl]; rfl
    have hProjW_OO : projW hOppO = phi2 u1 u2 o1 u1 pOther := by dsimp only [projW]; rw [he_beq_refl, Bool.or_true]; rfl
    have hProjW_QM : projW qMid = phi2 u1 u2 o1 u1 pOther := by dsimp only [projW]; rw [he_beq_refl, Bool.or_true]; rfl
    have hReachBridge : FaceReach D.xs pOther hOppU ∧ FaceReach D.xs pOther hOppO ∧
        FaceReach D.xs pOther qMid ∧ FaceReach D.xs pOther qEnd := by
      rcases hPat with rfl | rfl
      · have s1 : faceStep D.xs pOther = some hOppU := hsPU
        have s2 : faceStep D.xs hOppU = some qMid := hsOU
        have s3 : faceStep D.xs qMid = some hOppO := hsPO
        have s4 : faceStep D.xs hOppO = some qEnd := hsOO
        have r1 : FaceReach D.xs pOther hOppU := .step s1 (.refl _)
        have r2 : FaceReach D.xs pOther qMid := r1.trans (.step s2 (.refl _))
        have r3 : FaceReach D.xs pOther hOppO := r2.trans (.step s3 (.refl _))
        have r4 : FaceReach D.xs pOther qEnd := r3.trans (.step s4 (.refl _))
        exact ⟨r1, r3, r2, r4⟩
      · have s1 : faceStep D.xs pOther = some hOppO := hsPO
        have s2 : faceStep D.xs hOppO = some qMid := hsOO
        have s3 : faceStep D.xs qMid = some hOppU := hsPU
        have s4 : faceStep D.xs hOppU = some qEnd := hsOU
        have r1 : FaceReach D.xs pOther hOppO := .step s1 (.refl _)
        have r2 : FaceReach D.xs pOther qMid := r1.trans (.step s2 (.refl _))
        have r3 : FaceReach D.xs pOther hOppU := r2.trans (.step s3 (.refl _))
        have r4 : FaceReach D.xs pOther qEnd := r3.trans (.step s4 (.refl _))
        exact ⟨r3, r1, r2, r4⟩
    have hProjW_mem_col : ∀ h ∈ allHalfEdges D.xs, c h = true →
        projW h ∈ allHalfEdges D'.xs ∧ c' (projW h) = true ∧ FaceReach D.xs h (inv2 u1 u2 o1 u1 (projW h)) := by
      intro h hm hch
      rcases mem_allHalfEdges_r2_split x1 x2 rest h hm with hx | hr
      · rcases hExh h hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hcB1V, hv] at hch; cases hch
        · rw [hcB2V, hv] at hch; cases hch
        · rw [hProjW_OU, inv2_phi2_rest hV hBig pOther hpOtherA]
          exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.1⟩
        · rw [hProjW_OO, inv2_phi2_rest hV hBig pOther hpOtherA]
          exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
            faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.2.1⟩
        · rw [hcEaV, hv] at hch; cases hch
        · rw [hB0EqEb, hcB0V, hv] at hch; cases hch
        · rcases hPat with rfl | rfl
          · have hq : qU = qMid := rfl
            rw [hq, hProjW_QM, inv2_phi2_rest hV hBig pOther hpOtherA]
            exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
              faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.2.2.1⟩
          · have hq : qU = qEnd := rfl
            rw [hq, hProjW_ext qEnd hEndNotInt.1 hEndNotInt.2.1 hEndNotInt.2.2, hPhiEnd, inv2_phi2_rest hV hBig pOther hpOtherA]
            exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
              faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.2.2.2⟩
        · rcases hPat with rfl | rfl
          · have hq : qO = qEnd := rfl
            rw [hq, hProjW_ext qEnd hEndNotInt.1 hEndNotInt.2.1 hEndNotInt.2.2, hPhiEnd, inv2_phi2_rest hV hBig pOther hpOtherA]
            exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
              faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.2.2.2⟩
          · have hq : qO = qMid := rfl
            rw [hq, hProjW_QM, inv2_phi2_rest hV hBig pOther hpOtherA]
            exact ⟨hPhiMem _ hpOtherA, hc'Other.trans (by rw [hv]; rfl),
              faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest _ hpOtherA) hReachBridge.2.2.1⟩
      · rw [hProjW_ext h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hr)
            (freshIn_not_mem_allHalfEdges eo rest hFreshO h hr) (hNotU1Rest h hr),
            inv2_phi2_rest hV hBig h hr]
        exact ⟨hPhiMem h hr, (hColEqRest h hr).trans hch, .refl _⟩
    let ch : BlackChart D c := {
      m := ch'.m
      fId := fun h => ch'.fId (projW h)
      lt := fun h hm hch =>
        let ⟨hpm, hpc, _⟩ := hProjW_mem_col h hm hch; ch'.lt _ hpm hpc
      step_eq := fun x hmx y hsy hcx => by
        rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
          have hxNotInt : x.1 ≠ eu ∧ x.1 ≠ eo ∧ x.1 ≠ u1 :=
            ⟨fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA he,
             fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA he,
             fun he => hNotU1Rest _ hOppA he⟩
          have ⟨hpm, hpc, _⟩ := hProjW_mem_col x hmx hcx
          rw [hProjW_ext x hxNotInt.1 hxNotInt.2.1 hxNotInt.2.2] at hpm hpc ⊢
          rw [hProjW_ext y (freshIn_not_mem_allHalfEdges eu rest hFreshU y hyA)
              (freshIn_not_mem_allHalfEdges eo rest hFreshO y hyA) (hNotU1Rest y hyA)]
          exact ch'.step_eq _ hpm _ hsD' hpc
        · rw [hcB1V, hv] at hcx; cases hcx
        · rw [hcB2V, hv] at hcx; cases hcx
        · rw [hcB0V, hv] at hcx; cases hcx
        · rw [hsOU] at hsy; have hy := Option.some.inj hsy; subst hy
          rcases hPat with rfl | rfl
          · have hq : qU = qMid := rfl; rw [hq, hProjW_OU, hProjW_QM]
          · have hq : qU = qEnd := rfl; rw [hq, hProjW_OU, hProjW_ext qEnd hEndNotInt.1 hEndNotInt.2.1 hEndNotInt.2.2, hPhiEnd]
        · rw [hsOO] at hsy; have hy := Option.some.inj hsy; subst hy
          rcases hPat with rfl | rfl
          · have hq : qO = qEnd := rfl; rw [hq, hProjW_OO, hProjW_ext qEnd hEndNotInt.1 hEndNotInt.2.1 hEndNotInt.2.2, hPhiEnd]
          · have hq : qO = qMid := rfl; rw [hq, hProjW_OO, hProjW_QM]
        · rcases hPat with rfl | rfl
          · have hs' : faceStep D.xs qMid = some hOppO := hsPO; rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [hProjW_QM, hProjW_OO]
          · have hs' : faceStep D.xs qMid = some hOppU := hsPU; rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy; rw [hProjW_QM, hProjW_OU]
        · have hv' : c' (phi2 u1 u2 o1 u1 a₀) = false := hv
          rw [← hColEqRest a₀ ha0A, hv'] at hcx; cases hcx
        · rcases hPat with rfl | rfl
          · have hs' : faceStep D.xs pOther = some hOppU := hsPU
            rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy
            rw [hProjW_OU, hProjW_ext pOther (freshIn_not_mem_allHalfEdges eu rest hFreshU _ hpOtherA)
                (freshIn_not_mem_allHalfEdges eo rest hFreshO _ hpOtherA) (hNotU1Rest _ hpOtherA)]
          · have hs' : faceStep D.xs pOther = some hOppO := hsPO
            rw [hs'] at hsy; have hy := Option.some.inj hsy; subst hy
            rw [hProjW_OO, hProjW_ext pOther (freshIn_not_mem_allHalfEdges eu rest hFreshU _ hpOtherA)
                (freshIn_not_mem_allHalfEdges eo rest hFreshO _ hpOtherA) (hNotU1Rest _ hpOtherA)]
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        have ⟨hp1m, hp1c, hr1⟩ := hProjW_mem_col h₁ hm₁ hc₁
        have ⟨hp2m, hp2c, hr2⟩ := hProjW_mem_col h₂ hm₂ hc₂
        have ⟨ha1, hPhi1⟩ := inv2_mem_and_phi2 hV hBig _ hp1m
        have ⟨ha2, hPhi2⟩ := inv2_mem_and_phi2 hV hBig _ hp2m
        have hrD' := ch'.distinct_faces _ hp1m _ hp2m hp1c hp2c hfid
        have hrGA := (hOrbGA _ ha1 _ ha2).mpr (by rw [hPhi1, hPhi2]; exact hrD')
        have hrMid := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest _ ha1)).mp
          ((hOrbEq _ ha1 _ ha2).mpr hrGA)
        exact hr1.trans (hrMid.trans (faceReach_symm D hV hm₂ hr2))
    }
    refine ⟨c, ch, hVal, (r2_white_glSig_from_rest hV hBig c ch hVal c' ch' rfl hColEqRest
      (fun h hh _ => by
        dsimp only [ch]
        rw [hProjW_ext h (freshIn_not_mem_allHalfEdges eu rest hFreshU h hh)
            (freshIn_not_mem_allHalfEdges eo rest hFreshO h hh) (hNotU1Rest h hh)]) ?_).symm⟩
    intro xB1 xB2 hx1 hx2 hxs1 _
    have hEU_only : xB1 = hB1 ∨ xB1 = hOppU := by
      rcases xB1 with ⟨e, fl⟩; dsimp only at hx1; subst hx1
      rcases hPat with rfl | rfl <;> dsimp only [hB1, hOppU, r2PatTuple] <;> cases fl <;> simp
    rcases hEU_only with rfl | rfl
    · rw [hcB1V, hv]
    · rw [hsOU] at hxs1; cases hxs1
      rcases hPat with rfl | rfl
      · exact False.elim (hu1eo hx2)
      · exact False.elim (ho1eo hx2)
  ·
    let n := ch'.m
    let k := ch'.fId (phi2 u1 u2 o1 u1 a₀)
    have hkLt : k < n := ch'.lt _ (hPhiMem a₀ ha0A) hv
    let fIdD : HalfEdge → Nat := fun h =>
      if h == hB1 || h == hB2 then n + 1
      else if h == b₀ then n
      else if h == hEa then k
      else ch'.fId (phi2 u1 u2 o1 u1 h)
    have hfB1 : fIdD hB1 = n + 1 := by dsimp only [fIdD]; rw [he_beq_refl]; rfl
    have hfB2 : fIdD hB2 = n + 1 := by dsimp only [fIdD]; rw [he_beq_refl, Bool.or_true]; rfl
    have hfB0 : fIdD b₀ = n := by
      dsimp only [fIdD]
      rw [he_beq_false_of_ne (fun h => hu1eu (hIntFst.2.2.2.2.1.symm.trans ((congrArg Prod.fst h).trans hIntFst.1))),
          he_beq_false_of_ne (fun h => hu1eo (hIntFst.2.2.2.2.1.symm.trans ((congrArg Prod.fst h).trans hIntFst.2.1))),
          he_beq_refl]; rfl
    have hfEa : fIdD hEa = k := by
      dsimp only [fIdD]
      rw [he_beq_false_of_ne (fun h => hEaNotInt.1 ((congrArg Prod.fst h).trans hIntFst.1)),
          he_beq_false_of_ne (fun h => hEaNotInt.2.1 ((congrArg Prod.fst h).trans hIntFst.2.1)),
          he_beq_false_of_ne (fun h => hEaNotInt.2.2 ((congrArg Prod.fst h).trans hIntFst.2.2.2.2.1)),
          he_beq_refl]; rfl
    have hEaNA : hEa ∉ A := by
      have ⟨_, _, ⟨_, ho1NI, _, _⟩, ⟨hu2NO, _, _, _⟩⟩ := r2_arc_disjointness hV hBig
      intro hA; have hm := (mem_allHalfEdges_iff_in_out rest hEa).mp hA
      rcases hPat with rfl | rfl <;> dsimp only [hEa, r2PatTuple, Bool.false_eq_true, ite_false, ite_true] at hm
      · exact ho1NI hm
      · exact hu2NO hm
    have hfA_eval : ∀ h ∈ A, fIdD h = ch'.fId (phi2 u1 u2 o1 u1 h) := fun h hh => by
      dsimp only [fIdD]
      rw [he_beq_false_of_ne (fun he => freshIn_not_mem_allHalfEdges eu rest hFreshU h hh ((congrArg Prod.fst he).trans hIntFst.1)),
          he_beq_false_of_ne (fun he => freshIn_not_mem_allHalfEdges eo rest hFreshO h hh ((congrArg Prod.fst he).trans hIntFst.2.1)),
          he_beq_false_of_ne (fun he => hNotU1Rest h hh ((congrArg Prod.fst he).trans hIntFst.2.2.2.2.1)),
          he_beq_false_of_ne (fun he => hEaNA (by rw [← he]; exact hh))]
      rfl
    have hBlackA_or_ext : ∀ h ∈ allHalfEdges D.xs, c h = true →
        h ∈ A ∨ h = hB1 ∨ h = hB2 ∨ h = b₀ ∨ h = hEa := by
      intro h hm hch
      rcases mem_allHalfEdges_r2_split x1 x2 rest h hm with hx | hr
      · rcases hExh h hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hcOUV, hv] at hch; cases hch
        · rw [hcOOV, hv] at hch; cases hch
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hB0EqEb)))
        · rcases hPat with rfl | rfl
          · have hq : qU = qMid := rfl; rw [hq, hcQMidV, hv] at hch; cases hch
          · have hq : qU = qEnd := rfl; rw [hq, hcEndV, hv] at hch; cases hch
        · rcases hPat with rfl | rfl
          · have hq : qO = qEnd := rfl; rw [hq, hcEndV, hv] at hch; cases hch
          · have hq : qO = qMid := rfl; rw [hq, hcQMidV, hv] at hch; cases hch
      · exact Or.inl hr
    have hLtD : ∀ h ∈ allHalfEdges D.xs, c h = true → fIdD h < n + 2 := fun h hm hch => by
      rcases hBlackA_or_ext h hm hch with hA | rfl | rfl | rfl | rfl
      · rw [hfA_eval h hA]; exact Nat.lt_trans (ch'.lt _ (hPhiMem h hA) ((hColEqRest h hA).trans hch)) (by omega)
      · rw [hfB1]; exact Nat.lt_succ_self (n + 1)
      · rw [hfB2]; exact Nat.lt_succ_self (n + 1)
      · rw [hfB0]; omega
      · rw [hfEa]; exact Nat.lt_trans hkLt (by omega)
    let ch : BlackChart D c := {
      m := n + 2
      fId := fIdD
      lt := hLtD
      step_eq := fun x hmx y hsy hcx => by
        rcases hStepSplit x hmx with hOppA | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have ⟨hyA, hsD'⟩ := r2_step_rest_to_D' hV hBig hOppA hsy
          rcases hBlackA_or_ext x hmx hcx with hxA | rfl | rfl | rfl | rfl
          · rw [hfA_eval x hxA, hfA_eval y hyA]
            exact ch'.step_eq _ (hPhiMem x hxA) _ hsD' ((hColEqRest x hxA).trans hcx)
          · exfalso; exact freshIn_not_mem_allHalfEdges eu rest hFreshU _ hOppA hIntFst.1
          · exfalso; exact freshIn_not_mem_allHalfEdges eo rest hFreshO _ hOppA hIntFst.2.1
          · exfalso; exact hNotU1Rest _ hOppA hIntFst.2.2.2.2.1
          · rw [hfEa, hfA_eval y hyA]
            rw [hPhiA] at hsD'
            exact ch'.step_eq _ (hPhiMem a₀ ha0A) _ hsD' hv
        · rw [hsB1] at hsy; cases hsy; rw [hfB1, hfB2]
        · rw [hsB2] at hsy; cases hsy; rw [hfB1, hfB2]
        · rw [hsBFix] at hsy; cases hsy; rfl
        · rw [hcOUV, hv] at hcx; cases hcx
        · rw [hcOOV, hv] at hcx; cases hcx
        · rw [hcQMidV, hv] at hcx; cases hcx
        · rw [hsA] at hsy; cases hsy; rw [hfEa, hfA_eval a₀ ha0A]
        · rw [← hColEqRest pOther hpOtherA, hc'Other, hv] at hcx; cases hcx
      distinct_faces := fun h₁ hm₁ h₂ hm₂ hc₁ hc₂ hfid => by
        have hFstClass : ∀ h ∈ allHalfEdges D.xs, c h = true →
            (fIdD h = n + 1 → FaceReach D.xs hB1 h) ∧
            (fIdD h = n → h = b₀) ∧
            (fIdD h < n → ∃ a ∈ A, FaceReach D.xs a h ∧ ch'.fId (phi2 u1 u2 o1 u1 a) = fIdD h) := by
          intro h hm hch
          rcases hBlackA_or_ext h hm hch with hA | rfl | rfl | rfl | rfl
          · rw [hfA_eval h hA]
            have hlt := ch'.lt _ (hPhiMem h hA) ((hColEqRest h hA).trans hch)
            exact ⟨fun he => False.elim (by omega), fun he => False.elim (by omega), fun _ => ⟨h, hA, .refl _, rfl⟩⟩
          · rw [hfB1]; exact ⟨fun _ => .refl _, fun he => False.elim (by omega), fun he => False.elim (by omega)⟩
          · rw [hfB2]; exact ⟨fun _ => .step hsB1 (.refl _), fun he => False.elim (by omega), fun he => False.elim (by omega)⟩
          · rw [hfB0]; exact ⟨fun he => False.elim (by omega), fun _ => rfl, fun he => False.elim (by omega)⟩
          · rw [hfEa]; exact ⟨fun he => False.elim (by omega), fun he => False.elim (by omega),
              fun _ => ⟨a₀, ha0A, .step hsA (.refl _), rfl⟩⟩
        have hc1 := hFstClass h₁ hm₁ hc₁
        have hc2 := hFstClass h₂ hm₂ hc₂
        dby_cases h1n1 : fIdD h₁ = n + 1
        · exact (faceReach_symm D hV hB1Mem (hc1.1 h1n1)).trans (hc2.1 (hfid.symm.trans h1n1))
        · dby_cases h1n : fIdD h₁ = n
          · rw [hc1.2.1 h1n, hc2.2.1 (hfid.symm.trans h1n)]; exact .refl _
          · have h1lt : fIdD h₁ < n := by
              have hlt := hLtD h₁ hm₁ hc₁; omega
            have ⟨a1, ha1, hra1, hfa1⟩ := hc1.2.2 h1lt
            have ⟨a2, ha2, hra2, hfa2⟩ := hc2.2.2 (hfid ▸ h1lt)
            have hca1 : c' (phi2 u1 u2 o1 u1 a1) = true :=
              (hColEqRest a1 ha1).trans ((coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1) hra1).symm.trans hc₁)
            have hca2 : c' (phi2 u1 u2 o1 u1 a2) = true :=
              (hColEqRest a2 ha2).trans ((coloringValid_faceReach hVal (mem_allHalfEdges_of_rest x1 x2 rest a2 ha2) hra2).symm.trans hc₂)
            have hrD' := ch'.distinct_faces _ (hPhiMem a1 ha1) _ (hPhiMem a2 ha2) hca1 hca2 (hfa1.trans (hfid.trans hfa2.symm))
            have hrGA := (hOrbGA a1 ha1 a2 ha2).mpr hrD'
            have hrMid := (orbitReach_iff_faceReach D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1)).mp
              ((hOrbEq a1 ha1 a2 ha2).mpr hrGA)
            exact (faceReach_symm D hV (mem_allHalfEdges_of_rest x1 x2 rest a1 ha1) hra1).trans (hrMid.trans hra2)
    }
    rcases hColSpec c ch hVal with ⟨_, _, hmu, _, _, _, _, _, _, _, hBlackQuad⟩
    rcases hBlackQuad (hcB1V.trans hv) with ⟨ε, hεPM, hQuad⟩
    have hQuad' : ∀ i j : Nat,
        crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
          ε * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD hEa then 1 else 0)) *
              ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD hEa then 1 else 0)) +
          (-ε) * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD b₀ then 1 else 0)) *
                 ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD b₀ then 1 else 0)) := fun i j => by
      have hq : crossingMatEntry (chartCrossingPair c ch.fId x1).1 (chartCrossingPair c ch.fId x1).2 (eta x1 c) i j +
        crossingMatEntry (chartCrossingPair c ch.fId x2).1 (chartCrossingPair c ch.fId x2).2 (eta x2 c) i j =
          ε * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD hEa then 1 else 0)) *
              ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD hEa then 1 else 0)) +
          (-ε) * ((if i = fIdD hB1 then (1 : Int) else 0) - (if i = fIdD hEb then 1 else 0)) *
                 ((if j = fIdD hB1 then 1 else 0) - (if j = fIdD hEb then 1 else 0)) := hQuad i j
      rw [hB0EqEb] at hq; exact hq
    have hεNe0 : ε ≠ 0 := by rcases hεPM with rfl | rfl <;> decide
    have hSwSelf : ∀ a x : Nat, swapIdx a a x = x := fun a x => by
      unfold swapIdx; dby_cases h : x = a; rw [ite_eq_left h, h]; rw [ite_eq_right h, ite_eq_right h]
    refine ⟨c, ch, hVal, (r2_black_glSig_from_merge hV c ch hVal c' ch' n (n + 1) k n ε rfl rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.ne_of_lt hkLt) hεNe0 hmu
      (fun i j => by have hq := hQuad' i j; rw [hfB1, hfEa, hfB0] at hq; exact hq)
      hColEqRest
      (fun h hh hch => by
        change fIdD h ≠ n + 1; rw [hfA_eval h hh]
        have hlt := ch'.lt _ (hPhiMem h hh) ((hColEqRest h hh).trans hch); omega)
      (fun h hh hch => by
        dsimp only [ch]
        rw [hSwSelf (n + 1) n, hSwSelf (n + 1) k, hSwSelf n k, hSwSelf (n + 1) (fIdD h), hSwSelf n (fIdD h),
            hfA_eval h hh]
        have hlt := ch'.lt _ (hPhiMem h hh) ((hColEqRest h hh).trans hch)
        unfold mergeIdx; rw [ite_eq_right (Nat.ne_of_lt hlt)])).symm⟩

/-! ## Section 4: Master `r2_cons` Bidirectional Transport Theorems -/

/-- **MASTER `r2_cons` FORWARD TRANSPORT (`hR2F`):**
    Exact signature required by `OP1GoeritzFinalWeld.not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3`. -/
theorem r2_cons_forward_glSig {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat)
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c)
    (hVal : ColoringValid ⟨x1 :: x2 :: rest⟩ c) :
    ∃ (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c'),
      ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ∧
      chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' =
        chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch := by
  dby_cases ho2u1 : o2 = u1
  · rcases r2_extract_local_data hV hBig with
      ⟨pat, hExh, hB1Mem, _, hsB1, hsB2, hsA, hsB, hsPU, hsOU, hsPO, hsOO, hColSpec⟩
    cases pat
    · exact False.elim (r2_caseB_forward ho2u1 c ch hVal .P1 (Or.inl rfl) hsA hsPU hsOU hColSpec)
    · exact False.elim (r2_caseB_forward ho2u1 c ch hVal .P2 (Or.inr rfl) hsA hsPU hsOU hColSpec)
    · exact r2_caseC_forward hV hV' hBig huNe hoNe hu2o1 ho2u1 c ch hVal .P3 (Or.inl rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO hColSpec
    · exact r2_caseC_forward hV hV' hBig huNe hoNe hu2o1 ho2u1 c ch hVal .P4 (Or.inr rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO hColSpec
  · exact r2_caseA_forward hV hV' hBig huNe hoNe hu2o1 ho2u1 hFreshU hFreshO c ch hVal

/-- **MASTER `r2_cons` BACKWARD TRANSPORT (`hR2B`):**
    Exact signature required by `OP1GoeritzFinalWeld.not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3`. -/
theorem r2_cons_backward_glSig {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat)
    (hV : (⟨x1 :: x2 :: rest⟩ : Diagram).Valid)
    (hV' : (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid)
    (hBig : IsR2Bigon x1 x2 eu eo u1 u2 o1 o2)
    (huNe : u1 ≠ u2) (hoNe : o1 ≠ o2) (hu2o1 : u2 ≠ o1)
    (hFreshU : freshIn eu rest = true) (hFreshO : freshIn eo rest = true)
    (c' : HalfEdge → Bool) (ch' : BlackChart ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c')
    (hVal' : ColoringValid ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c') :
    ∃ (c : HalfEdge → Bool) (ch : BlackChart ⟨x1 :: x2 :: rest⟩ c),
      ColoringValid ⟨x1 :: x2 :: rest⟩ c ∧
      chartGLSig sylvesterSigLaws ⟨x1 :: x2 :: rest⟩ c ch =
        chartGLSig sylvesterSigLaws ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ c' ch' := by
  dby_cases ho2u1 : o2 = u1
  · rcases r2_extract_local_data hV hBig with
      ⟨pat, hExh, hB1Mem, _, hsB1, hsB2, hsA, hsB, hsPU, hsOU, hsPO, hsOO, hColSpec⟩
    cases pat
    · exact False.elim (r2_caseB_backward hV hV' hBig huNe hoNe hu2o1 ho2u1 c' hVal' .P1 (Or.inl rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO)
    · exact False.elim (r2_caseB_backward hV hV' hBig huNe hoNe hu2o1 ho2u1 c' hVal' .P2 (Or.inr rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO)
    · exact r2_caseC_backward hV hV' hBig huNe hoNe hu2o1 ho2u1 hFreshU hFreshO c' ch' hVal' .P3 (Or.inl rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO hColSpec
    · exact r2_caseC_backward hV hV' hBig huNe hoNe hu2o1 ho2u1 hFreshU hFreshO c' ch' hVal' .P4 (Or.inr rfl)
        hExh hB1Mem hsB1 hsB2 hsA hsB hsPU hsOU hsPO hsOO hColSpec
  · exact r2_caseA_backward hV hV' hBig huNe hoNe hu2o1 ho2u1 hFreshU hFreshO c' ch' hVal'

/-- **Exact Type-Compatibility Weld Check** with `OP1GoeritzFinalWeld.not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3`! -/
theorem not_unknotsIn_2_D71_and_D71bar_of_planarR3_only
    (hR3Planar : ∀ {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
      (topE midE botE tIn tOut mIn mOut bIn bOut : Nat) (tOrd mOrd bOrd pTM pTB pMB : Bool),
      (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid →
      (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid →
      IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB →
      freshIn topE rest = true → freshIn midE rest = true → freshIn botE rest = true →
      isPlanarR3Tuple tOrd mOrd bOrd pTM pTB pMB = true) :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar :=
  not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3
    (fun eu eo u1 u2 o1 o2 => r2_cons_forward_glSig eu eo u1 u2 o1 o2)
    (fun eu eo u1 u2 o1 o2 => r2_cons_backward_glSig eu eo u1 u2 o1 o2)
    hR3Planar

#print axioms r2_cons_forward_glSig
#print axioms r2_cons_backward_glSig
#print axioms not_unknotsIn_2_D71_and_D71bar_of_planarR3_only

end OP1GoeritzR2Transport
