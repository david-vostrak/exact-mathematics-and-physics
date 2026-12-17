-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import Sub5FarkasSlot
import F2SpaceV8
import Z4AndStep2ExtensionBridge

namespace AbelianTowerCore

open Sub5FarkasSlot
open Z4AndStep2ExtensionBridge

section QuotientFiberO114

variable {R : Type} [G : OrdAddGroupUnit R]

def wTotal {α : Type} : List (Nat × α) → Nat
  | [] => 0
  | (w, _) :: rest => w + wTotal rest

def wSum {α : Type} (L : List (Nat × α)) (f : α → R) : R :=
  match L with
  | [] => G.zero
  | (w, a) :: rest => G.add (nsmul w (f a)) (wSum rest f)

def wPairSum {α : Type} (L : List (Nat × α)) (g : α → α → R) : R :=
  wSum L (fun a => wSum L (fun b => g a b))

def wTripleSum {α : Type} (L : List (Nat × α)) (h : α → α → α → R) : R :=
  wSum L (fun a => wSum L (fun b => wSum L (fun c => h a b c)))

theorem wSum_const {α : Type} (L : List (Nat × α)) (c : R) :
    wSum L (fun _ => c) = nsmul (wTotal L) c := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    simp only [wSum, wTotal, ih, nsmul_add_left]

theorem wSum_add {α : Type} (L : List (Nat × α)) (f g : α → R) :
    wSum L (fun a => G.add (f a) (g a)) = G.add (wSum L f) (wSum L g) := by
  induction L with
  | nil => simp [wSum, G.zero_add]
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    simp only [wSum, nsmul_add_right, ih]
    calc G.add (G.add (nsmul w (f a)) (nsmul w (g a))) (G.add (wSum rest f) (wSum rest g))
        = G.add (nsmul w (f a)) (G.add (nsmul w (g a)) (G.add (wSum rest f) (wSum rest g))) :=
            G.add_assoc _ _ _
      _ = G.add (nsmul w (f a)) (G.add (G.add (nsmul w (g a)) (wSum rest f)) (wSum rest g)) := by
            rw [← G.add_assoc (nsmul w (g a))]
      _ = G.add (nsmul w (f a)) (G.add (G.add (wSum rest f) (nsmul w (g a))) (wSum rest g)) := by
            rw [G.add_comm (nsmul w (g a)) (wSum rest f)]
      _ = G.add (nsmul w (f a)) (G.add (wSum rest f) (G.add (nsmul w (g a)) (wSum rest g))) := by
            rw [G.add_assoc (wSum rest f)]
      _ = G.add (G.add (nsmul w (f a)) (wSum rest f)) (G.add (nsmul w (g a)) (wSum rest g)) :=
            (G.add_assoc _ _ _).symm

theorem wSum_nsmul {α : Type} (k : Nat) (L : List (Nat × α)) (f : α → R) :
    wSum L (fun a => nsmul k (f a)) = nsmul k (wSum L f) := by
  induction L with
  | nil => simp [wSum, nsmul_zero_right]
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    simp only [wSum, ih, nsmul_add_right, ← nsmul_mul]
    rw [Nat.mul_comm w k]

theorem wSum_swap {α β : Type} (L1 : List (Nat × α)) (L2 : List (Nat × β)) (h : α → β → R) :
    wSum L1 (fun a => wSum L2 (fun b => h a b)) = wSum L2 (fun b => wSum L1 (fun a => h a b)) := by
  induction L1 with
  | nil =>
    simp only [wSum]
    symm
    have h0 : ∀ M : List (Nat × β), wSum M (fun _ => G.zero) = G.zero := by
      intro M; rw [wSum_const, nsmul_zero_right]
    exact h0 L2
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    simp only [wSum, ih]
    rw [wSum_add, wSum_nsmul]

theorem wSum_mono {α : Type} (L : List (Nat × α)) (f g : α → R)
    (h : ∀ p ∈ L, G.le (f p.2) (g p.2)) :
    G.le (wSum L f) (wSum L g) := by
  induction L with
  | nil => exact G.le_refl G.zero
  | cons p rest ih =>
    rcases p with ⟨w, a⟩
    simp only [wSum]
    have hp := h (w, a) (List.mem_cons_self ..)
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem (w, a) hq))
    exact add_le_add (nsmul_mono w hp) hr

theorem wPairSum_mono {α : Type} (L : List (Nat × α)) (f g : α → α → R)
    (h : ∀ p ∈ L, ∀ q ∈ L, G.le (f p.2 q.2) (g p.2 q.2)) :
    G.le (wPairSum L f) (wPairSum L g) := by
  apply wSum_mono L
  intro p hp
  apply wSum_mono L
  intro q hq
  exact h p hp q hq

theorem wTripleSum_mono {α : Type} (L : List (Nat × α)) (f g : α → α → α → R)
    (h : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, G.le (f p.2 q.2 r.2) (g p.2 q.2 r.2)) :
    G.le (wTripleSum L f) (wTripleSum L g) := by
  apply wSum_mono L
  intro p hp
  apply wSum_mono L
  intro q hq
  apply wSum_mono L
  intro r hr
  exact h p hp q hq r hr

theorem wPairSum_add {α : Type} (L : List (Nat × α)) (f g : α → α → R) :
    wPairSum L (fun a b => G.add (f a b) (g a b)) = G.add (wPairSum L f) (wPairSum L g) := by
  dsimp only [wPairSum]
  have hinner : (fun a => wSum L (fun b => G.add (f a b) (g a b))) =
      (fun a => G.add (wSum L (fun b => f a b)) (wSum L (fun b => g a b))) := by
    funext a; exact wSum_add L (f a) (g a)
  rw [hinner, wSum_add]

theorem wTripleSum_add {α : Type} (L : List (Nat × α)) (f g : α → α → α → R) :
    wTripleSum L (fun a b c => G.add (f a b c) (g a b c)) =
    G.add (wTripleSum L f) (wTripleSum L g) := by
  dsimp only [wTripleSum]
  have h1 : (fun a => wSum L (fun b => wSum L (fun c => G.add (f a b c) (g a b c)))) =
      (fun a => G.add (wSum L (fun b => wSum L (fun c => f a b c)))
                      (wSum L (fun b => wSum L (fun c => g a b c)))) := by
    funext a
    have h2 : (fun b => wSum L (fun c => G.add (f a b c) (g a b c))) =
        (fun b => G.add (wSum L (fun c => f a b c)) (wSum L (fun c => g a b c))) := by
      funext b; exact wSum_add L (f a b) (g a b)
    rw [h2, wSum_add]
  rw [h1, wSum_add]

theorem wPairSum_first_only {α : Type} (L : List (Nat × α)) (f : α → R) :
    wPairSum L (fun a _ => f a) = nsmul (wTotal L) (wSum L f) := by
  dsimp only [wPairSum]
  have h1 : (fun a => wSum L (fun _ => f a)) = (fun a => nsmul (wTotal L) (f a)) := by
    funext a; exact wSum_const L (f a)
  rw [h1, wSum_nsmul]

theorem wPairSum_swap {α : Type} (L : List (Nat × α)) (g : α → α → R) :
    wPairSum L (fun a b => g b a) = wPairSum L g :=
  wSum_swap L L (fun a b => g b a)

theorem wTripleSum_first_only {α : Type} (L : List (Nat × α)) (f : α → R) :
    wTripleSum L (fun a _ _ => f a) = nsmul (wTotal L * wTotal L) (wSum L f) := by
  dsimp only [wTripleSum]
  have h1 : (fun a => wSum L (fun _ => wSum L (fun _ => f a))) =
      (fun a => nsmul (wTotal L) (nsmul (wTotal L) (f a))) := by
    funext a; rw [wSum_const, wSum_const]
  rw [h1, wSum_nsmul, wSum_nsmul, ← nsmul_mul]

theorem wTripleSum_pair12 {α : Type} (L : List (Nat × α)) (g : α → α → R) :
    wTripleSum L (fun a b _ => g a b) = nsmul (wTotal L) (wPairSum L g) := by
  dsimp only [wTripleSum, wPairSum]
  have h1 : (fun a => wSum L (fun b => wSum L (fun _ => g a b))) =
      (fun a => nsmul (wTotal L) (wSum L (fun b => g a b))) := by
    funext a
    have h2 : (fun b => wSum L (fun _ => g a b)) = (fun b => nsmul (wTotal L) (g a b)) := by
      funext b; exact wSum_const L (g a b)
    rw [h2, wSum_nsmul]
  rw [h1, wSum_nsmul]

theorem wTripleSum_pair23 {α : Type} (L : List (Nat × α)) (g : α → α → R) :
    wTripleSum L (fun _ b c => g b c) = nsmul (wTotal L) (wPairSum L g) := by
  dsimp only [wTripleSum, wPairSum]
  rw [wSum_const]

theorem wTripleSum_pair31 {α : Type} (L : List (Nat × α)) (g : α → α → R) :
    wTripleSum L (fun a _ c => g c a) = nsmul (wTotal L) (wPairSum L g) := by
  dsimp only [wTripleSum]
  have h1 : (fun a => wSum L (fun _ => wSum L (fun c => g c a))) =
      (fun a => nsmul (wTotal L) (wSum L (fun c => g c a))) := by
    funext a; rw [wSum_const]
  rw [h1, wSum_nsmul, wSum_swap]
  rfl

theorem theorem_O1_14_diff_sigma_half {α : Type}
    (L : List (Nat × α))
    (sigDiff : α → R) (dDiff : α → α → R)
    (sigX sigPiX delta : R)
    (htri : ∀ p ∈ L, ∀ q ∈ L, G.le (sigDiff p.2) (G.add (dDiff p.2 q.2) (dDiff q.2 p.2)))
    (hchain : sigX = G.add sigPiX delta)
    (hdelta : G.le (wPairSum L dDiff) (nsmul (wTotal L * wTotal L) delta)) :
    G.le (G.add (nsmul (2 * (wTotal L * wTotal L)) sigPiX) (nsmul (wTotal L) (wSum L sigDiff)))
         (nsmul (2 * (wTotal L * wTotal L)) sigX) := by
  have hpair : G.le (nsmul (wTotal L) (wSum L sigDiff)) (nsmul 2 (wPairSum L dDiff)) := by
    have hle := wPairSum_mono L (fun a _ => sigDiff a) (fun a b => G.add (dDiff a b) (dDiff b a)) htri
    rw [wPairSum_first_only, wPairSum_add, wPairSum_swap L dDiff] at hle
    have h2 : nsmul 2 (wPairSum L dDiff) = G.add (wPairSum L dDiff) (wPairSum L dDiff) := by
      simp [nsmul, G.zero_add]
    rw [h2]
    exact hle
  have h2d : G.le (nsmul 2 (wPairSum L dDiff)) (nsmul (2 * (wTotal L * wTotal L)) delta) := by
    have hm := nsmul_mono 2 hdelta
    rw [← nsmul_mul] at hm
    exact hm
  have hfib := G.le_trans hpair h2d
  rw [hchain, nsmul_add_right]
  exact G.add_le_add_left (nsmul (2 * (wTotal L * wTotal L)) sigPiX) hfib

theorem theorem_O1_14_sum_sigma_third {α : Type}
    (L : List (Nat × α))
    (sigSum : α → R) (dSum dDiff : α → α → R)
    (sigX sigPiX delta : R)
    (htri1 : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, G.le (dDiff q.2 p.2) (G.add (dSum q.2 r.2) (dSum r.2 p.2)))
    (htri2 : ∀ p ∈ L, ∀ q ∈ L, G.le (sigSum p.2) (G.add (dSum p.2 q.2) (dDiff q.2 p.2)))
    (hchain : sigX = G.add sigPiX delta)
    (hdelta : G.le (wPairSum L dSum) (nsmul (wTotal L * wTotal L) delta)) :
    G.le (G.add (nsmul (3 * (wTotal L * (wTotal L * wTotal L))) sigPiX)
                (nsmul (wTotal L * wTotal L) (wSum L sigSum)))
         (nsmul (3 * (wTotal L * (wTotal L * wTotal L))) sigX) := by
  have h3cyc : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L,
      G.le (sigSum p.2) (G.add (dSum p.2 q.2) (G.add (dSum q.2 r.2) (dSum r.2 p.2))) := by
    intro p hp q hq r hr
    exact G.le_trans (htri2 p hp q hq) (G.add_le_add_left (dSum p.2 q.2) (htri1 p hp q hq r hr))
  have htriSum : G.le (nsmul (wTotal L * wTotal L) (wSum L sigSum))
                      (nsmul (3 * wTotal L) (wPairSum L dSum)) := by
    have hle := wTripleSum_mono L (fun a _ _ => sigSum a)
      (fun a b c => G.add (dSum a b) (G.add (dSum b c) (dSum c a))) h3cyc
    rw [wTripleSum_first_only, wTripleSum_add, wTripleSum_add,
        wTripleSum_pair12, wTripleSum_pair23, wTripleSum_pair31] at hle
    have h3 : nsmul (3 * wTotal L) (wPairSum L dSum) =
        G.add (nsmul (wTotal L) (wPairSum L dSum))
              (G.add (nsmul (wTotal L) (wPairSum L dSum)) (nsmul (wTotal L) (wPairSum L dSum))) := by
      have h3e : 3 * wTotal L = wTotal L + (wTotal L + wTotal L) := by omega
      rw [h3e, nsmul_add_left, nsmul_add_left]
    rw [h3]
    exact hle
  have h3d : G.le (nsmul (3 * wTotal L) (wPairSum L dSum))
                  (nsmul (3 * (wTotal L * (wTotal L * wTotal L))) delta) := by
    have hm := nsmul_mono (3 * wTotal L) hdelta
    rw [← nsmul_mul, Nat.mul_assoc 3 (wTotal L) (wTotal L * wTotal L)] at hm
    exact hm
  have hfib := G.le_trans htriSum h3d
  rw [hchain, nsmul_add_right]
  exact G.add_le_add_left (nsmul (3 * (wTotal L * (wTotal L * wTotal L))) sigPiX) hfib

theorem theorem_O1_14_symmetric_fibers_half {α : Type}
    (L : List (Nat × α))
    (sigSum : α → R) (dSum dDiff : α → α → R)
    (sigX sigPiX delta : R)
    (hsym : ∀ p ∈ L, ∀ q ∈ L, dDiff q.2 p.2 = dSum q.2 p.2)
    (htri2 : ∀ p ∈ L, ∀ q ∈ L, G.le (sigSum p.2) (G.add (dSum p.2 q.2) (dDiff q.2 p.2)))
    (hchain : sigX = G.add sigPiX delta)
    (hdelta : G.le (wPairSum L dSum) (nsmul (wTotal L * wTotal L) delta)) :
    G.le (G.add (nsmul (2 * (wTotal L * wTotal L)) sigPiX) (nsmul (wTotal L) (wSum L sigSum)))
         (nsmul (2 * (wTotal L * wTotal L)) sigX) := by
  apply theorem_O1_14_diff_sigma_half L sigSum dSum sigX sigPiX delta _ hchain hdelta
  intro p hp q hq
  have h := htri2 p hp q hq
  rw [hsym p hp q hq] at h
  exact h

end QuotientFiberO114

section AbelianDiffBundleC

variable {A : Type} [GA : AbelianGroup A]

theorem ag_add_zero (x : A) : GA.add x GA.zero = x := by rw [GA.add_comm, GA.zero_add]
theorem ag_add_right_neg (x : A) : GA.add x (GA.neg x) = GA.zero := by rw [GA.add_comm, GA.add_left_neg]

theorem ag_add_left_cancel {a b c : A} (h : GA.add c a = GA.add c b) : a = b := by
  have h1 : GA.add (GA.neg c) (GA.add c a) = GA.add (GA.neg c) (GA.add c b) := by rw [h]
  rw [← GA.add_assoc, ← GA.add_assoc, GA.add_left_neg, GA.zero_add, GA.zero_add] at h1
  exact h1

theorem ag_neg_neg (x : A) : GA.neg (GA.neg x) = x := by
  apply ag_add_left_cancel (c := GA.neg x); rw [ag_add_right_neg, GA.add_left_neg]

theorem ag_neg_add (x y : A) : GA.neg (GA.add x y) = GA.add (GA.neg x) (GA.neg y) := by
  apply ag_add_left_cancel (c := GA.add x y); rw [ag_add_right_neg]; symm
  calc GA.add (GA.add x y) (GA.add (GA.neg x) (GA.neg y))
      = GA.add x (GA.add y (GA.add (GA.neg x) (GA.neg y))) := GA.add_assoc _ _ _
    _ = GA.add x (GA.add (GA.neg x) (GA.add y (GA.neg y))) := by
          rw [← GA.add_assoc y (GA.neg x), GA.add_comm y (GA.neg x), GA.add_assoc]
    _ = GA.add x (GA.neg x) := by rw [ag_add_right_neg, ag_add_zero]
    _ = GA.zero := ag_add_right_neg x

theorem abelian_diff_common_fn_sum (x0 y0 x1 y1 : A) :
    GA.add (asub x0 y0) (asub x1 y1) = GA.add (asub x0 y1) (asub x1 y0) := by
  dsimp only [asub]
  calc GA.add (GA.add x0 (GA.neg y0)) (GA.add x1 (GA.neg y1))
      = GA.add x0 (GA.add (GA.neg y0) (GA.add x1 (GA.neg y1))) := GA.add_assoc _ _ _
    _ = GA.add x0 (GA.add (GA.neg y0) (GA.add (GA.neg y1) x1)) := by rw [GA.add_comm x1 (GA.neg y1)]
    _ = GA.add x0 (GA.add (GA.add (GA.neg y0) (GA.neg y1)) x1) := by rw [← GA.add_assoc (GA.neg y0)]
    _ = GA.add x0 (GA.add (GA.add (GA.neg y1) (GA.neg y0)) x1) := by rw [GA.add_comm (GA.neg y0) (GA.neg y1)]
    _ = GA.add x0 (GA.add (GA.neg y1) (GA.add (GA.neg y0) x1)) := by rw [GA.add_assoc (GA.neg y1)]
    _ = GA.add x0 (GA.add (GA.neg y1) (GA.add x1 (GA.neg y0))) := by rw [GA.add_comm (GA.neg y0) x1]
    _ = GA.add (GA.add x0 (GA.neg y1)) (GA.add x1 (GA.neg y0)) := (GA.add_assoc _ _ _).symm

theorem abelian_diff_W_from_UV' (x0 y0 x1 : A) :
    asub x0 x1 = asub (asub x0 y0) (asub x1 y0) := by
  dsimp only [asub]
  rw [ag_neg_add, ag_neg_neg]
  symm
  calc GA.add (GA.add x0 (GA.neg y0)) (GA.add (GA.neg x1) y0)
      = GA.add x0 (GA.add (GA.neg y0) (GA.add (GA.neg x1) y0)) := GA.add_assoc _ _ _
    _ = GA.add x0 (GA.add (GA.neg y0) (GA.add y0 (GA.neg x1))) := by rw [GA.add_comm (GA.neg x1) y0]
    _ = GA.add x0 (GA.add (GA.add (GA.neg y0) y0) (GA.neg x1)) := by rw [← GA.add_assoc (GA.neg y0)]
    _ = GA.add x0 (GA.neg x1) := by rw [GA.add_left_neg, GA.zero_add]

theorem abelian_diff_U'_from_VW (x0 x1 y1 : A) :
    asub x0 y1 = GA.add (asub x1 y1) (asub x0 x1) := by
  dsimp only [asub]
  symm
  calc GA.add (GA.add x1 (GA.neg y1)) (GA.add x0 (GA.neg x1))
      = GA.add (GA.add (GA.neg y1) x1) (GA.add (GA.neg x1) x0) := by
          rw [GA.add_comm x1 (GA.neg y1), GA.add_comm x0 (GA.neg x1)]
    _ = GA.add (GA.neg y1) (GA.add x1 (GA.add (GA.neg x1) x0)) := GA.add_assoc _ _ _
    _ = GA.add (GA.neg y1) (GA.add (GA.add x1 (GA.neg x1)) x0) := by rw [← GA.add_assoc x1]
    _ = GA.add (GA.neg y1) x0 := by rw [ag_add_right_neg, GA.zero_add]
    _ = GA.add x0 (GA.neg y1) := GA.add_comm _ _

theorem abelian_diff_V'_from_UW (x0 y0 x1 : A) :
    asub x1 y0 = asub (asub x0 y0) (asub x0 x1) := by
  dsimp only [asub]
  rw [ag_neg_add, ag_neg_neg]
  symm
  calc GA.add (GA.add x0 (GA.neg y0)) (GA.add (GA.neg x0) x1)
      = GA.add (GA.add (GA.neg y0) x0) (GA.add (GA.neg x0) x1) := by rw [GA.add_comm x0 (GA.neg y0)]
    _ = GA.add (GA.neg y0) (GA.add x0 (GA.add (GA.neg x0) x1)) := GA.add_assoc _ _ _
    _ = GA.add (GA.neg y0) (GA.add (GA.add x0 (GA.neg x0)) x1) := by rw [← GA.add_assoc x0]
    _ = GA.add (GA.neg y0) x1 := by rw [ag_add_right_neg, GA.zero_add]
    _ = GA.add x1 (GA.neg y0) := GA.add_comm _ _

theorem abelian_diff_cond_translate (x y : A) :
    y = asub x (asub x y) := by
  dsimp only [asub]
  rw [ag_neg_add, ag_neg_neg, ← GA.add_assoc, ag_add_right_neg, GA.zero_add]

end AbelianDiffBundleC

theorem diff_sign_counterexample_int :
    (((0 : Int) - 0) - (0 - 1) ≠ (0 - 1) - (0 - 0)) ∧
    (((0 : Int) - 0) + (0 - 1) = (0 - 1) + (0 - 0)) := by
  decide

theorem bundleC_universal_abelian_difference_form {R : Type} [G : OrdAddGroupUnit R]
    (cNum cDen : Int) (hcNum : 0 ≤ cNum) (hcDen : 0 < cDen)
    (M tauX tauY tauU tauXU hX hY hU hUV_sum hUVW d1 d2 dXY : R)
    (hsubmod_H : G.le (G.add hUV_sum hUVW) (zsmul 4 hU))
    (hd1_def : G.add d1 hU = hUV_sum)
    (hd2_def : G.add d2 (G.add hU (G.add hX hY)) = hUVW)
    (hdXY_def : G.add (zsmul 2 dXY) (G.add hX hY) = zsmul 2 hU)
    (hdiag_sum : G.le (zsmul cDen M) (G.add (zsmul (2 * cDen) tauU) (zsmul cNum d1)))
    (ho23_diff : G.le (zsmul cDen M) (G.add (zsmul (2 * cDen) tauXU) (zsmul cNum d2)))
    (hconv_diff : G.le (zsmul 2 tauU) (G.add (G.add tauX tauY) dXY))
    (hcond_diff : G.le (zsmul 2 tauXU) (G.add (G.add tauX tauY) dXY)) :
    G.le (zsmul (2 * cDen) M)
      (G.add (zsmul (2 * cDen) (G.add tauX tauY)) (zsmul (2 * (cNum + cDen)) dXY)) := by

  have hd_sum : G.le (G.add d1 d2) (zsmul 2 dXY) := by
    let C := G.add (zsmul 2 hU) (G.add hX hY)
    have hlhs_eq : G.add (G.add d1 d2) C = G.add hUV_sum hUVW := by
      rw [← hd1_def, ← hd2_def]
      dsimp only [C]
      have h2u : zsmul 2 hU = G.add hU hU := by simp [zsmul, nsmul, G.zero_add]
      rw [h2u]
      let sXY := G.add hX hY
      change G.add (G.add d1 d2) (G.add (G.add hU hU) sXY) = G.add (G.add d1 hU) (G.add d2 (G.add hU sXY))
      calc G.add (G.add d1 d2) (G.add (G.add hU hU) sXY)
          = G.add (G.add d1 d2) (G.add hU (G.add hU sXY)) := by rw [G.add_assoc hU hU sXY]
        _ = G.add d1 (G.add d2 (G.add hU (G.add hU sXY))) := G.add_assoc _ _ _
        _ = G.add d1 (G.add (G.add d2 hU) (G.add hU sXY)) := by rw [← G.add_assoc d2 hU]
        _ = G.add d1 (G.add (G.add hU d2) (G.add hU sXY)) := by rw [G.add_comm d2 hU]
        _ = G.add d1 (G.add hU (G.add d2 (G.add hU sXY))) := by rw [G.add_assoc hU d2]
        _ = G.add (G.add d1 hU) (G.add d2 (G.add hU sXY)) := (G.add_assoc _ _ _).symm
    have hrhs_eq : G.add (zsmul 2 dXY) C = zsmul 4 hU := by
      dsimp only [C]
      have hre : G.add (zsmul 2 dXY) (G.add (zsmul 2 hU) (G.add hX hY)) =
          G.add (zsmul 2 hU) (G.add (zsmul 2 dXY) (G.add hX hY)) := by
        rw [← G.add_assoc, G.add_comm (zsmul 2 dXY) (zsmul 2 hU), G.add_assoc]
      rw [hre, hdXY_def, ← zsmul_add_left]
      rfl
    have hleC : G.le (G.add (G.add d1 d2) C) (G.add (zsmul 2 dXY) C) := by
      rw [hlhs_eq, hrhs_eq]; exact hsubmod_H
    have hcan := add_le_add_right hleC (G.neg C)
    rw [G.add_assoc (G.add d1 d2), G.add_assoc (zsmul 2 dXY), add_right_neg, add_zero, add_zero] at hcan
    exact hcan
  exact F2SpaceV8.bundleC_universal_symbolic_c_plus_1 cNum cDen hcNum hcDen
    M tauX tauY tauU tauXU d1 d2 dXY hdiag_sum ho23_diff hd_sum hconv_diff hcond_diff

theorem gate_Sc_from_lam_one_third {R : Type} [G : OrdAddGroupUnit R]
    (cNum cDen : Int) (hcDen : 0 < cDen)
    (rho r1 sigma : R)
    (hshannon : G.le (G.add (zsmul 3 rho) r1) (zsmul 3 sigma))
    (hgate : G.le (zsmul (2 * cDen + cNum) sigma) (zsmul (3 * cDen) rho)) :
    G.le (zsmul cDen r1) (zsmul (cDen - cNum) sigma) := by
  have hsc := zsmul_mono_of_nonneg (by omega : 0 ≤ cDen) hshannon
  rw [zsmul_add_right, ← zsmul_mul, ← zsmul_mul] at hsc
  have h3c : cDen * 3 = 3 * cDen := by omega
  rw [h3c] at hsc
  have h1 := G.le_trans (add_le_add_right hgate (zsmul cDen r1)) hsc
  have hsub := G.add_le_add_left (G.neg (zsmul (2 * cDen + cNum) sigma)) h1
  rw [← G.add_assoc, G.add_left_neg, G.zero_add, ← zsmul_neg_left, ← zsmul_add_left] at hsub
  have hcoef : -(2 * cDen + cNum) + 3 * cDen = cDen - cNum := by omega
  rw [hcoef] at hsub
  exact hsub

def kChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => kChoose n j + kChoose n (j + 1)

theorem kChoose_gt_zero : ∀ {n j : Nat}, n < j → kChoose n j = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j + 1, h => by
    simp only [kChoose, kChoose_gt_zero (Nat.lt_of_succ_lt_succ h),
      kChoose_gt_zero (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self j))]

theorem kChoose_self : ∀ n : Nat, kChoose n n = 1
  | 0 => rfl
  | n + 1 => by simp only [kChoose, kChoose_self n, kChoose_gt_zero (Nat.lt_succ_self n), Nat.add_zero]

def binomPartSum (D a b : Nat) : Nat → Nat
  | 0 => b ^ D
  | j + 1 => binomPartSum D a b j + kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1))

theorem binomPartSum_mono (D a b : Nat) :
    ∀ {m1 m2 : Nat}, m1 ≤ m2 → binomPartSum D a b m1 ≤ binomPartSum D a b m2 := by
  intro m1 m2 h
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem term_le_binomPartSum (D a b : Nat) {j m : Nat} (hjm : j ≤ m) :
    kChoose D j * a ^ j * b ^ (D - j) ≤ binomPartSum D a b m := by
  have hbase : kChoose D j * a ^ j * b ^ (D - j) ≤ binomPartSum D a b j := by
    cases j with
    | zero => simp [binomPartSum, kChoose]
    | succ j' => exact Nat.le_add_left _ _
  exact Nat.le_trans hbase (binomPartSum_mono D a b hjm)

theorem binomPartSum_succ_split (D a b : Nat) :
    ∀ m : Nat, m ≤ D →
      binomPartSum (D + 1) a b m + kChoose D m * a ^ (m + 1) * b ^ (D - m) =
      b * binomPartSum D a b m + a * binomPartSum D a b m
  | 0, _ => by
    simp only [binomPartSum, kChoose, Nat.pow_succ, Nat.pow_zero, Nat.sub_zero, Nat.one_mul]
    rw [Nat.mul_comm (b ^ D) b, Nat.mul_comm a (b ^ D)]
  | j + 1, hj => by
    have ih := binomPartSum_succ_split D a b j (by omega)
    simp only [binomPartSum]
    have hpas : kChoose (D + 1) (j + 1) = kChoose D j + kChoose D (j + 1) := rfl
    have hsub1 : D + 1 - (j + 1) = D - j := by omega
    have hsub2 : D - j = (D - (j + 1)) + 1 := by omega
    have hb_term : b * (kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1))) =
        kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - j) := by
      rw [hsub2, Nat.pow_succ]
      calc b * (kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1)))
          = (kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1))) * b := Nat.mul_comm _ _
        _ = kChoose D (j + 1) * a ^ (j + 1) * (b ^ (D - (j + 1)) * b) := Nat.mul_assoc _ _ _
    have ha_term : a * (kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1))) =
        kChoose D (j + 1) * a ^ (j + 1 + 1) * b ^ (D - (j + 1)) := by
      rw [Nat.pow_succ a (j + 1)]
      calc a * (kChoose D (j + 1) * a ^ (j + 1) * b ^ (D - (j + 1)))
          = (kChoose D (j + 1) * a ^ (j + 1) * a) * b ^ (D - (j + 1)) := by
              rw [Nat.mul_comm a, Nat.mul_assoc (kChoose D (j + 1) * a ^ (j + 1)),
                  Nat.mul_comm (b ^ (D - (j + 1))) a, ← Nat.mul_assoc]
        _ = kChoose D (j + 1) * (a ^ (j + 1) * a) * b ^ (D - (j + 1)) := by
              rw [Nat.mul_assoc (kChoose D (j + 1))]
    rw [hpas, hsub1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, hb_term, ha_term]
    omega

theorem binomial_expansion_nat (a b : Nat) :
    ∀ D : Nat, binomPartSum D a b D = (a + b) ^ D
  | 0 => by simp [binomPartSum]
  | D + 1 => by
    have hsplit := binomPartSum_succ_split D a b D (Nat.le_refl D)
    have hlast : kChoose (D + 1) (D + 1) * a ^ (D + 1) * b ^ (D + 1 - (D + 1)) =
        kChoose D D * a ^ (D + 1) * b ^ (D - D) := by
      rw [kChoose_self (D + 1), kChoose_self D, Nat.sub_self, Nat.sub_self]
    simp only [binomPartSum]
    rw [hlast, hsplit, ← Nat.add_mul, Nat.add_comm b a, binomial_expansion_nat a b D,
        Nat.pow_succ, Nat.mul_comm]

def skelCard (D k N : Nat) : Nat :=
  binomPartSum D (N - 1) 2 (min k D)

def skelSumCard (D k N : Nat) : Nat :=
  binomPartSum D (2 * (N - 1)) 3 (min (2 * k) D)

theorem theorem_O1_18_dichotomy_base_case (D k N : Nat) (hN : 1 ≤ N) (h2k : D ≤ 2 * k) :
    skelSumCard D k N = (2 * N + 1) ^ D := by
  dsimp only [skelSumCard]
  rw [Nat.min_eq_right h2k, binomial_expansion_nat]
  have hbase : 2 * (N - 1) + 3 = 2 * N + 1 := by omega
  rw [hbase]

theorem theorem_O1_18_strictly_porous_lt (D k N : Nat) (h2k : 2 * k < D) (hN : 2 ≤ N) :
    skelSumCard D k N < (2 * N + 1) ^ D := by
  dsimp only [skelSumCard]
  rw [Nat.min_eq_left (Nat.le_of_lt h2k)]
  have hfull : (2 * N + 1) ^ D = binomPartSum D (2 * (N - 1)) 3 D := by
    rw [binomial_expansion_nat, show 2 * (N - 1) + 3 = 2 * N + 1 by omega]
  rw [hfull]
  have hDpos : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rcases hDpos with ⟨D', rfl⟩
  have hmono := binomPartSum_mono (D' + 1) (2 * (N - 1)) 3 (show 2 * k ≤ D' by omega)
  simp only [binomPartSum]
  have hpos_last : 0 < kChoose (D' + 1) (D' + 1) * (2 * (N - 1)) ^ (D' + 1) * 3 ^ (D' + 1 - (D' + 1)) := by
    rw [kChoose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.pow_pos (by omega : 0 < 2 * (N - 1))
  omega

def inSkelK (D k N : Nat) (x : Fin D → Nat) : Prop :=
  (∀ i : Fin D, x i ≤ N) ∧
  ((List.finRange D).countP (fun i => decide (0 < x i ∧ x i < N))) ≤ k

def finConsZero {D : Nat} (x : Fin D → Nat) : Fin (D + 1) → Nat :=
  fun i => if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩

theorem finRange_succ_eq (D : Nat) :
    List.finRange (D + 1) = ⟨0, Nat.zero_lt_succ D⟩ :: (List.finRange D).map Fin.succ :=
  List.finRange_succ

theorem theorem_O1_18_hyperplane_peel_slice (D k N : Nat) (x : Fin D → Nat) :
    inSkelK (D + 1) k N (finConsZero x) ↔ inSkelK D k N x := by
  have hcount :
      (List.finRange (D + 1)).countP (fun i => decide (0 < finConsZero x i ∧ finConsZero x i < N)) =
      (List.finRange D).countP (fun i => decide (0 < x i ∧ x i < N)) := by
    rw [finRange_succ_eq, List.countP_cons]
    have h0 : decide (0 < finConsZero x ⟨0, Nat.zero_lt_succ D⟩ ∧ finConsZero x ⟨0, Nat.zero_lt_succ D⟩ < N) = false := by
      simp [finConsZero]
    rw [h0]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.countP_map]
    have hfn : ((fun i => decide (0 < finConsZero x i ∧ finConsZero x i < N)) ∘ Fin.succ) =
        (fun i => decide (0 < x i ∧ x i < N)) := by
      funext i
      simp [Function.comp, finConsZero, Fin.succ]
    rw [hfn]
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨fun i => ?_, hcount ▸ hc⟩
    have hi := hb i.succ
    simpa [finConsZero, Fin.succ] using hi
  · rintro ⟨hb, hc⟩
    refine ⟨fun i => ?_, hcount.symm ▸ hc⟩
    dsimp only [finConsZero]
    if h0 : i.val = 0 then
      simp [h0]
    else
      simp only [h0, ↓reduceDIte]
      exact hb ⟨i.val - 1, by omega⟩

def peelNumProd (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => f (base + s) * peelNumProd f base s

def peelDenProd (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => f (base + s + 1) * peelDenProd f base s

theorem theorem_O1_18_peel_telescoping (f : Nat → Nat) (base : Nat) :
    ∀ s : Nat, peelNumProd f base s * f (base + s) = peelDenProd f base s * f base
  | 0 => by simp [peelNumProd, peelDenProd]
  | s + 1 => by
    have ih := theorem_O1_18_peel_telescoping f base s
    simp only [peelNumProd, peelDenProd]
    have hadd : base + (s + 1) = base + s + 1 := by omega
    rw [hadd]
    calc (f (base + s) * peelNumProd f base s) * f (base + s + 1)
        = f (base + s + 1) * (peelNumProd f base s * f (base + s)) := by
            rw [Nat.mul_comm (f (base + s) * peelNumProd f base s),
                Nat.mul_comm (f (base + s)) (peelNumProd f base s)]
      _ = f (base + s + 1) * (peelDenProd f base s * f base) := by rw [ih]
      _ = (f (base + s + 1) * peelDenProd f base s) * f base := (Nat.mul_assoc _ _ _).symm

theorem skelCard_le_base2_mul_pow (D k N : Nat) (hN : 2 ≤ N) (hkD : k ≤ D) :
    skelCard D k N ≤ skelCard D k 2 * (N - 1) ^ k := by
  dsimp only [skelCard]
  rw [Nat.min_eq_left hkD, show (2 : Nat) - 1 = 1 by decide]
  have hgen : ∀ m : Nat, m ≤ k →
      binomPartSum D (N - 1) 2 m ≤ binomPartSum D 1 2 m * (N - 1) ^ k := by
    intro m; induction m with
    | zero =>
      intro _
      simp only [binomPartSum]
      have hp : 1 ≤ (N - 1) ^ k := Nat.pow_pos (by omega : 0 < N - 1)
      have := Nat.mul_le_mul_left (2 ^ D) hp
      simpa using this
    | succ j ih =>
      intro hjk
      simp only [binomPartSum, Nat.one_pow, Nat.mul_one]
      rw [Nat.add_mul]
      have h1 := ih (by omega)
      have hpow : (N - 1) ^ (j + 1) ≤ (N - 1) ^ k := Nat.pow_le_pow_right (by omega : 0 < N - 1) hjk
      have h2 : kChoose D (j + 1) * (N - 1) ^ (j + 1) * 2 ^ (D - (j + 1)) ≤
          kChoose D (j + 1) * 2 ^ (D - (j + 1)) * (N - 1) ^ k := by
        have hre : kChoose D (j + 1) * (N - 1) ^ (j + 1) * 2 ^ (D - (j + 1)) =
            kChoose D (j + 1) * 2 ^ (D - (j + 1)) * (N - 1) ^ (j + 1) := by
          rw [Nat.mul_assoc (kChoose D (j + 1)), Nat.mul_comm ((N - 1) ^ (j + 1)), ← Nat.mul_assoc]
        rw [hre]
        exact Nat.mul_le_mul_left _ hpow
      exact Nat.add_le_add h1 h2
  exact hgen k (Nat.le_refl k)

theorem theorem_O1_18_poly_density_sufficient (D k N : Nat)
    (h2k : 2 * k ≤ D) (hN : 2 ≤ N)
    (hcond : (skelCard D k 2) ^ 5 <
      (kChoose (2 * k) k) ^ 4 * kChoose D (2 * k) * 2 ^ (6 * k) * 3 ^ (D - 2 * k) * (N - 1) ^ k) :
    (skelCard D k N) ^ 5 < (skelCard (2 * k) k N) ^ 4 * skelSumCard D k N := by
  let M := N - 1
  have hM_pos : 0 < M := by omega
  have hA_ub : skelCard D k N ≤ skelCard D k 2 * M ^ k :=
    skelCard_le_base2_mul_pow D k N hN (by omega)
  have hA5_ub : (skelCard D k N) ^ 5 ≤ (skelCard D k 2) ^ 5 * M ^ (5 * k) := by
    have h := Nat.pow_le_pow_left hA_ub 5
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 5] at h
    exact h
  have hA2k_lb : kChoose (2 * k) k * 2 ^ k * M ^ k ≤ skelCard (2 * k) k N := by
    dsimp only [skelCard]
    rw [Nat.min_eq_left (by omega : k ≤ 2 * k)]
    have ht := term_le_binomPartSum (2 * k) M 2 (j := k) (m := k) (Nat.le_refl k)
    have hsub : 2 * k - k = k := by omega
    rw [hsub, Nat.mul_assoc (kChoose (2 * k) k), Nat.mul_comm (M ^ k) (2 ^ k), ← Nat.mul_assoc] at ht
    exact ht
  have hA2k4_lb : (kChoose (2 * k) k) ^ 4 * 2 ^ (4 * k) * M ^ (4 * k) ≤ (skelCard (2 * k) k N) ^ 4 := by
    have h := Nat.pow_le_pow_left hA2k_lb 4
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 4] at h
    exact h
  have hAA_lb : kChoose D (2 * k) * 2 ^ (2 * k) * 3 ^ (D - 2 * k) * M ^ (2 * k) ≤ skelSumCard D k N := by
    dsimp only [skelSumCard]
    rw [Nat.min_eq_left h2k]
    have ht := term_le_binomPartSum D (2 * M) 3 (j := 2 * k) (m := 2 * k) (Nat.le_refl (2 * k))
    rw [Nat.mul_pow 2 M (2 * k)] at ht
    have hre : kChoose D (2 * k) * (2 ^ (2 * k) * M ^ (2 * k)) * 3 ^ (D - 2 * k) =
        kChoose D (2 * k) * 2 ^ (2 * k) * 3 ^ (D - 2 * k) * M ^ (2 * k) := by
      calc kChoose D (2 * k) * (2 ^ (2 * k) * M ^ (2 * k)) * 3 ^ (D - 2 * k)
          = (kChoose D (2 * k) * 2 ^ (2 * k)) * (M ^ (2 * k) * 3 ^ (D - 2 * k)) := by
              rw [← Nat.mul_assoc (kChoose D (2 * k)), Nat.mul_assoc (kChoose D (2 * k) * 2 ^ (2 * k))]
        _ = (kChoose D (2 * k) * 2 ^ (2 * k)) * (3 ^ (D - 2 * k) * M ^ (2 * k)) := by
              rw [Nat.mul_comm (M ^ (2 * k))]
        _ = kChoose D (2 * k) * 2 ^ (2 * k) * 3 ^ (D - 2 * k) * M ^ (2 * k) := (Nat.mul_assoc _ _ _).symm
    rw [hre] at ht
    exact ht
  have hrhs_lb : (kChoose (2 * k) k) ^ 4 * kChoose D (2 * k) * 2 ^ (6 * k) * 3 ^ (D - 2 * k) * M ^ k * M ^ (5 * k) ≤
      (skelCard (2 * k) k N) ^ 4 * skelSumCard D k N := by
    have hmul := Nat.mul_le_mul hA2k4_lb hAA_lb
    have hre :
        ((kChoose (2 * k) k) ^ 4 * 2 ^ (4 * k) * M ^ (4 * k)) *
        (kChoose D (2 * k) * 2 ^ (2 * k) * 3 ^ (D - 2 * k) * M ^ (2 * k)) =
        (kChoose (2 * k) k) ^ 4 * kChoose D (2 * k) * 2 ^ (6 * k) * 3 ^ (D - 2 * k) * M ^ k * M ^ (5 * k) := by
      have h2exp : 2 ^ (4 * k) * 2 ^ (2 * k) = 2 ^ (6 * k) := by
        rw [← Nat.pow_add, show 4 * k + 2 * k = 6 * k by omega]
      have hMexp : M ^ (4 * k) * M ^ (2 * k) = M ^ k * M ^ (5 * k) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show 4 * k + 2 * k = k + 5 * k by omega]
      let c1 := (kChoose (2 * k) k) ^ 4
      let c2 := kChoose D (2 * k)
      let p2a := 2 ^ (4 * k)
      let p2b := 2 ^ (2 * k)
      let p3 := 3 ^ (D - 2 * k)
      let ma := M ^ (4 * k)
      let mb := M ^ (2 * k)
      change (c1 * p2a * ma) * (c2 * p2b * p3 * mb) = c1 * c2 * 2 ^ (6 * k) * p3 * M ^ k * M ^ (5 * k)
      calc (c1 * p2a * ma) * (c2 * p2b * p3 * mb)
          = (c1 * c2) * (p2a * p2b) * p3 * (ma * mb) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = (c1 * c2) * 2 ^ (6 * k) * p3 * (M ^ k * M ^ (5 * k)) := by rw [h2exp, hMexp]
        _ = c1 * c2 * 2 ^ (6 * k) * p3 * M ^ k * M ^ (5 * k) := by simp only [Nat.mul_assoc]
    rw [hre] at hmul
    exact hmul
  have hstrict := Nat.mul_lt_mul_of_pos_right hcond (Nat.pow_pos hM_pos (n := 5 * k))
  exact Nat.lt_of_le_of_lt hA5_ub (Nat.lt_of_lt_of_le hstrict hrhs_lb)

theorem sub_one_pow_ge_half (e k : Nat) (hk : 1 ≤ k) (he : 20 ≤ e) (hk16 : k ≤ 16) :
    2 ^ (e * k - 1) ≤ (2 ^ e - 1) ^ k := by

  have hbern : ∀ (a : Nat), 2 * k ≤ a → a ^ k ≤ 2 * (a - 1) ^ k := by
    intro a ha
    have hind : ∀ j : Nat, j ≤ k → a ^ j * (a - j) ≤ a * (a - 1) ^ j := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j' ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep : a * (a - (j' + 1)) ≤ (a - j') * (a - 1) := by
          have ha1 : a - (j' + 1) = a - j' - 1 := by omega
          have h1 : (a - j') * (a - 1) + (a - j') = (a - j') * a := by
            calc (a - j') * (a - 1) + (a - j') = (a - j') * ((a - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = (a - j') * a := by rw [show (a - 1) + 1 = a by omega]
          have h2 : a * (a - j' - 1) + a = a * (a - j') := by
            calc a * (a - j' - 1) + a = a * ((a - j' - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = a * (a - j') := by rw [show (a - j' - 1) + 1 = a - j' by omega]
          rw [ha1]; rw [Nat.mul_comm (a - j') a] at h1; omega
        calc a ^ (j' + 1) * (a - (j' + 1))
            = a ^ j' * (a * (a - (j' + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ a ^ j' * ((a - j') * (a - 1)) := Nat.mul_le_mul_left _ hstep
          _ = (a ^ j' * (a - j')) * (a - 1) := (Nat.mul_assoc _ _ _).symm
          _ ≤ (a * (a - 1) ^ j') * (a - 1) := Nat.mul_le_mul_right _ hprev
          _ = a * (a - 1) ^ (j' + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hfin := hind k (Nat.le_refl k)
    have hhalf : a ≤ 2 * (a - k) := by omega
    have hmul := Nat.mul_le_mul_left (a ^ k) hhalf
    have h2 : 2 * (a ^ k * (a - k)) ≤ 2 * (a * (a - 1) ^ k) := Nat.mul_le_mul_left 2 hfin
    have hre1 : a ^ k * (2 * (a - k)) = 2 * (a ^ k * (a - k)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a ^ k) 2, Nat.mul_assoc]
    have hre2 : a ^ k * a ≤ (2 * (a - 1) ^ k) * a := by
      calc a ^ k * a ≤ 2 * (a * (a - 1) ^ k) := Nat.le_trans hmul (hre1 ▸ h2)
        _ = (2 * (a - 1) ^ k) * a := by rw [Nat.mul_comm a ((a - 1) ^ k), ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hre2 (by omega : 0 < a)
  have h2e_ge : 2 * k ≤ 2 ^ e := by
    have h20 : 2 ^ 20 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have h20val : (2 : Nat) ^ 20 = 1048576 := by decide
    have h32 : 2 * k ≤ 2 ^ 20 := by rw [h20val]; omega
    exact Nat.le_trans h32 h20
  have hb := hbern (2 ^ e) h2e_ge
  rw [← Nat.pow_mul] at hb
  have hek_pos : 1 ≤ e * k := Nat.mul_pos (by omega) hk
  have hpow : 2 ^ (e * k) = 2 * 2 ^ (e * k - 1) := by
    calc 2 ^ (e * k) = 2 ^ ((e * k - 1) + 1) := by rw [show (e * k - 1) + 1 = e * k by omega]
      _ = 2 * 2 ^ (e * k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hb
  exact Nat.le_of_mul_le_mul_left hb (by decide : 0 < 2)

theorem theorem_O1_18_D80_poly_density_certs :
    let P1 := 2 ^ 160 * 2 ^ 160
    let P2 := 2 ^ 160
    let P4 := 2 ^ 80
    let P10 := 2 ^ 32
    ((skelCard 80 1 P1) ^ 5 < (skelCard 2 1 P1) ^ 4 * skelSumCard 80 1 P1) ∧
    ((skelCard 80 2 P2) ^ 5 < (skelCard 4 2 P2) ^ 4 * skelSumCard 80 2 P2) ∧
    ((skelCard 80 4 P4) ^ 5 < (skelCard 8 4 P4) ^ 4 * skelSumCard 80 4 P4) ∧
    ((skelCard 80 10 P10) ^ 5 < (skelCard 20 10 P10) ^ 4 * skelSumCard 80 10 P10) := by
  have hP1 : (2 : Nat) ^ 159 * 2 ^ 160 ≤ (2 ^ 160 * 2 ^ 160 - 1) ^ 1 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have h := sub_one_pow_ge_half 320 1 (by decide) (by decide) (by decide)
    simpa [show 320 * 1 - 1 = 159 + 160 by decide] using h
  have hP2 : (2 : Nat) ^ 159 * 2 ^ 160 ≤ (2 ^ 160 - 1) ^ 2 := by
    rw [← Nat.pow_add]
    have h := sub_one_pow_ge_half 160 2 (by decide) (by decide) (by decide)
    simpa [show 160 * 2 - 1 = 159 + 160 by decide] using h
  have hP4 : (2 : Nat) ^ 159 * 2 ^ 160 ≤ (2 ^ 80 - 1) ^ 4 := by
    rw [← Nat.pow_add]
    have h := sub_one_pow_ge_half 80 4 (by decide) (by decide) (by decide)
    simpa [show 80 * 4 - 1 = 159 + 160 by decide] using h
  have hP10 : (2 : Nat) ^ 159 * 2 ^ 160 ≤ (2 ^ 32 - 1) ^ 10 := by
    rw [← Nat.pow_add]
    have h := sub_one_pow_ge_half 32 10 (by decide) (by decide) (by decide)
    simpa [show 32 * 10 - 1 = 159 + 160 by decide] using h
  have hc1 : (skelCard 80 1 2) ^ 5 <
      (kChoose 2 1) ^ 4 * kChoose 80 2 * 2 ^ 6 * 3 ^ 78 * (2 ^ 159 * 2 ^ 160) := by decide
  have hc2 : (skelCard 80 2 2) ^ 5 <
      (kChoose 4 2) ^ 4 * kChoose 80 4 * 2 ^ 12 * 3 ^ 76 * (2 ^ 159 * 2 ^ 160) := by decide
  have hc4 : (skelCard 80 4 2) ^ 5 <
      (kChoose 8 4) ^ 4 * kChoose 80 8 * 2 ^ 24 * 3 ^ 72 * (2 ^ 159 * 2 ^ 160) := by decide
  have hc10 : (skelCard 80 10 2) ^ 5 <
      (kChoose 20 10) ^ 4 * kChoose 80 20 * 2 ^ 60 * 3 ^ 60 * (2 ^ 159 * 2 ^ 160) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact theorem_O1_18_poly_density_sufficient 80 1 (2 ^ 160 * 2 ^ 160) (by decide) (by decide)
      (Nat.lt_of_lt_of_le hc1 (Nat.mul_le_mul_left _ hP1))
  · exact theorem_O1_18_poly_density_sufficient 80 2 (2 ^ 160) (by decide) (by decide)
      (Nat.lt_of_lt_of_le hc2 (Nat.mul_le_mul_left _ hP2))
  · exact theorem_O1_18_poly_density_sufficient 80 4 (2 ^ 80) (by decide) (by decide)
      (Nat.lt_of_lt_of_le hc4 (Nat.mul_le_mul_left _ hP4))
  · exact theorem_O1_18_poly_density_sufficient 80 10 (2 ^ 32) (by decide) (by decide)
      (Nat.lt_of_lt_of_le hc10 (Nat.mul_le_mul_left _ hP10))

def zgateUbRows : List WeightedRow := [

  { weight := 1, row := { entries := [(2, 1), (7, 1), (6, -1), (4, -1)], rhs := 0 } },

  { weight := 2, row := { entries := [(2, 1), (5, 1), (8, -1), (9, -1)], rhs := 0 } },

  { weight := 1, row := { entries := [(4, 1), (12, 1), (10, -1), (11, -1)], rhs := 0 } }
]

def zgateEqRows : List WeightedRow := [

  { weight := 1, row := { entries := [(6, 1), (0, -1), (1, -1)], rhs := 0 } },

  { weight := -1, row := { entries := [(7, 1), (3, -1), (0, -1)], rhs := 0 } },

  { weight := 2, row := { entries := [(8, 1), (1, -1), (0, -1)], rhs := 0 } },

  { weight := 2, row := { entries := [(9, 1), (1, -1), (0, -1)], rhs := 0 } },

  { weight := 1, row := { entries := [(10, 1), (5, -1)], rhs := 0 } },

  { weight := 1, row := { entries := [(11, 1), (5, -1)], rhs := 0 } },

  { weight := -1, row := { entries := [(12, 1), (0, -5), (1, 1)], rhs := 0 } }
]

def verifyExactLinearLe (expected : List SparseTerm) (rhs : Int)
    (ubRows eqRows : List WeightedRow) : Bool :=
  let weightsOk := ubRows.all (fun wr => decide (0 ≤ wr.weight))
  let (ubT, ubR) := combineWeightedRows ubRows
  let (eqT, eqR) := combineWeightedRows eqRows
  weightsOk && (mergeTerms eqT ubT == expected) && (eqR + ubR == rhs)

theorem verifyExactLinearLe_sound {R : Type} [G : OrdAddGroupUnit R]
    (expected : List SparseTerm) (rhs : Int)
    (ubRows eqRows : List WeightedRow) (x : Nat → R)
    (hcert : verifyExactLinearLe expected rhs ubRows eqRows = true)
    (hub : ∀ wr ∈ ubRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one))
    (heq : ∀ wr ∈ eqRows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) :
    G.le (evalTerms expected x) (zsmul rhs G.one) := by
  unfold verifyExactLinearLe at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨hwtOk, hT⟩, hR⟩
  have hwt : ∀ wr ∈ ubRows, 0 ≤ wr.weight := fun wr hwr =>
    of_decide_eq_true (List.all_eq_true.mp hwtOk wr hwr)
  have hubC := combineWeightedRows_ub_sound x ubRows hwt hub
  have heqC := combineWeightedRows_eq_sound x eqRows heq
  have hsum := add_le_add (G.le_refl (evalTerms (combineWeightedRows eqRows).1 x)) hubC
  rw [← evalTerms_mergeTerms, hT] at hsum
  rw [heqC, ← zsmul_add_left, hR] at hsum
  exact hsum

def zgateTarget : List SparseTerm := [(0, 1), (1, -6), (2, 3), (3, 1)]

theorem zgate_group_agnostic_farkas_valid :
    verifyExactLinearLe zgateTarget 0 zgateUbRows zgateEqRows = true ∧
    zgateUbRows.all (fun wr => decide (0 < wr.weight)) = true ∧
    F2SpaceV8.natGcdList (zgateUbRows.map (fun wr => wr.weight.natAbs) ++
      zgateEqRows.map (fun wr => wr.weight.natAbs)) = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem zgate_group_agnostic_abelian_sound {R : Type} [G : OrdAddGroupUnit R]
    (x : Nat → R)
    (hub : ∀ wr ∈ zgateUbRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one))
    (heq : ∀ wr ∈ zgateEqRows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) :
    G.le (G.add (zsmul 3 (x 2)) (G.add (x 3) (x 0))) (zsmul 6 (x 1)) := by
  have hle := verifyExactLinearLe_sound zgateTarget 0 zgateUbRows zgateEqRows x
    zgate_group_agnostic_farkas_valid.1 hub heq
  simp only [zgateTarget, evalTerms, zsmul_zero, add_zero, zsmul_neg_left, zsmul_one] at hle
  have hadd := add_le_add_right hle (zsmul 6 (x 1))
  rw [G.zero_add] at hadd
  have hcancel :
      G.add (G.add (x 0) (G.add (G.neg (zsmul 6 (x 1))) (G.add (zsmul 3 (x 2)) (x 3)))) (zsmul 6 (x 1)) =
      G.add (zsmul 3 (x 2)) (G.add (x 3) (x 0)) := by
    let a := x 0; let b := zsmul 6 (x 1); let c := zsmul 3 (x 2); let d := x 3
    change G.add (G.add a (G.add (G.neg b) (G.add c d))) b = G.add c (G.add d a)
    calc G.add (G.add a (G.add (G.neg b) (G.add c d))) b
        = G.add a (G.add (G.add (G.neg b) (G.add c d)) b) := G.add_assoc _ _ _
      _ = G.add a (G.add (G.add (G.add c d) (G.neg b)) b) := by rw [G.add_comm (G.neg b) (G.add c d)]
      _ = G.add a (G.add c d) := by rw [G.add_assoc (G.add c d), G.add_left_neg, add_zero]
      _ = G.add (G.add c d) a := G.add_comm _ _
      _ = G.add c (G.add d a) := G.add_assoc _ _ _
  rw [hcancel] at hadd
  exact hadd

theorem zgate_z4_exact_span_and_bijection_witnesses :
    let vAdd (u v : Int × Int × Int × Int) : Int × Int × Int × Int :=
      (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
    let vSub (u v : Int × Int × Int × Int) : Int × Int × Int × Int :=
      (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)
    let X1 : Int × Int × Int × Int := (1, 0, 0, 0)
    let X2 : Int × Int × Int × Int := (0, 1, 0, 0)
    let X3 : Int × Int × Int × Int := (0, 0, 1, 0)
    let Y2 : Int × Int × Int × Int := (0, 0, 0, 1)
    let S := vAdd X1 X2
    let Z2 := vSub S Y2
    let X3sum := vAdd S X3
    let Ydiff := vSub X1 Y2
    let X13 := vAdd X1 X3
    let X23 := vAdd X2 X3

    (vAdd X3 S = X3sum) ∧

    (vAdd X13 X2 = X3sum) ∧

    (vSub X1 Y2 = Ydiff) ∧ (vAdd X23 X1 = X3sum) ∧ (vSub X13 X1 = X3) ∧

    (vAdd Ydiff X2 = Z2) ∧ (vSub Z2 X2 = Ydiff) ∧

    (vSub X3sum Y2 = vAdd Z2 X3) ∧ (vAdd Y2 (vAdd Z2 X3) = X3sum) ∧

    (vAdd X1 Z2 = vAdd Ydiff S) ∧ (vSub (vAdd X1 Z2) S = Ydiff) := by
  decide

theorem abelian_fiber_sum_diff_bijection {A : Type} [GA : AbelianGroup A] (x1 x2 y2 : A) :
    let S := GA.add x1 x2
    GA.add x1 (asub S y2) = GA.add (asub x1 y2) S ∧
    asub (GA.add x1 (asub S y2)) S = asub x1 y2 := by
  dsimp only [asub]
  have h1 : GA.add x1 (GA.add (GA.add x1 x2) (GA.neg y2)) =
      GA.add (GA.add x1 (GA.neg y2)) (GA.add x1 x2) := by
    calc GA.add x1 (GA.add (GA.add x1 x2) (GA.neg y2))
        = GA.add x1 (GA.add (GA.neg y2) (GA.add x1 x2)) := by rw [GA.add_comm (GA.add x1 x2) (GA.neg y2)]
      _ = GA.add (GA.add x1 (GA.neg y2)) (GA.add x1 x2) := (GA.add_assoc _ _ _).symm
  refine ⟨h1, ?_⟩
  rw [h1, GA.add_assoc, ag_add_right_neg, ag_add_zero]

theorem group_agnostic_abelian_z_lam13_gate {R : Type} [G : OrdAddGroupUnit R]
    (cNum cDen : Int) (hcDen : 0 < cDen)
    (x : Nat → R) (rho r1 sigma : R)
    (hub : ∀ wr ∈ zgateUbRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one))
    (heq : ∀ wr ∈ zgateEqRows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one)
    (hsigma : G.add sigma (x 0) = x 1)
    (hrho : G.add rho (x 1) = x 2)
    (hr1 : G.add r1 (zsmul 2 (x 0)) = x 3)
    (hgate : G.le (zsmul (2 * cDen + cNum) sigma) (zsmul (3 * cDen) rho)) :
    G.le (zsmul cDen r1) (zsmul (cDen - cNum) sigma) := by
  have hz := zgate_group_agnostic_abelian_sound x hub heq
  have hshannon : G.le (G.add (zsmul 3 rho) r1) (zsmul 3 sigma) := by
    let C := G.add (zsmul 3 (x 1)) (zsmul 3 (x 0))
    have hlhs : G.add (G.add (zsmul 3 rho) r1) C = G.add (zsmul 3 (x 2)) (G.add (x 3) (x 0)) := by
      rw [← hrho, ← hr1, zsmul_add_right 3 rho (x 1)]
      dsimp only [C]
      have h30 : zsmul 3 (x 0) = G.add (zsmul 2 (x 0)) (x 0) := by
        have : (3 : Int) = 2 + 1 := rfl; rw [this, zsmul_add_left, zsmul_one]
      rw [h30]
      let p := zsmul 3 rho; let q := zsmul 3 (x 1); let u := zsmul 2 (x 0); let v := x 0
      change G.add (G.add p r1) (G.add q (G.add u v)) = G.add (G.add p q) (G.add (G.add r1 u) v)
      calc G.add (G.add p r1) (G.add q (G.add u v))
          = G.add p (G.add r1 (G.add q (G.add u v))) := G.add_assoc _ _ _
        _ = G.add p (G.add (G.add r1 q) (G.add u v)) := by rw [← G.add_assoc r1 q]
        _ = G.add p (G.add (G.add q r1) (G.add u v)) := by rw [G.add_comm r1 q]
        _ = G.add p (G.add q (G.add r1 (G.add u v))) := by rw [G.add_assoc q r1]
        _ = G.add (G.add p q) (G.add r1 (G.add u v)) := (G.add_assoc _ _ _).symm
        _ = G.add (G.add p q) (G.add (G.add r1 u) v) := by rw [← G.add_assoc r1 u v]
    have hrhs : G.add (zsmul 3 sigma) C = zsmul 6 (x 1) := by
      dsimp only [C]
      have hre : G.add (zsmul 3 sigma) (G.add (zsmul 3 (x 1)) (zsmul 3 (x 0))) =
          G.add (G.add (zsmul 3 sigma) (zsmul 3 (x 0))) (zsmul 3 (x 1)) := by
        rw [G.add_comm (zsmul 3 (x 1)) (zsmul 3 (x 0)), ← G.add_assoc]
      rw [hre, ← zsmul_add_right 3 sigma (x 0), hsigma, ← zsmul_add_left]
      rfl
    have hleC : G.le (G.add (G.add (zsmul 3 rho) r1) C) (G.add (zsmul 3 sigma) C) := by
      rw [hlhs, hrhs]; exact hz
    have hcan := add_le_add_right hleC (G.neg C)
    rw [G.add_assoc (G.add (zsmul 3 rho) r1), G.add_assoc (zsmul 3 sigma), add_right_neg, add_zero, add_zero] at hcan
    exact hcan
  exact gate_Sc_from_lam_one_third cNum cDen hcDen rho r1 sigma hshannon hgate

def fourCopyUbRows : List WeightedRow := [

  { weight := 3, row := { entries := [(3, 1), (5, 1), (2, -1), (6, -1)], rhs := 0 } },

  { weight := 6, row := { entries := [(3, 1), (8, 1), (2, -2), (0, -2)], rhs := 0 } },

  { weight := 3, row := { entries := [(6, 1), (0, 4), (8, -2)], rhs := 0 } },

  { weight := 4, row := { entries := [(2, 1), (4, 1), (1, -1), (5, -1)], rhs := 0 } },

  { weight := 2, row := { entries := [(2, 1), (7, 1), (1, -2), (0, -2)], rhs := 0 } },

  { weight := 1, row := { entries := [(5, 1), (0, 5), (1, -1), (7, -2)], rhs := 0 } }
]

def fourCopyTarget : List SparseTerm :=
  [(0, 1), (1, -9), (2, -9), (3, 9), (4, 4)]

theorem four_copy_m3_farkas_valid :
    verifyExactLinearLe fourCopyTarget 0 fourCopyUbRows [] = true ∧
    fourCopyUbRows.all (fun wr => decide (0 < wr.weight)) = true ∧
    F2SpaceV8.natGcdList (fourCopyUbRows.map (fun wr => wr.weight.natAbs)) = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem four_copy_m3_abelian_sound {R : Type} [G : OrdAddGroupUnit R]
    (x : Nat → R)
    (hub : ∀ wr ∈ fourCopyUbRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one)) :
    G.le (G.add (zsmul 9 (x 3)) (G.add (zsmul 4 (x 4)) (x 0)))
         (G.add (zsmul 9 (x 2)) (zsmul 9 (x 1))) := by
  have hle := verifyExactLinearLe_sound fourCopyTarget 0 fourCopyUbRows [] x
    four_copy_m3_farkas_valid.1 hub (fun _ h => nomatch h)
  simp only [fourCopyTarget, evalTerms, zsmul_zero, add_zero, zsmul_neg_left, zsmul_one] at hle
  let rhs := G.add (zsmul 9 (x 2)) (zsmul 9 (x 1))
  have hadd := add_le_add_right hle rhs
  rw [G.zero_add] at hadd
  have hcancel :
      G.add (G.add (x 0) (G.add (G.neg (zsmul 9 (x 1)))
        (G.add (G.neg (zsmul 9 (x 2))) (G.add (zsmul 9 (x 3)) (zsmul 4 (x 4)))))) rhs =
      G.add (zsmul 9 (x 3)) (G.add (zsmul 4 (x 4)) (x 0)) := by
    let a := x 0; let b := zsmul 9 (x 1); let c := zsmul 9 (x 2)
    let d := zsmul 9 (x 3); let e := zsmul 4 (x 4)
    change G.add (G.add a (G.add (G.neg b) (G.add (G.neg c) (G.add d e)))) (G.add c b) =
      G.add d (G.add e a)
    calc G.add (G.add a (G.add (G.neg b) (G.add (G.neg c) (G.add d e)))) (G.add c b)
        = G.add a (G.add (G.add (G.neg b) (G.add (G.neg c) (G.add d e))) (G.add c b)) :=
            G.add_assoc _ _ _
      _ = G.add a (G.add (G.neg b) (G.add (G.add (G.neg c) (G.add d e)) (G.add c b))) := by
            rw [G.add_assoc (G.neg b)]
      _ = G.add a (G.add (G.neg b) (G.add (G.add (G.add d e) (G.neg c)) (G.add c b))) := by
            rw [G.add_comm (G.neg c) (G.add d e)]
      _ = G.add a (G.add (G.neg b) (G.add (G.add d e) (G.add (G.neg c) (G.add c b)))) := by
            rw [G.add_assoc (G.add d e)]
      _ = G.add a (G.add (G.neg b) (G.add (G.add d e) b)) := by
            rw [← G.add_assoc (G.neg c) c b, G.add_left_neg, G.zero_add]
      _ = G.add a (G.add (G.add (G.add d e) b) (G.neg b)) := by
            rw [G.add_comm (G.neg b) (G.add (G.add d e) b)]
      _ = G.add a (G.add d e) := by
            rw [G.add_assoc (G.add d e), add_right_neg, add_zero]
      _ = G.add (G.add d e) a := G.add_comm _ _
      _ = G.add d (G.add e a) := G.add_assoc _ _ _
  rw [hcancel] at hadd
  exact hadd

theorem four_copy_m3_sigma_bound {R : Type} [G : OrdAddGroupUnit R]
    (x : Nat → R) (sigma sigma3 E1 : R)
    (hub : ∀ wr ∈ fourCopyUbRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one))
    (hsigma : G.add sigma (x 0) = x 1)
    (hsigma3 : G.add sigma3 (x 2) = x 3)
    (hE1 : G.add E1 (zsmul 2 (x 0)) = x 4) :
    G.le (G.add (zsmul 9 sigma3) (zsmul 4 E1)) (zsmul 9 sigma) := by
  have h4 := four_copy_m3_abelian_sound x hub
  let C := G.add (zsmul 9 (x 2)) (zsmul 9 (x 0))
  have hlhs : G.add (G.add (zsmul 9 sigma3) (zsmul 4 E1)) C =
      G.add (zsmul 9 (x 3)) (G.add (zsmul 4 (x 4)) (x 0)) := by
    rw [← hsigma3, ← hE1, zsmul_add_right 9 sigma3 (x 2), zsmul_add_right 4 E1 (zsmul 2 (x 0))]
    rw [← zsmul_mul 4 2 (x 0)]
    dsimp only [C]
    have h90 : zsmul 9 (x 0) = G.add (zsmul (4 * 2) (x 0)) (x 0) := by
      have : (9 : Int) = 4 * 2 + 1 := rfl
      rw [this, zsmul_add_left, zsmul_one]
    rw [h90]
    let p := zsmul 9 sigma3; let q := zsmul 9 (x 2)
    let u := zsmul 4 E1; let v := zsmul (4 * 2) (x 0); let w := x 0
    change G.add (G.add p u) (G.add q (G.add v w)) = G.add (G.add p q) (G.add (G.add u v) w)
    calc G.add (G.add p u) (G.add q (G.add v w))
        = G.add p (G.add u (G.add q (G.add v w))) := G.add_assoc _ _ _
      _ = G.add p (G.add (G.add u q) (G.add v w)) := by rw [← G.add_assoc u q]
      _ = G.add p (G.add (G.add q u) (G.add v w)) := by rw [G.add_comm u q]
      _ = G.add p (G.add q (G.add u (G.add v w))) := by rw [G.add_assoc q u]
      _ = G.add (G.add p q) (G.add u (G.add v w)) := (G.add_assoc _ _ _).symm
      _ = G.add (G.add p q) (G.add (G.add u v) w) := by rw [← G.add_assoc u v w]
  have hrhs : G.add (zsmul 9 sigma) C = G.add (zsmul 9 (x 2)) (zsmul 9 (x 1)) := by
    dsimp only [C]
    rw [G.add_comm (zsmul 9 (x 2)) (zsmul 9 (x 0)), ← G.add_assoc,
        ← zsmul_add_right 9 sigma (x 0), hsigma, G.add_comm]
  have hleC : G.le (G.add (G.add (zsmul 9 sigma3) (zsmul 4 E1)) C) (G.add (zsmul 9 sigma) C) := by
    rw [hlhs, hrhs]; exact h4
  have hcan := add_le_add_right hleC (G.neg C)
  rw [G.add_assoc (G.add (zsmul 9 sigma3) (zsmul 4 E1)), G.add_assoc (zsmul 9 sigma),
      add_right_neg, add_zero, add_zero] at hcan
  exact hcan

theorem master_k_z5_exact_span_and_bijection_witnesses :
    let vAdd (u v : Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int :=
      (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2 + v.2.2.2.2)
    let vSub (u v : Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int :=
      (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2.1 - v.2.2.2.1, u.2.2.2.2 - v.2.2.2.2)
    let vScale (c : Int) (u : Int × Int × Int × Int × Int) : Int × Int × Int × Int × Int :=
      (c * u.1, c * u.2.1, c * u.2.2.1, c * u.2.2.2.1, c * u.2.2.2.2)
    let vComb (cs : List Int) (vs : List (Int × Int × Int × Int × Int)) :
        Int × Int × Int × Int × Int :=
      (List.zip cs vs).foldl (fun acc p => vAdd acc (vScale p.1 p.2)) (0, 0, 0, 0, 0)
    let X1 : Int × Int × Int × Int × Int := (1, 0, 0, 0, 0)
    let X2 : Int × Int × Int × Int × Int := (0, 1, 0, 0, 0)
    let Tm : Int × Int × Int × Int × Int := (0, 0, 1, 0, 0)
    let Xk : Int × Int × Int × Int × Int := (0, 0, 0, 1, 0)
    let Y2 : Int × Int × Int × Int × Int := (0, 0, 0, 0, 1)
    let T := vAdd Tm Xk
    let S2 := vAdd X1 X2
    let Skm1 := vAdd S2 Tm
    let Sk := vAdd S2 T
    let Z2 := vSub S2 Y2
    let Yd := vSub X1 Y2
    let X1T := vAdd X1 T
    let X2T := vAdd X2 T
    let Z2T := vAdd Z2 T
    let AUB3 := [Y2, X2T, X1, Yd, X1T, X2]

    (vComb [1, 1] [Xk, Skm1] = Sk) ∧
    (vComb [0, 1] [Yd, Sk] = Sk) ∧
    (vComb [0, 1, 1] [Yd, Xk, Skm1] = Sk) ∧

    (vComb [1, 1] [X1T, X2] = Sk) ∧
    (vComb [0, 1] [Y2, Sk] = Sk) ∧
    (vComb [0, 1, 1] [Y2, X1T, X2] = Sk) ∧
    (vComb [-1, 1] [Y2, Sk] = Z2T) ∧
    (vComb [1, 1] [Y2, Z2T] = Sk) ∧

    (vComb [-1, 0, 1] [Y2, X2T, X1] = Yd) ∧
    (vComb [0, 1, 1] [Y2, X2T, X1] = Sk) ∧
    (vComb [1, 0, 0] [Yd, X1T, X2] = Yd) ∧
    (vComb [0, 1, 1] [Yd, X1T, X2] = Sk) ∧
    (vComb [1, 0, 0, 0, 0, 0] AUB3 = Y2) ∧
    (vComb [0, 0, 1, 0, 0, 0] AUB3 = X1) ∧
    (vComb [0, 0, 0, 0, 0, 1] AUB3 = X2) ∧
    (vComb [0, 0, -1, 0, 1, 0] AUB3 = T) ∧
    (vComb [1, 0, 1] [Yd, X1T, X2] = Z2) ∧
    (vComb [1, 0, -1] [Z2, X1T, X2] = Yd) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem master_k_abelian_group_identities {A : Type} [GA : AbelianGroup A]
    (x1 x2 tm xk y2 : A) :
    let T := GA.add tm xk
    let S2 := GA.add x1 x2
    let Skm1 := GA.add S2 tm
    let Sk := GA.add S2 T
    let Z2 := asub S2 y2
    let Yd := asub x1 y2
    let X1T := GA.add x1 T
    let X2T := GA.add x2 T

    (GA.add xk Skm1 = Sk) ∧

    (GA.add X1T x2 = Sk) ∧
    (asub Sk y2 = GA.add Z2 T) ∧
    (GA.add y2 (GA.add Z2 T) = Sk) ∧

    (GA.add X2T x1 = Sk) ∧
    (asub X1T x1 = T) ∧
    (GA.add Yd x2 = Z2) ∧
    (asub Z2 x2 = Yd) := by
  dsimp only [asub]
  have h1 : GA.add xk (GA.add (GA.add x1 x2) tm) = GA.add (GA.add x1 x2) (GA.add tm xk) := by
    rw [GA.add_comm xk, GA.add_assoc]
  have h2 : GA.add (GA.add x1 (GA.add tm xk)) x2 = GA.add (GA.add x1 x2) (GA.add tm xk) := by
    calc GA.add (GA.add x1 (GA.add tm xk)) x2
        = GA.add x1 (GA.add (GA.add tm xk) x2) := GA.add_assoc _ _ _
      _ = GA.add x1 (GA.add x2 (GA.add tm xk)) := by rw [GA.add_comm (GA.add tm xk) x2]
      _ = GA.add (GA.add x1 x2) (GA.add tm xk) := (GA.add_assoc _ _ _).symm
  have h3 : GA.add (GA.add (GA.add x1 x2) (GA.add tm xk)) (GA.neg y2) =
      GA.add (GA.add (GA.add x1 x2) (GA.neg y2)) (GA.add tm xk) := by
    calc GA.add (GA.add (GA.add x1 x2) (GA.add tm xk)) (GA.neg y2)
        = GA.add (GA.add x1 x2) (GA.add (GA.add tm xk) (GA.neg y2)) := GA.add_assoc _ _ _
      _ = GA.add (GA.add x1 x2) (GA.add (GA.neg y2) (GA.add tm xk)) := by
            rw [GA.add_comm (GA.add tm xk) (GA.neg y2)]
      _ = GA.add (GA.add (GA.add x1 x2) (GA.neg y2)) (GA.add tm xk) := (GA.add_assoc _ _ _).symm
  have h4 : GA.add y2 (GA.add (GA.add (GA.add x1 x2) (GA.neg y2)) (GA.add tm xk)) =
      GA.add (GA.add x1 x2) (GA.add tm xk) := by
    rw [← h3, GA.add_comm y2, GA.add_assoc, GA.add_left_neg, ag_add_zero]
  have h5 : GA.add (GA.add x2 (GA.add tm xk)) x1 = GA.add (GA.add x1 x2) (GA.add tm xk) := by
    calc GA.add (GA.add x2 (GA.add tm xk)) x1
        = GA.add x1 (GA.add x2 (GA.add tm xk)) := GA.add_comm _ _
      _ = GA.add (GA.add x1 x2) (GA.add tm xk) := (GA.add_assoc _ _ _).symm
  have h6 : GA.add (GA.add x1 (GA.add tm xk)) (GA.neg x1) = GA.add tm xk := by
    rw [GA.add_comm x1 (GA.add tm xk), GA.add_assoc, ag_add_right_neg, ag_add_zero]
  have h7 : GA.add (GA.add x1 (GA.neg y2)) x2 = GA.add (GA.add x1 x2) (GA.neg y2) := by
    calc GA.add (GA.add x1 (GA.neg y2)) x2
        = GA.add x1 (GA.add (GA.neg y2) x2) := GA.add_assoc _ _ _
      _ = GA.add x1 (GA.add x2 (GA.neg y2)) := by rw [GA.add_comm (GA.neg y2) x2]
      _ = GA.add (GA.add x1 x2) (GA.neg y2) := (GA.add_assoc _ _ _).symm
  have h8 : GA.add (GA.add (GA.add x1 x2) (GA.neg y2)) (GA.neg x2) = GA.add x1 (GA.neg y2) := by
    rw [← h7, GA.add_assoc, ag_add_right_neg, ag_add_zero]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

section InfiniteKCopyTowerAndC2A

def gsub {R : Type} [G : OrdAddGroupUnit R] (a b : R) : R := G.add a (G.neg b)

theorem gsub_add_cancel {R : Type} [G : OrdAddGroupUnit R] (a b : R) :
    G.add (gsub a b) b = a := by
  dsimp only [gsub]
  rw [G.add_assoc, G.add_left_neg, add_zero]

theorem le_of_add_le_add_right {R : Type} [G : OrdAddGroupUnit R] {a b c : R}
    (h : G.le (G.add a c) (G.add b c)) : G.le a b := by
  have h1 := add_le_add_right h (G.neg c)
  rw [G.add_assoc a c, G.add_assoc b c, add_right_neg, add_zero, add_zero] at h1
  exact h1

theorem zero_le_gsub_of_le {R : Type} [G : OrdAddGroupUnit R] {a b : R}
    (h : G.le a b) : G.le G.zero (gsub b a) := by
  have h1 := add_le_add_right h (G.neg a)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_gsub_le_zero {R : Type} [G : OrdAddGroupUnit R] {a b : R}
    (h : G.le (gsub a b) G.zero) : G.le a b := by
  have h1 := add_le_add_right h b
  rw [gsub_add_cancel, G.zero_add] at h1
  exact h1

theorem master_k_recurrence {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS hAux : Nat → R) (k : Nat) (hk : 3 ≤ k)
    (hA1 : G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k)))
    (hA2 : G.le (G.add (hS k) (hAux k)) (G.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : G.le (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1))))
                (G.add (hS 2) (nsmul 2 (hAux k)))) :
    G.le (G.add (nsmul 3 (hS k)) (G.add (hYdS (k - 1)) (hS (k - 2))))
         (G.add (nsmul 5 (hS (k - 1))) (hS 2)) := by
  have _ := hk
  have hA2_2 : G.le (G.add (nsmul 2 (hS k)) (nsmul 2 (hAux k)))
      (G.add (nsmul 4 (hS (k - 1))) (nsmul 4 (hS 1))) := by
    have h := nsmul_mono 2 hA2
    rw [nsmul_add_right, nsmul_add_right, ← nsmul_mul, ← nsmul_mul] at h
    exact h
  have h12 := add_le_add hA1 hA2_2
  have h123 := add_le_add h12 hA3
  let C := G.add (hYdS k) (G.add (nsmul 2 (hAux k)) (nsmul 4 (hS 1)))
  have h3k : nsmul 3 (hS k) = G.add (hS k) (nsmul 2 (hS k)) := by
    rw [show (3 : Nat) = 1 + 2 by decide, nsmul_add_left, nsmul_one]
  have h5km1 : nsmul 5 (hS (k - 1)) = G.add (hS (k - 1)) (nsmul 4 (hS (k - 1))) := by
    rw [show (5 : Nat) = 1 + 4 by decide, nsmul_add_left, nsmul_one]
  have hlhs :
      G.add (G.add (G.add (hS k) (hYdS (k - 1))) (G.add (nsmul 2 (hS k)) (nsmul 2 (hAux k))))
            (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1)))) =
      G.add (G.add (nsmul 3 (hS k)) (G.add (hYdS (k - 1)) (hS (k - 2)))) C := by
    rw [h3k]
    dsimp only [C]
    let a := hS k; let b := hYdS (k - 1); let c := nsmul 2 (hS k); let d := nsmul 2 (hAux k)
    let e := hYdS k; let f := hS (k - 2); let g := nsmul 4 (hS 1)
    change G.add (G.add (G.add a b) (G.add c d)) (G.add e (G.add f g)) =
      G.add (G.add (G.add a c) (G.add b f)) (G.add e (G.add d g))
    have hL1 : G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
      calc G.add (G.add a b) (G.add c d)
          = G.add a (G.add b (G.add c d)) := G.add_assoc _ _ _
        _ = G.add a (G.add (G.add b c) d) := by rw [← G.add_assoc b c d]
        _ = G.add a (G.add (G.add c b) d) := by rw [G.add_comm b c]
        _ = G.add a (G.add c (G.add b d)) := by rw [G.add_assoc c b d]
        _ = G.add (G.add a c) (G.add b d) := (G.add_assoc _ _ _).symm
    have hL2 : G.add (G.add b d) (G.add e (G.add f g)) =
        G.add (G.add b f) (G.add e (G.add d g)) := by
      calc G.add (G.add b d) (G.add e (G.add f g))
          = G.add b (G.add d (G.add e (G.add f g))) := G.add_assoc _ _ _
        _ = G.add b (G.add (G.add d e) (G.add f g)) := by rw [← G.add_assoc d e]
        _ = G.add b (G.add (G.add e d) (G.add f g)) := by rw [G.add_comm d e]
        _ = G.add b (G.add e (G.add d (G.add f g))) := by rw [G.add_assoc e d]
        _ = G.add b (G.add e (G.add (G.add d f) g)) := by rw [← G.add_assoc d f g]
        _ = G.add b (G.add e (G.add (G.add f d) g)) := by rw [G.add_comm d f]
        _ = G.add b (G.add e (G.add f (G.add d g))) := by rw [G.add_assoc f d g]
        _ = G.add b (G.add (G.add e f) (G.add d g)) := by rw [← G.add_assoc e f]
        _ = G.add b (G.add (G.add f e) (G.add d g)) := by rw [G.add_comm e f]
        _ = G.add b (G.add f (G.add e (G.add d g))) := by rw [G.add_assoc f e]
        _ = G.add (G.add b f) (G.add e (G.add d g)) := (G.add_assoc _ _ _).symm
    rw [hL1, G.add_assoc, hL2, ← G.add_assoc]
  have hrhs :
      G.add (G.add (G.add (hS (k - 1)) (hYdS k)) (G.add (nsmul 4 (hS (k - 1))) (nsmul 4 (hS 1))))
            (G.add (hS 2) (nsmul 2 (hAux k))) =
      G.add (G.add (nsmul 5 (hS (k - 1))) (hS 2)) C := by
    rw [h5km1]
    dsimp only [C]
    let a := hS (k - 1); let e := hYdS k; let c := nsmul 4 (hS (k - 1)); let g := nsmul 4 (hS 1)
    let s := hS 2; let d := nsmul 2 (hAux k)
    change G.add (G.add (G.add a e) (G.add c g)) (G.add s d) =
      G.add (G.add (G.add a c) s) (G.add e (G.add d g))
    have hR1 : G.add (G.add a e) (G.add c g) = G.add (G.add a c) (G.add e g) := by
      calc G.add (G.add a e) (G.add c g)
          = G.add a (G.add e (G.add c g)) := G.add_assoc _ _ _
        _ = G.add a (G.add (G.add e c) g) := by rw [← G.add_assoc e c g]
        _ = G.add a (G.add (G.add c e) g) := by rw [G.add_comm e c]
        _ = G.add a (G.add c (G.add e g)) := by rw [G.add_assoc c e g]
        _ = G.add (G.add a c) (G.add e g) := (G.add_assoc _ _ _).symm
    have hR2 : G.add (G.add e g) (G.add s d) = G.add s (G.add e (G.add d g)) := by
      calc G.add (G.add e g) (G.add s d)
          = G.add e (G.add g (G.add s d)) := G.add_assoc _ _ _
        _ = G.add e (G.add (G.add s d) g) := by rw [G.add_comm g (G.add s d)]
        _ = G.add e (G.add s (G.add d g)) := by rw [G.add_assoc s d g]
        _ = G.add (G.add e s) (G.add d g) := (G.add_assoc _ _ _).symm
        _ = G.add (G.add s e) (G.add d g) := by rw [G.add_comm e s]
        _ = G.add s (G.add e (G.add d g)) := G.add_assoc _ _ _
    rw [hR1, G.add_assoc, hR2, ← G.add_assoc]
  rw [hlhs, hrhs] at h123
  exact le_of_add_le_add_right h123

theorem L_monotone_add {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k))) :
    ∀ k, 2 ≤ k → G.le (G.add (hYdS 2) (hS k)) (G.add (hS 2) (hYdS k)) := by
  intro k hk
  have hshift : ∀ d : Nat, G.le (G.add (hYdS 2) (hS (d + 2))) (G.add (hS 2) (hYdS (d + 2))) := by
    intro d
    induction d with
    | zero => rw [G.add_comm (hYdS 2) (hS 2)]; exact G.le_refl _
    | succ d' ih =>
      have hstep := hA1 (d' + 3) (Nat.le_add_left 3 d')
      have hsub3 : d' + 3 - 1 = d' + 2 := Nat.add_sub_cancel (d' + 2) 1
      rw [hsub3] at hstep
      have hsum := add_le_add ih hstep
      let C := G.add (hS (d' + 2)) (hYdS (d' + 2))
      have hl : G.add (G.add (hYdS 2) (hS (d' + 2))) (G.add (hS (d' + 3)) (hYdS (d' + 2))) =
          G.add (G.add (hYdS 2) (hS (d' + 3))) C := by
        dsimp only [C]
        let a := hYdS 2; let b := hS (d' + 2); let c := hS (d' + 3); let e := hYdS (d' + 2)
        change G.add (G.add a b) (G.add c e) = G.add (G.add a c) (G.add b e)
        calc G.add (G.add a b) (G.add c e)
            = G.add a (G.add b (G.add c e)) := G.add_assoc _ _ _
          _ = G.add a (G.add (G.add b c) e) := by rw [← G.add_assoc b c e]
          _ = G.add a (G.add (G.add c b) e) := by rw [G.add_comm b c]
          _ = G.add a (G.add c (G.add b e)) := by rw [G.add_assoc c b e]
          _ = G.add (G.add a c) (G.add b e) := (G.add_assoc _ _ _).symm
      have hr : G.add (G.add (hS 2) (hYdS (d' + 2))) (G.add (hS (d' + 2)) (hYdS (d' + 3))) =
          G.add (G.add (hS 2) (hYdS (d' + 3))) C := by
        dsimp only [C]
        let a := hS 2; let e := hYdS (d' + 2); let b := hS (d' + 2); let c := hYdS (d' + 3)
        change G.add (G.add a e) (G.add b c) = G.add (G.add a c) (G.add b e)
        calc G.add (G.add a e) (G.add b c)
            = G.add a (G.add e (G.add b c)) := G.add_assoc _ _ _
          _ = G.add a (G.add (G.add b c) e) := by rw [G.add_comm e (G.add b c)]
          _ = G.add a (G.add (G.add c b) e) := by rw [G.add_comm b c]
          _ = G.add a (G.add c (G.add b e)) := by rw [G.add_assoc c b e]
          _ = G.add (G.add a c) (G.add b e) := (G.add_assoc _ _ _).symm
      rw [hl, hr] at hsum
      exact le_of_add_le_add_right hsum
  have hk_eq : (k - 2) + 2 = k := Nat.sub_add_cancel hk
  rw [← hk_eq]
  exact hshift (k - 2)

theorem L_monotone {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k))) :
    ∀ k, 2 ≤ k → G.le (gsub (hYdS 2) (hS 2)) (gsub (hYdS k) (hS k)) := by
  intro k hk
  have hadd := L_monotone_add hS hYdS hA1 k hk
  have hcancel :
      G.add (gsub (hYdS 2) (hS 2)) (G.add (hS 2) (hS k)) = G.add (hYdS 2) (hS k) := by
    rw [← G.add_assoc, gsub_add_cancel]
  have hcancelR :
      G.add (gsub (hYdS k) (hS k)) (G.add (hS 2) (hS k)) = G.add (hS 2) (hYdS k) := by
    rw [G.add_comm (hS 2) (hS k), ← G.add_assoc, gsub_add_cancel, G.add_comm]
  have hle : G.le (G.add (gsub (hYdS 2) (hS 2)) (G.add (hS 2) (hS k)))
                  (G.add (gsub (hYdS k) (hS k)) (G.add (hS 2) (hS k))) := by
    rw [hcancel, hcancelR]; exact hadd
  exact le_of_add_le_add_right hle

theorem sigma_step_recurrence {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS hAux : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hAux k)) (G.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → G.le (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1))))
                             (G.add (hS 2) (nsmul 2 (hAux k))))
    (m : Nat) (hm : 2 ≤ m) :
    let sigma (j : Nat) := gsub (hS (j + 1)) (hS j)
    let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
    G.le (G.add (nsmul 3 (sigma m)) E1) (G.add (sigma (m - 1)) (nsmul 2 (sigma 1))) := by
  have h3m1 : 3 ≤ m + 1 := Nat.succ_le_succ hm
  have hmk := master_k_recurrence hS hYdS hAux (m + 1) h3m1
    (hA1 (m + 1) h3m1) (hA2 (m + 1) h3m1) (hA3 (m + 1) h3m1)
  rw [Nat.add_sub_cancel m 1, Nat.succ_sub_succ_eq_sub m 1] at hmk
  have hLm := L_monotone_add hS hYdS hA1 m hm
  have hsum := add_le_add hmk hLm

  have hcore :
      G.le (G.add (nsmul 3 (hS (m + 1))) (G.add (hYdS 2) (hS (m - 1))))
           (G.add (nsmul 4 (hS m)) (nsmul 2 (hS 2))) := by
    let D := G.add (hYdS m) (hS m)
    have h54 : nsmul 5 (hS m) = G.add (nsmul 4 (hS m)) (hS m) := by
      rw [show (5 : Nat) = 4 + 1 by decide, nsmul_add_left, nsmul_one]
    have h2s : nsmul 2 (hS 2) = G.add (hS 2) (hS 2) := by
      rw [show (2 : Nat) = 1 + 1 by decide, nsmul_add_left, nsmul_one]
    have hl :
        G.add (G.add (nsmul 3 (hS (m + 1))) (G.add (hYdS m) (hS (m - 1)))) (G.add (hYdS 2) (hS m)) =
        G.add (G.add (nsmul 3 (hS (m + 1))) (G.add (hYdS 2) (hS (m - 1)))) D := by
      dsimp only [D]
      let a := nsmul 3 (hS (m + 1)); let b := hYdS m; let c := hS (m - 1)
      let d := hYdS 2; let e := hS m
      change G.add (G.add a (G.add b c)) (G.add d e) = G.add (G.add a (G.add d c)) (G.add b e)
      have hmid : G.add (G.add b c) (G.add d e) = G.add (G.add d c) (G.add b e) := by
        calc G.add (G.add b c) (G.add d e)
            = G.add b (G.add c (G.add d e)) := G.add_assoc _ _ _
          _ = G.add b (G.add (G.add c d) e) := by rw [← G.add_assoc c d e]
          _ = G.add b (G.add (G.add d c) e) := by rw [G.add_comm c d]
          _ = G.add (G.add b (G.add d c)) e := (G.add_assoc _ _ _).symm
          _ = G.add (G.add (G.add d c) b) e := by rw [G.add_comm b (G.add d c)]
          _ = G.add (G.add d c) (G.add b e) := G.add_assoc _ _ _
      rw [G.add_assoc a, hmid, ← G.add_assoc a]
    have hr :
        G.add (G.add (nsmul 5 (hS m)) (hS 2)) (G.add (hS 2) (hYdS m)) =
        G.add (G.add (nsmul 4 (hS m)) (nsmul 2 (hS 2))) D := by
      rw [h54, h2s]
      dsimp only [D]
      let a := nsmul 4 (hS m); let e := hS m; let s := hS 2; let b := hYdS m
      change G.add (G.add (G.add a e) s) (G.add s b) = G.add (G.add a (G.add s s)) (G.add b e)
      calc G.add (G.add (G.add a e) s) (G.add s b)
          = G.add (G.add a (G.add e s)) (G.add s b) := by rw [G.add_assoc a e s]
        _ = G.add a (G.add (G.add e s) (G.add s b)) := G.add_assoc _ _ _
        _ = G.add a (G.add e (G.add s (G.add s b))) := by rw [G.add_assoc e s]
        _ = G.add a (G.add e (G.add (G.add s s) b)) := by rw [← G.add_assoc s s b]
        _ = G.add a (G.add (G.add (G.add s s) b) e) := by rw [G.add_comm e]
        _ = G.add a (G.add (G.add s s) (G.add b e)) := by rw [G.add_assoc (G.add s s) b e]
        _ = G.add (G.add a (G.add s s)) (G.add b e) := (G.add_assoc _ _ _).symm
    rw [hl, hr] at hsum
    exact le_of_add_le_add_right hsum

  let sigma (j : Nat) := gsub (hS (j + 1)) (hS j)
  let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
  let C := G.add (nsmul 3 (hS m)) (G.add (nsmul 2 (hS 1)) (hS (m - 1)))
  have h3sig : G.add (nsmul 3 (sigma m)) (nsmul 3 (hS m)) = nsmul 3 (hS (m + 1)) := by
    rw [← nsmul_add_right, gsub_add_cancel]
  have h2sig1 : G.add (nsmul 2 (sigma 1)) (nsmul 2 (hS 1)) = nsmul 2 (hS 2) := by
    rw [← nsmul_add_right, gsub_add_cancel]
  have hsigm1 : G.add (sigma (m - 1)) (hS (m - 1)) = hS m := by
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hm)
    dsimp only [sigma]; rw [hm1, gsub_add_cancel]
  have hE1c : G.add E1 (nsmul 2 (hS 1)) = hYdS 2 := gsub_add_cancel _ _
  have hlhsC :
      G.add (G.add (nsmul 3 (sigma m)) E1) C =
      G.add (nsmul 3 (hS (m + 1))) (G.add (hYdS 2) (hS (m - 1))) := by
    dsimp only [C]
    let p := nsmul 3 (sigma m); let q := nsmul 3 (hS m)
    let u := E1; let v := nsmul 2 (hS 1); let w := hS (m - 1)
    have hre : G.add (G.add p u) (G.add q (G.add v w)) =
        G.add (G.add p q) (G.add (G.add u v) w) := by
      calc G.add (G.add p u) (G.add q (G.add v w))
          = G.add p (G.add u (G.add q (G.add v w))) := G.add_assoc _ _ _
        _ = G.add p (G.add (G.add u q) (G.add v w)) := by rw [← G.add_assoc u q]
        _ = G.add p (G.add (G.add q u) (G.add v w)) := by rw [G.add_comm u q]
        _ = G.add p (G.add q (G.add u (G.add v w))) := by rw [G.add_assoc q u]
        _ = G.add (G.add p q) (G.add u (G.add v w)) := (G.add_assoc _ _ _).symm
        _ = G.add (G.add p q) (G.add (G.add u v) w) := by rw [← G.add_assoc u v w]
    change G.add (G.add p u) (G.add q (G.add v w)) = _
    rw [hre, h3sig, hE1c]
  have hrhsC :
      G.add (G.add (sigma (m - 1)) (nsmul 2 (sigma 1))) C =
      G.add (nsmul 4 (hS m)) (nsmul 2 (hS 2)) := by
    dsimp only [C]
    have h43 : nsmul 4 (hS m) = G.add (nsmul 3 (hS m)) (hS m) := by
      rw [show (4 : Nat) = 3 + 1 by decide, nsmul_add_left, nsmul_one]
    rw [h43]
    let p := sigma (m - 1); let q := nsmul 2 (sigma 1)
    let r := nsmul 3 (hS m); let v := nsmul 2 (hS 1); let w := hS (m - 1)
    have hre : G.add (G.add p q) (G.add r (G.add v w)) =
        G.add (G.add r (G.add p w)) (G.add q v) := by
      calc G.add (G.add p q) (G.add r (G.add v w))
          = G.add r (G.add (G.add p q) (G.add v w)) := by
              rw [← G.add_assoc, G.add_comm (G.add p q) r, G.add_assoc]
        _ = G.add r (G.add p (G.add q (G.add v w))) := by rw [G.add_assoc p q]
        _ = G.add r (G.add p (G.add (G.add q v) w)) := by rw [← G.add_assoc q v w]
        _ = G.add r (G.add p (G.add w (G.add q v))) := by rw [G.add_comm (G.add q v) w]
        _ = G.add r (G.add (G.add p w) (G.add q v)) := by rw [← G.add_assoc p w]
        _ = G.add (G.add r (G.add p w)) (G.add q v) := (G.add_assoc _ _ _).symm
    change G.add (G.add p q) (G.add r (G.add v w)) = _
    rw [hre, hsigm1, h2sig1]
  have hleC :
      G.le (G.add (G.add (nsmul 3 (sigma m)) E1) C)
           (G.add (G.add (sigma (m - 1)) (nsmul 2 (sigma 1))) C) := by
    rw [hlhsC, hrhsC]; exact hcore
  exact le_of_add_le_add_right hleC

theorem one_le_three_pow (n : Nat) : 1 ≤ 3 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right (3 ^ k) (Nat.succ_pos 2))

theorem le_three_pow_sub_one (n : Nat) : n ≤ 3 ^ n - 1 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h1 := one_le_three_pow k
    have hk_le : k + 1 ≤ 3 ^ k := by
      have h := Nat.add_le_add_right ih 1
      rw [Nat.sub_add_cancel h1] at h
      exact h
    have h2 : 3 ^ k + 1 ≤ 3 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have h3 : 3 ^ k * 3 = 3 ^ k + (3 ^ k + 3 ^ k) := by
        rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]
      rw [h3]
      exact Nat.add_le_add_left (Nat.le_trans h1 (Nat.le_add_right (3 ^ k) (3 ^ k))) (3 ^ k)
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right hk_le 1) h2)

theorem infinite_k_copy_shannon_tower {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS hAux : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hAux k)) (G.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → G.le (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1))))
                             (G.add (hS 2) (nsmul 2 (hAux k)))) :
    let sigma (j : Nat) := gsub (hS (j + 1)) (hS j)
    let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
    ∀ n : Nat,
      G.le (G.add (nsmul (2 * 3 ^ n) (sigma (n + 1))) (nsmul (3 ^ n - 1) E1))
           (nsmul (2 * 3 ^ n) (sigma 1)) := by
  intro sigma E1 n
  induction n with
  | zero =>
    change G.le (G.add (nsmul 2 (sigma 1)) G.zero) (nsmul 2 (sigma 1))
    rw [add_zero]
    exact G.le_refl _
  | succ k ih =>
    have hstep := sigma_step_recurrence hS hYdS hAux hA1 hA2 hA3 (k + 2) (Nat.le_add_left 2 k)
    rw [Nat.add_sub_cancel (k + 1) 1] at hstep
    have hmul : G.le (nsmul (2 * 3 ^ k) (G.add (nsmul 3 (sigma (k + 2))) E1))
                     (nsmul (2 * 3 ^ k) (G.add (sigma (k + 1)) (nsmul 2 (sigma 1)))) :=
      nsmul_mono (2 * 3 ^ k) hstep
    rw [nsmul_add_right, nsmul_add_right, ← nsmul_mul, ← nsmul_mul] at hmul
    have hadd := add_le_add_right hmul (nsmul (3 ^ k - 1) E1)
    have hpow3 : 2 * 3 ^ k * 3 = 2 * 3 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hE1_coeff : 2 * 3 ^ k + (3 ^ k - 1) = 3 ^ (k + 1) - 1 := by
      calc 2 * 3 ^ k + (3 ^ k - 1)
          = (2 * 3 ^ k + 3 ^ k) - 1 := (Nat.add_sub_assoc (one_le_three_pow k) (2 * 3 ^ k)).symm
        _ = (3 * 3 ^ k) - 1 := by
              rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
        _ = 3 ^ (k + 1) - 1 := by rw [Nat.pow_succ, Nat.mul_comm 3 (3 ^ k)]
    have hsig1_coeff : 2 * 3 ^ k + 2 * 3 ^ k * 2 = 2 * 3 ^ (k + 1) := by
      calc 2 * 3 ^ k + 2 * 3 ^ k * 2
          = 2 * 3 ^ k * 1 + 2 * 3 ^ k * 2 := by rw [Nat.mul_one]
        _ = 2 * 3 ^ k * (1 + 2) := (Nat.mul_add (2 * 3 ^ k) 1 2).symm
        _ = 2 * 3 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hlhs :
        G.add (G.add (nsmul (2 * 3 ^ k * 3) (sigma (k + 2))) (nsmul (2 * 3 ^ k) E1))
              (nsmul (3 ^ k - 1) E1) =
        G.add (nsmul (2 * 3 ^ (k + 1)) (sigma (k + 2))) (nsmul (3 ^ (k + 1) - 1) E1) := by
      rw [G.add_assoc, ← nsmul_add_left, hpow3, hE1_coeff]
    have hrhs_re :
        G.add (G.add (nsmul (2 * 3 ^ k) (sigma (k + 1))) (nsmul (2 * 3 ^ k * 2) (sigma 1)))
              (nsmul (3 ^ k - 1) E1) =
        G.add (G.add (nsmul (2 * 3 ^ k) (sigma (k + 1))) (nsmul (3 ^ k - 1) E1))
              (nsmul (2 * 3 ^ k * 2) (sigma 1)) := by
      rw [G.add_assoc, G.add_comm (nsmul (2 * 3 ^ k * 2) (sigma 1)), ← G.add_assoc]
    have hchain := add_le_add_right ih (nsmul (2 * 3 ^ k * 2) (sigma 1))
    rw [← nsmul_add_left, hsig1_coeff] at hchain
    rw [hlhs, hrhs_re] at hadd
    exact G.le_trans hadd hchain

theorem conjecture_C2A_finite_m_bound {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS hAux : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hAux k)) (G.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → G.le (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1))))
                             (G.add (hS 2) (nsmul 2 (hAux k))))
    (hMono : ∀ m, 1 ≤ m → G.le (hS m) (hS (m + 1))) :
    let sigma1 := gsub (hS 2) (hS 1)
    let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
    ∀ n : Nat, G.le (nsmul (3 ^ n - 1) E1) (nsmul (2 * 3 ^ n) sigma1) := by
  intro sigma1 E1 n
  have htw := infinite_k_copy_shannon_tower hS hYdS hAux hA1 hA2 hA3 n
  have hsig_nn : G.le G.zero (gsub (hS (n + 1 + 1)) (hS (n + 1))) :=
    zero_le_gsub_of_le (hMono (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hterm_nn : G.le G.zero (nsmul (2 * 3 ^ n) (gsub (hS (n + 1 + 1)) (hS (n + 1)))) := by
    have h := nsmul_mono (2 * 3 ^ n) hsig_nn
    rw [nsmul_zero_right] at h; exact h
  have hdrop := add_le_add_right hterm_nn (nsmul (3 ^ n - 1) E1)
  rw [G.zero_add] at hdrop
  exact G.le_trans hdrop htw

theorem conjecture_C2A_excess_bounded {R : Type} [G : OrdAddGroupUnit R]
    (hS hYdS hAux : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hYdS (k - 1))) (G.add (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → G.le (G.add (hS k) (hAux k)) (G.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → G.le (G.add (hYdS k) (G.add (hS (k - 2)) (nsmul 4 (hS 1))))
                             (G.add (hS 2) (nsmul 2 (hAux k))))
    (hMono : ∀ m, 1 ≤ m → G.le (hS m) (hS (m + 1))) :
    let sigma1 := gsub (hS 2) (hS 1)
    let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
    ∀ n : Nat, G.le (nsmul (3 ^ n - 1) (gsub E1 (nsmul 2 sigma1))) (nsmul 2 sigma1) := by
  intro sigma1 E1 n
  have hfin := conjecture_C2A_finite_m_bound hS hYdS hAux hA1 hA2 hA3 hMono n
  let C := nsmul ((3 ^ n - 1) * 2) sigma1
  have hl : G.add (nsmul (3 ^ n - 1) (gsub E1 (nsmul 2 sigma1))) C = nsmul (3 ^ n - 1) E1 := by
    dsimp only [C]
    rw [nsmul_mul, ← nsmul_add_right, gsub_add_cancel]
  have hr : G.add (nsmul 2 sigma1) C = nsmul (2 * 3 ^ n) sigma1 := by
    dsimp only [C]
    rw [← nsmul_add_left]
    have heq : 2 + (3 ^ n - 1) * 2 = 2 * 3 ^ n := by
      calc 2 + (3 ^ n - 1) * 2
          = (1 + (3 ^ n - 1)) * 2 := by rw [Nat.add_mul, Nat.one_mul]
        _ = 3 ^ n * 2 := by rw [Nat.add_comm 1, Nat.sub_add_cancel (one_le_three_pow n)]
        _ = 2 * 3 ^ n := Nat.mul_comm _ _
    rw [heq]
  have hleC : G.le (G.add (nsmul (3 ^ n - 1) (gsub E1 (nsmul 2 sigma1))) C)
                   (G.add (nsmul 2 sigma1) C) := by
    rw [hl, hr]; exact hfin
  exact le_of_add_le_add_right hleC

class ArchimedeanOrdAddGroup (R : Type) extends OrdAddGroupUnit R where
  arch_bounded_mul :
    ∀ (d B : R), (∀ M : Nat, ∃ k : Nat, M ≤ k ∧ le (nsmul k d) B) → le d zero

theorem conjecture_C2A_sharp_unconditional {R : Type} [A : ArchimedeanOrdAddGroup R]
    (hS hYdS hAux : Nat → R)
    (hA1 : ∀ k, 3 ≤ k → A.le (A.add (hS k) (hYdS (k - 1))) (A.add (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → A.le (A.add (hS k) (hAux k)) (A.add (nsmul 2 (hS (k - 1))) (nsmul 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → A.le (A.add (hYdS k) (A.add (hS (k - 2)) (nsmul 4 (hS 1))))
                             (A.add (hS 2) (nsmul 2 (hAux k))))
    (hMono : ∀ m, 1 ≤ m → A.le (hS m) (hS (m + 1))) :
    A.le (gsub (hYdS 2) (nsmul 2 (hS 1))) (nsmul 2 (gsub (hS 2) (hS 1))) := by
  let sigma1 := gsub (hS 2) (hS 1)
  let E1 := gsub (hYdS 2) (nsmul 2 (hS 1))
  have hex := conjecture_C2A_excess_bounded hS hYdS hAux hA1 hA2 hA3 hMono
  have hd_le0 : A.le (gsub E1 (nsmul 2 sigma1)) A.zero := by
    apply A.arch_bounded_mul (gsub E1 (nsmul 2 sigma1)) (nsmul 2 sigma1)
    intro M
    exact ⟨3 ^ M - 1, le_three_pow_sub_one M, hex M⟩
  exact le_of_gsub_le_zero hd_le0

instance instOrdAddGroupUnitInt : OrdAddGroupUnit Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  le := (· ≤ ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  add_le_add_left := fun c h => Int.add_le_add_left h c
  zero_le_one := by decide
  not_one_le_zero := by decide

theorem nsmul_int_eq (n : Nat) (x : Int) : nsmul (R := Int) n x = (n : Int) * x := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) * x
    exact (Int.zero_mul x).symm
  | succ k ih =>
    change nsmul (R := Int) k x + x = ((k + 1 : Nat) : Int) * x
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

instance instArchimedeanInt : ArchimedeanOrdAddGroup Int where
  toOrdAddGroupUnit := instOrdAddGroupUnitInt
  arch_bounded_mul := by
    intro d B h
    cases d with
    | negSucc m => exact Int.le_of_lt (Int.negSucc_lt_zero m)
    | ofNat m =>
      cases m with
      | zero => exact Int.le_refl 0
      | succ m' =>
        cases B with
        | negSucc b =>
          rcases h 0 with ⟨k, _, hkle⟩
          have hmul : Int.ofNat (k * (m' + 1)) ≤ Int.negSucc b := by
            have hns := nsmul_int_eq k (Int.ofNat (m' + 1))
            have hm2 : (k : Int) * Int.ofNat (m' + 1) = Int.ofNat (k * (m' + 1)) := rfl
            exact hm2 ▸ (hns ▸ hkle)
          have hlt : Int.negSucc b < Int.ofNat (k * (m' + 1)) :=
            Int.lt_of_lt_of_le (Int.negSucc_lt_zero b) (Int.natCast_nonneg _)
          exact False.elim (Int.not_le.mpr hlt hmul)
        | ofNat b =>
          rcases h (b + 1) with ⟨k, hkM, hkle⟩
          have hmul : Int.ofNat (k * (m' + 1)) ≤ Int.ofNat b := by
            have hns := nsmul_int_eq k (Int.ofNat (m' + 1))
            have hm2 : (k : Int) * Int.ofNat (m' + 1) = Int.ofNat (k * (m' + 1)) := rfl
            exact hm2 ▸ (hns ▸ hkle)
          have hknat : k * (m' + 1) ≤ b := Int.ofNat_le.mp hmul
          have hkle_b : k ≤ b :=
            Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos m')) hknat
          exact False.elim (Nat.not_le.mpr (Nat.lt_of_succ_le hkM) hkle_b)

structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def rawRatEq (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def QRat : Type := Quot rawRatEq

def qratMk (num : Int) (den : Nat) (h : 0 < den) : QRat :=
  Quot.mk rawRatEq ⟨num, den, h⟩

def rawRatZero : RawRat := ⟨0, 1, by decide⟩
def rawRatOne : RawRat := ⟨1, 1, by decide⟩

def rawRatAdd (a b : RawRat) : RawRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawRatNeg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def rawRatLe (a b : RawRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem rawRatEq_add_left {a1 a2 b : RawRat} (h : rawRatEq a1 a2) :
    rawRatEq (rawRatAdd a1 b) (rawRatAdd a2 b) := by
  dsimp only [rawRatEq, rawRatAdd] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b.den : Int) * ((a2.den : Int) * (b.den : Int)) =
      a2.num * (b.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
    calc a1.num * (b.den : Int) * ((a2.den : Int) * (b.den : Int))
        = (a1.num * (a2.den : Int)) * ((b.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a2.num * (a1.den : Int)) * ((b.den : Int) * (b.den : Int)) := by rw [h]
      _ = a2.num * (b.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b.num * (a1.den : Int) * ((a2.den : Int) * (b.den : Int)) =
      b.num * (a2.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [h1, h2]

theorem rawRatEq_add_right {a b1 b2 : RawRat} (h : rawRatEq b1 b2) :
    rawRatEq (rawRatAdd a b1) (rawRatAdd a b2) := by
  dsimp only [rawRatEq, rawRatAdd] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b1.den : Int) * ((a.den : Int) * (b2.den : Int)) =
      a.num * (b2.den : Int) * ((a.den : Int) * (b1.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b1.num * (a.den : Int) * ((a.den : Int) * (b2.den : Int)) =
      b2.num * (a.den : Int) * ((a.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a.den : Int) * ((a.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a.den : Int) * (a.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b2.num * (b1.den : Int)) * ((a.den : Int) * (a.den : Int)) := by rw [h]
      _ = b2.num * (a.den : Int) * ((a.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]

theorem rawRatEq_neg {a b : RawRat} (h : rawRatEq a b) :
    rawRatEq (rawRatNeg a) (rawRatNeg b) := by
  dsimp only [rawRatEq, rawRatNeg] at h ⊢
  rw [Int.neg_mul, Int.neg_mul, h]

theorem int_le_of_mul_pos_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  if hxy : x ≤ y then
    exact hxy
  else
    have hyx : y + 1 ≤ x := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hyx (by omega : 0 ≤ c)
    rw [Int.add_mul, Int.one_mul] at hmul
    omega

theorem rawRatLe_congr_left {a1 a2 b : RawRat} (h : rawRatEq a1 a2) :
    rawRatLe a1 b = rawRatLe a2 b := by
  apply propext
  dsimp only [rawRatEq, rawRatLe] at h ⊢
  have hpos1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hpos2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  constructor
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ (a2.den : Int))
    have hl : a1.num * (b.den : Int) * (a2.den : Int) = a2.num * (b.den : Int) * (a1.den : Int) := by
      calc a1.num * (b.den : Int) * (a2.den : Int)
          = (a1.num * (a2.den : Int)) * (b.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a2.num * (a1.den : Int)) * (b.den : Int) := by rw [h]
        _ = a2.num * (b.den : Int) * (a1.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : b.num * (a1.den : Int) * (a2.den : Int) = b.num * (a2.den : Int) * (a1.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hm
    exact int_le_of_mul_pos_right hpos1 hm
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ (a1.den : Int))
    have hl : a2.num * (b.den : Int) * (a1.den : Int) = a1.num * (b.den : Int) * (a2.den : Int) := by
      calc a2.num * (b.den : Int) * (a1.den : Int)
          = (a2.num * (a1.den : Int)) * (b.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a1.num * (a2.den : Int)) * (b.den : Int) := by rw [← h]
        _ = a1.num * (b.den : Int) * (a2.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : b.num * (a2.den : Int) * (a1.den : Int) = b.num * (a1.den : Int) * (a2.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hm
    exact int_le_of_mul_pos_right hpos2 hm

theorem rawRatLe_congr_right {a b1 b2 : RawRat} (h : rawRatEq b1 b2) :
    rawRatLe a b1 = rawRatLe a b2 := by
  apply propext
  dsimp only [rawRatEq, rawRatLe] at h ⊢
  have hpos1 : (0 : Int) < (b1.den : Int) := by have := b1.den_pos; omega
  have hpos2 : (0 : Int) < (b2.den : Int) := by have := b2.den_pos; omega
  constructor
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ (b2.den : Int))
    have hl : a.num * (b1.den : Int) * (b2.den : Int) = a.num * (b2.den : Int) * (b1.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : b1.num * (a.den : Int) * (b2.den : Int) = b2.num * (a.den : Int) * (b1.den : Int) := by
      calc b1.num * (a.den : Int) * (b2.den : Int)
          = (b1.num * (b2.den : Int)) * (a.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b2.num * (b1.den : Int)) * (a.den : Int) := by rw [h]
        _ = b2.num * (a.den : Int) * (b1.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hm
    exact int_le_of_mul_pos_right hpos1 hm
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ (b1.den : Int))
    have hl : a.num * (b2.den : Int) * (b1.den : Int) = a.num * (b1.den : Int) * (b2.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : b2.num * (a.den : Int) * (b1.den : Int) = b1.num * (a.den : Int) * (b2.den : Int) := by
      calc b2.num * (a.den : Int) * (b1.den : Int)
          = (b2.num * (b1.den : Int)) * (a.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b1.num * (b2.den : Int)) * (a.den : Int) := by rw [← h]
        _ = b1.num * (a.den : Int) * (b2.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hm
    exact int_le_of_mul_pos_right hpos2 hm

def qratAdd : QRat → QRat → QRat :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk rawRatEq (rawRatAdd a b))
      (fun _ _ h => Quot.sound (rawRatEq_add_right h)))
    (fun a1 a2 h => funext fun q => by
      induction q using Quot.ind with
      | _ b => exact Quot.sound (rawRatEq_add_left h))

def qratNeg : QRat → QRat :=
  Quot.lift (fun a => Quot.mk rawRatEq (rawRatNeg a))
    (fun _ _ h => Quot.sound (rawRatEq_neg h))

def qratLe : QRat → QRat → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => rawRatLe a b) (fun _ _ h => rawRatLe_congr_right h))
    (fun a1 a2 h => funext fun q => by
      induction q using Quot.ind with
      | _ b => exact rawRatLe_congr_left h)

instance instOrdAddGroupUnitQRat : OrdAddGroupUnit QRat where
  zero := Quot.mk rawRatEq rawRatZero
  one := Quot.mk rawRatEq rawRatOne
  add := qratAdd
  neg := qratNeg
  le := qratLe
  add_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    dsimp only [rawRatEq, rawRatAdd]
    rw [Int.add_comm (x.num * (y.den : Int)), Nat.mul_comm x.den y.den]
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    dsimp only [rawRatEq, rawRatAdd]
    simp only [Int.natCast_mul, Int.add_mul, Int.add_assoc]
    have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [h1, h2, h3]
  zero_add := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    dsimp only [rawRatEq, rawRatAdd, rawRatZero]
    simp
  add_left_neg := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    dsimp only [rawRatEq, rawRatAdd, rawRatNeg, rawRatZero]
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  le_refl := by
    intro a
    induction a using Quot.ind with | _ x =>
    exact Int.le_refl _
  le_trans := by
    intro a b c hxy hyz
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    dsimp only [qratLe, rawRatLe] at hxy hyz ⊢
    have hypos : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (by omega : (0 : Int) ≤ (z.den : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right hyz (by omega : (0 : Int) ≤ (x.den : Int))
    have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have htr := Int.le_trans h1 (hmid ▸ h2)
    have hl : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at htr
    exact int_le_of_mul_pos_right hypos htr
  add_le_add_left := by
    intro a b c hxy
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change rawRatLe x y at hxy
    change rawRatLe (rawRatAdd z x) (rawRatAdd z y)
    dsimp only [rawRatLe, rawRatAdd] at hxy ⊢
    rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
    have h1 : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
        z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h2 : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) ≤
        y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) := by
      have hzz : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg z.den) (Int.natCast_nonneg z.den)
      have hm := Int.mul_le_mul_of_nonneg_right hxy hzz
      have hl : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) =
          x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hr : y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) =
          y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hl, hr] at hm
      exact hm
    rw [h1]
    exact Int.add_le_add_left h2 _
  zero_le_one := by
    change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat)
    decide
  not_one_le_zero := by
    change ¬ ((1 : Int) * (1 : Nat) ≤ (0 : Int) * (1 : Nat))
    decide

theorem nsmul_qrat_eq (n : Nat) (x : RawRat) :
    nsmul (R := QRat) n (Quot.mk rawRatEq x) =
      Quot.mk rawRatEq ⟨(n : Int) * x.num, x.den, x.den_pos⟩ := by
  induction n with
  | zero =>
    change Quot.mk rawRatEq rawRatZero = _
    apply Quot.sound
    dsimp only [rawRatEq, rawRatZero]
    simp
  | succ k ih =>
    change qratAdd (nsmul (R := QRat) k (Quot.mk rawRatEq x)) (Quot.mk rawRatEq x) = _
    rw [ih]
    apply Quot.sound
    dsimp only [rawRatEq, rawRatAdd]
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add,
               Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

instance instArchimedeanQRat : ArchimedeanOrdAddGroup QRat where
  toOrdAddGroupUnit := instOrdAddGroupUnitQRat
  arch_bounded_mul := by
    intro d B h
    induction d using Quot.ind with | _ d0 =>
    induction B using Quot.ind with | _ B0 =>
    cases hd0 : d0.num with
    | negSucc m =>
      change d0.num * ((1 : Nat) : Int) ≤ (0 : Int) * (d0.den : Int)
      rw [hd0, Int.zero_mul, Int.natCast_one, Int.mul_one]
      exact Int.le_of_lt (Int.negSucc_lt_zero m)
    | ofNat m =>
      cases m with
      | zero =>
        change d0.num * ((1 : Nat) : Int) ≤ (0 : Int) * (d0.den : Int)
        rw [hd0]
        change (0 : Int) * ((1 : Nat) : Int) ≤ (0 : Int) * (d0.den : Int)
        rw [Int.zero_mul, Int.zero_mul]
        exact Int.le_refl 0
      | succ m' =>
        cases hB0 : B0.num with
        | negSucc b =>
          rcases h 0 with ⟨k, _, hkle⟩
          rw [nsmul_qrat_eq] at hkle
          change ((k : Int) * d0.num) * (B0.den : Int) ≤ B0.num * (d0.den : Int) at hkle
          rw [hd0, hB0] at hkle
          have hlhs_nn : (0 : Int) ≤ ((k : Int) * Int.ofNat (m' + 1)) * (B0.den : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg _))
              (Int.natCast_nonneg B0.den)
          have hrhs_neg : Int.negSucc b * (d0.den : Int) < 0 := by
            have hdn : (0 : Int) < (d0.den : Int) := Int.ofNat_lt.mpr d0.den_pos
            have h1 := Int.mul_lt_mul_of_pos_right (Int.negSucc_lt_zero b) hdn
            rw [Int.zero_mul] at h1
            exact h1
          exact False.elim (Int.not_le.mpr (Int.lt_of_lt_of_le hrhs_neg hlhs_nn) hkle)
        | ofNat b =>
          rcases h (b * d0.den + 1) with ⟨k, hkM, hkle⟩
          rw [nsmul_qrat_eq] at hkle
          change ((k : Int) * d0.num) * (B0.den : Int) ≤ B0.num * (d0.den : Int) at hkle
          rw [hd0, hB0] at hkle
          have hnat : k * (m' + 1) * B0.den ≤ b * d0.den := Int.ofNat_le.mp hkle
          have hk_le_prod : k ≤ k * (m' + 1) * B0.den :=
            Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos m'))
              (Nat.le_mul_of_pos_right (k * (m' + 1)) B0.den_pos)
          have hk_le_bd : k ≤ b * d0.den := Nat.le_trans hk_le_prod hnat
          exact False.elim (Nat.not_le.mpr (Nat.lt_of_succ_le hkM) hk_le_bd)

theorem conjecture_C2A_sharp_int
    (hS hYdS hAux : Nat → Int)
    (hA1 : ∀ k, 3 ≤ k → hS k + hYdS (k - 1) ≤ hS (k - 1) + hYdS k)
    (hA2 : ∀ k, 3 ≤ k → hS k + hAux k ≤ 2 * hS (k - 1) + 2 * hS 1)
    (hA3 : ∀ k, 3 ≤ k → hYdS k + (hS (k - 2) + 4 * hS 1) ≤ hS 2 + 2 * hAux k)
    (hMono : ∀ m, 1 ≤ m → hS m ≤ hS (m + 1)) :
    hYdS 2 - 2 * hS 1 ≤ 2 * (hS 2 - hS 1) := by
  have h := conjecture_C2A_sharp_unconditional (R := Int) hS hYdS hAux
    hA1
    (fun k hk => by
      have ha := hA2 k hk
      change hS k + hAux k ≤ nsmul (R := Int) 2 (hS (k - 1)) + nsmul (R := Int) 2 (hS 1)
      rw [nsmul_int_eq, nsmul_int_eq]; exact ha)
    (fun k hk => by
      have ha := hA3 k hk
      change hYdS k + (hS (k - 2) + nsmul (R := Int) 4 (hS 1)) ≤ hS 2 + nsmul (R := Int) 2 (hAux k)
      rw [nsmul_int_eq, nsmul_int_eq]; exact ha)
    hMono
  change hYdS 2 + -(nsmul (R := Int) 2 (hS 1)) ≤ nsmul (R := Int) 2 (hS 2 + -(hS 1)) at h
  rw [nsmul_int_eq, nsmul_int_eq] at h
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact h

theorem conjecture_C2A_sharp_qrat
    (hS hYdS hAux : Nat → QRat)
    (hA1 : ∀ k, 3 ≤ k → qratLe (qratAdd (hS k) (hYdS (k - 1))) (qratAdd (hS (k - 1)) (hYdS k)))
    (hA2 : ∀ k, 3 ≤ k → qratLe (qratAdd (hS k) (hAux k))
      (qratAdd (nsmul (R := QRat) 2 (hS (k - 1))) (nsmul (R := QRat) 2 (hS 1))))
    (hA3 : ∀ k, 3 ≤ k → qratLe (qratAdd (hYdS k) (qratAdd (hS (k - 2)) (nsmul (R := QRat) 4 (hS 1))))
      (qratAdd (hS 2) (nsmul (R := QRat) 2 (hAux k))))
    (hMono : ∀ m, 1 ≤ m → qratLe (hS m) (hS (m + 1))) :
    qratLe (gsub (R := QRat) (hYdS 2) (nsmul (R := QRat) 2 (hS 1)))
           (nsmul (R := QRat) 2 (gsub (R := QRat) (hS 2) (hS 1))) :=
  conjecture_C2A_sharp_unconditional (R := QRat) hS hYdS hAux hA1 hA2 hA3 hMono

theorem c2a_common_diff_identity {A : Type} [GA : AbelianGroup A]
    (x1 x2 x3 x4 : A) (hS : GA.add x1 x2 = GA.add x3 x4) :
    asub x1 x3 = asub x4 x2 := by
  dsimp only [asub]
  have h1 : GA.add (GA.add x1 x2) (GA.add (GA.neg x3) (GA.neg x2)) =
            GA.add (GA.add x3 x4) (GA.add (GA.neg x3) (GA.neg x2)) := by
    rw [hS]
  have hl : GA.add (GA.add x1 x2) (GA.add (GA.neg x3) (GA.neg x2)) = GA.add x1 (GA.neg x3) := by
    calc GA.add (GA.add x1 x2) (GA.add (GA.neg x3) (GA.neg x2))
        = GA.add x1 (GA.add x2 (GA.add (GA.neg x3) (GA.neg x2))) := GA.add_assoc _ _ _
      _ = GA.add x1 (GA.add x2 (GA.add (GA.neg x2) (GA.neg x3))) := by rw [GA.add_comm (GA.neg x3)]
      _ = GA.add x1 (GA.add (GA.add x2 (GA.neg x2)) (GA.neg x3)) := by rw [← GA.add_assoc x2]
      _ = GA.add x1 (GA.neg x3) := by rw [ag_add_right_neg, GA.zero_add]
  have hr : GA.add (GA.add x3 x4) (GA.add (GA.neg x3) (GA.neg x2)) = GA.add x4 (GA.neg x2) := by
    calc GA.add (GA.add x3 x4) (GA.add (GA.neg x3) (GA.neg x2))
        = GA.add (GA.add x4 x3) (GA.add (GA.neg x3) (GA.neg x2)) := by rw [GA.add_comm x3 x4]
      _ = GA.add x4 (GA.add x3 (GA.add (GA.neg x3) (GA.neg x2))) := GA.add_assoc _ _ _
      _ = GA.add x4 (GA.add (GA.add x3 (GA.neg x3)) (GA.neg x2)) := by rw [← GA.add_assoc x3]
      _ = GA.add x4 (GA.neg x2) := by rw [ag_add_right_neg, GA.zero_add]
  rw [hl, hr] at h1
  exact h1

theorem c2a_four_term_deficit_identity {R : Type} [G : OrdAddGroupUnit R]
    (H1 H2 HA HB HD HDS HZ : R)
    (hZ : HZ = gsub (nsmul 4 H1) H2)
    (hAB : HB = HA) :
    let sigma := gsub H2 H1
    let E1 := gsub HDS (gsub (nsmul 2 H1) H2)
    let I_DS := gsub HD HDS
    let I_13 := gsub (nsmul 2 H1) HA
    let I_AB_D := gsub (G.add HA HB) (G.add HZ HD)
    gsub (nsmul 2 sigma) E1 = G.add I_DS (G.add (nsmul 2 I_13) I_AB_D) := by
  rw [hZ, hAB]
  dsimp only [gsub]

  have hlhs :
      G.add (nsmul 2 (G.add H2 (G.neg H1)))
            (G.neg (G.add HDS (G.neg (G.add (nsmul 2 H1) (G.neg H2))))) =
      G.add H2 (G.neg HDS) := by
    rw [nsmul_add_right, nsmul_neg, neg_add, neg_neg]
    have h2H2 : nsmul 2 H2 = G.add H2 H2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, nsmul_add_left, nsmul_one]
    rw [h2H2]
    let p := nsmul 2 H1
    change G.add (G.add (G.add H2 H2) (G.neg p)) (G.add (G.neg HDS) (G.add p (G.neg H2))) =
      G.add H2 (G.neg HDS)
    calc G.add (G.add (G.add H2 H2) (G.neg p)) (G.add (G.neg HDS) (G.add p (G.neg H2)))
        = G.add (G.add H2 H2) (G.add (G.neg p) (G.add (G.neg HDS) (G.add p (G.neg H2)))) :=
            G.add_assoc _ _ _
      _ = G.add (G.add H2 H2) (G.add (G.neg p) (G.add (G.add p (G.neg H2)) (G.neg HDS))) := by
            rw [G.add_comm (G.neg HDS)]
      _ = G.add (G.add H2 H2) (G.add (G.add (G.neg p) (G.add p (G.neg H2))) (G.neg HDS)) := by
            rw [← G.add_assoc (G.neg p)]
      _ = G.add (G.add H2 H2) (G.add (G.neg H2) (G.neg HDS)) := by
            rw [← G.add_assoc (G.neg p) p (G.neg H2), G.add_left_neg, G.zero_add]
      _ = G.add (G.add (G.add H2 H2) (G.neg H2)) (G.neg HDS) := (G.add_assoc _ _ _).symm
      _ = G.add H2 (G.neg HDS) := by rw [G.add_assoc H2 H2, add_right_neg, add_zero]
  have hrhs :
      G.add (G.add HD (G.neg HDS))
            (G.add (nsmul 2 (G.add (nsmul 2 H1) (G.neg HA)))
                   (G.add (G.add HA HA) (G.neg (G.add (G.add (nsmul 4 H1) (G.neg H2)) HD)))) =
      G.add H2 (G.neg HDS) := by
    rw [nsmul_add_right, ← nsmul_mul, nsmul_neg, neg_add, neg_add, neg_neg]
    have h2HA : nsmul 2 HA = G.add HA HA := by
      rw [show (2 : Nat) = 1 + 1 from rfl, nsmul_add_left, nsmul_one]
    rw [h2HA]
    let p := nsmul 4 H1; let q := G.add HA HA
    change G.add (G.add HD (G.neg HDS))
      (G.add (G.add p (G.neg q)) (G.add q (G.add (G.add (G.neg p) H2) (G.neg HD)))) =
      G.add H2 (G.neg HDS)
    have hinner :
        G.add (G.add p (G.neg q)) (G.add q (G.add (G.add (G.neg p) H2) (G.neg HD))) =
        G.add H2 (G.neg HD) := by
      calc G.add (G.add p (G.neg q)) (G.add q (G.add (G.add (G.neg p) H2) (G.neg HD)))
          = G.add p (G.add (G.neg q) (G.add q (G.add (G.add (G.neg p) H2) (G.neg HD)))) :=
              G.add_assoc _ _ _
        _ = G.add p (G.add (G.add (G.neg p) H2) (G.neg HD)) := by
              rw [← G.add_assoc (G.neg q) q, G.add_left_neg, G.zero_add]
        _ = G.add (G.add p (G.add (G.neg p) H2)) (G.neg HD) := (G.add_assoc _ _ _).symm
        _ = G.add H2 (G.neg HD) := by rw [← G.add_assoc p (G.neg p) H2, add_right_neg, G.zero_add]
    rw [hinner]
    calc G.add (G.add HD (G.neg HDS)) (G.add H2 (G.neg HD))
        = G.add (G.add (G.neg HDS) HD) (G.add (G.neg HD) H2) := by
            rw [G.add_comm HD (G.neg HDS), G.add_comm H2 (G.neg HD)]
      _ = G.add (G.neg HDS) (G.add HD (G.add (G.neg HD) H2)) := G.add_assoc _ _ _
      _ = G.add (G.neg HDS) H2 := by rw [← G.add_assoc HD (G.neg HD) H2, add_right_neg, G.zero_add]
      _ = G.add H2 (G.neg HDS) := G.add_comm _ _
  rw [hlhs, hrhs]

theorem c2a_direct_3line_bound {R : Type} [G : OrdAddGroupUnit R]
    (H1 H2 HA HB HD HDS HZ : R)
    (hZ : HZ = gsub (nsmul 4 H1) H2)
    (hAB : HB = HA)
    (hI_DS : G.le G.zero (gsub HD HDS))
    (hI_13 : G.le G.zero (gsub (nsmul 2 H1) HA))
    (hI_AB_D : G.le G.zero (gsub (G.add HA HB) (G.add HZ HD))) :
    G.le (gsub HDS (gsub (nsmul 2 H1) H2)) (nsmul 2 (gsub H2 H1)) := by
  have h2I : G.le G.zero (nsmul 2 (gsub (nsmul 2 H1) HA)) := by
    have h := nsmul_mono 2 hI_13
    rw [nsmul_zero_right] at h; exact h
  have hdef_nn :
      G.le G.zero (G.add (gsub HD HDS)
        (G.add (nsmul 2 (gsub (nsmul 2 H1) HA))
               (gsub (G.add HA HB) (G.add HZ HD)))) :=
    add_nonneg hI_DS (add_nonneg h2I hI_AB_D)
  rw [← c2a_four_term_deficit_identity H1 H2 HA HB HD HDS HZ hZ hAB] at hdef_nn
  have h := add_le_add_right hdef_nn (gsub HDS (gsub (nsmul 2 H1) H2))
  rw [G.zero_add, gsub_add_cancel] at h
  exact h

end InfiniteKCopyTowerAndC2A

def tubePorosityNum (d w : Nat) : Nat := (2 * w - 1) * (4 * w + 1) ^ (d - 1)
def tubePorosityDen (d w : Nat) : Nat := w * (2 * w + 1) ^ (d - 1)
def tubeKLbNum (d w K0 : Nat) : Nat := (2 * (K0 * w) - 1) * (4 * w + 1) ^ (d - 1)
def tubeKLbDen (d w K0 : Nat) : Nat := (K0 * w) * (2 * w + 1) ^ (d - 1)

theorem tube_K_lower_bound_gt_affine_slab (d w K0 : Nat)
    (hd : 2 ≤ d) (hw : 1 ≤ w) (hK0 : 2 ≤ K0) :
    tubePorosityNum d w * tubeKLbDen d w K0 <
      tubeKLbNum d w K0 * tubePorosityDen d w := by
  have _ := hd
  dsimp only [tubePorosityNum, tubePorosityDen, tubeKLbNum, tubeKLbDen]
  let P := (4 * w + 1) ^ (d - 1) * (2 * w + 1) ^ (d - 1)
  have hP_pos : 0 < P :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos (4 * w))) (Nat.pow_pos (Nat.succ_pos (2 * w)))
  have hcoef : (2 * w - 1) * (K0 * w) < (2 * (K0 * w) - 1) * w := by
    have h1_le_2w : 1 ≤ 2 * w := Nat.le_trans hw (Nat.le_mul_of_pos_left w (Nat.succ_pos 1))
    have hKw_ge : 2 * w ≤ K0 * w := Nat.mul_le_mul_right w hK0
    have hw_lt_Kw : w < K0 * w := by
      have h2w : w + w = 2 * w := by
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      have hw_lt_2w : w < 2 * w := by
        rw [← h2w]
        exact Nat.lt_add_of_pos_right hw
      exact Nat.lt_of_lt_of_le hw_lt_2w hKw_ge
    have h1_le_2Kw : 1 ≤ 2 * (K0 * w) :=
      Nat.le_trans h1_le_2w (Nat.le_trans hKw_ge (Nat.le_mul_of_pos_left (K0 * w) (Nat.succ_pos 1)))
    have h1 : (2 * w - 1) * (K0 * w) + K0 * w = 2 * w * (K0 * w) := by
      calc (2 * w - 1) * (K0 * w) + K0 * w
          = (2 * w - 1 + 1) * (K0 * w) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * w * (K0 * w) := by rw [Nat.sub_add_cancel h1_le_2w]
    have h2 : (2 * (K0 * w) - 1) * w + w = 2 * (K0 * w) * w := by
      calc (2 * (K0 * w) - 1) * w + w
          = (2 * (K0 * w) - 1 + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * (K0 * w) * w := by rw [Nat.sub_add_cancel h1_le_2Kw]
    have heq : 2 * w * (K0 * w) = 2 * (K0 * w) * w := by
      rw [Nat.mul_assoc 2 w (K0 * w), Nat.mul_comm w (K0 * w), ← Nat.mul_assoc 2 (K0 * w) w]
    have hsum_lt : (2 * w - 1) * (K0 * w) + w < (2 * (K0 * w) - 1) * w + w := by
      calc (2 * w - 1) * (K0 * w) + w
          < (2 * w - 1) * (K0 * w) + K0 * w := Nat.add_lt_add_left hw_lt_Kw _
        _ = 2 * w * (K0 * w) := h1
        _ = 2 * (K0 * w) * w := heq
        _ = (2 * (K0 * w) - 1) * w + w := h2.symm
    exact Nat.lt_of_add_lt_add_right hsum_lt
  have hmul := Nat.mul_lt_mul_of_pos_right hcoef hP_pos
  have hl : (2 * w - 1) * (4 * w + 1) ^ (d - 1) * (K0 * w * (2 * w + 1) ^ (d - 1)) =
      (2 * w - 1) * (K0 * w) * P := by
    dsimp only [P]
    rw [Nat.mul_assoc (2 * w - 1), ← Nat.mul_assoc ((4 * w + 1) ^ (d - 1)) (K0 * w),
        Nat.mul_comm ((4 * w + 1) ^ (d - 1)) (K0 * w),
        Nat.mul_assoc (K0 * w), ← Nat.mul_assoc (2 * w - 1) (K0 * w)]
  have hr : (2 * (K0 * w) - 1) * (4 * w + 1) ^ (d - 1) * (w * (2 * w + 1) ^ (d - 1)) =
      (2 * (K0 * w) - 1) * w * P := by
    dsimp only [P]
    rw [Nat.mul_assoc (2 * (K0 * w) - 1), ← Nat.mul_assoc ((4 * w + 1) ^ (d - 1)) w,
        Nat.mul_comm ((4 * w + 1) ^ (d - 1)) w,
        Nat.mul_assoc w, ← Nat.mul_assoc (2 * (K0 * w) - 1) w]
  rw [hl, hr]
  exact hmul

theorem theorem_O1_19_porosity_lt_K_lb (d w K0 : Nat)
    (hd : 2 ≤ d) (hw : 1 ≤ w) (hK0 : 2 ≤ K0) :
    tubePorosityNum d w * tubeKLbDen d w K0 <
      tubeKLbNum d w K0 * tubePorosityDen d w :=
  tube_K_lower_bound_gt_affine_slab d w K0 hd hw hK0

theorem theorem_O1_19_porosity_lt_two_pow_d (d w : Nat) (hd : 2 ≤ d) (hw : 1 ≤ w) :
    tubePorosityNum d w < 2 ^ d * tubePorosityDen d w := by
  dsimp only [tubePorosityNum, tubePorosityDen]
  have hd1 : 1 ≤ d := Nat.le_trans (Nat.le_succ 1) hd
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [hd_eq]
      _ = 2 ^ (d - 1) * 2 := Nat.pow_succ 2 (d - 1)
      _ = 2 * 2 ^ (d - 1) := Nat.mul_comm _ _
  have h4w2 : 2 * (2 * w + 1) = 4 * w + 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  have hpow_mul : 2 ^ (d - 1) * (2 * w + 1) ^ (d - 1) = (4 * w + 2) ^ (d - 1) := by
    rw [← Nat.mul_pow, h4w2]
  have hrhs : 2 ^ d * (w * (2 * w + 1) ^ (d - 1)) = (2 * w) * (4 * w + 2) ^ (d - 1) := by
    rw [h2d, ← hpow_mul, Nat.mul_assoc 2 (2 ^ (d - 1)), ← Nat.mul_assoc (2 ^ (d - 1)) w,
        Nat.mul_comm (2 ^ (d - 1)) w, Nat.mul_assoc w, ← Nat.mul_assoc 2 w]
  rw [hrhs]
  have hbase_le : (4 * w + 1) ^ (d - 1) ≤ (4 * w + 2) ^ (d - 1) :=
    Nat.pow_le_pow_left (Nat.le_succ (4 * w + 1)) (d - 1)
  have hpow_pos : 0 < (4 * w + 2) ^ (d - 1) := Nat.pow_pos (Nat.succ_pos (4 * w + 1))
  have h1 : (2 * w - 1) * (4 * w + 1) ^ (d - 1) ≤ (2 * w - 1) * (4 * w + 2) ^ (d - 1) :=
    Nat.mul_le_mul_left (2 * w - 1) hbase_le
  have h2w_pos : 0 < 2 * w := Nat.mul_pos (Nat.succ_pos 1) hw
  have h2 : (2 * w - 1) * (4 * w + 2) ^ (d - 1) < (2 * w) * (4 * w + 2) ^ (d - 1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt h2w_pos (Nat.succ_pos 0)) hpow_pos
  exact Nat.lt_of_le_of_lt h1 h2

theorem theorem_O1_19_sharp_at_K0_eq_1 (d w : Nat) :
    tubePorosityNum d w * tubeKLbDen d w 1 = tubeKLbNum d w 1 * tubePorosityDen d w := by
  dsimp only [tubePorosityNum, tubePorosityDen, tubeKLbNum, tubeKLbDen]
  rw [Nat.one_mul]

class NonAbelianGroup (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

theorem nonabelian_common_quotient_identity {G : Type u} [NG : NonAbelianGroup G]
    (x1 x2 x3 x4 : G) (hS : NG.mul x1 x2 = NG.mul x3 x4) :
    NG.mul (NG.inv x3) x1 = NG.mul x4 (NG.inv x2) := by
  calc NG.mul (NG.inv x3) x1
      = NG.mul (NG.inv x3) (NG.mul x1 NG.one) := by rw [NG.mul_one]
    _ = NG.mul (NG.inv x3) (NG.mul x1 (NG.mul x2 (NG.inv x2))) := by rw [NG.mul_inv_cancel]
    _ = NG.mul (NG.inv x3) (NG.mul (NG.mul x1 x2) (NG.inv x2)) := by rw [NG.mul_assoc x1 x2]
    _ = NG.mul (NG.inv x3) (NG.mul (NG.mul x3 x4) (NG.inv x2)) := by rw [hS]
    _ = NG.mul (NG.mul (NG.inv x3) (NG.mul x3 x4)) (NG.inv x2) := (NG.mul_assoc _ _ _).symm
    _ = NG.mul (NG.mul (NG.mul (NG.inv x3) x3) x4) (NG.inv x2) := by rw [← NG.mul_assoc (NG.inv x3) x3 x4]
    _ = NG.mul (NG.mul NG.one x4) (NG.inv x2) := by rw [NG.inv_mul_cancel]
    _ = NG.mul x4 (NG.inv x2) := by rw [NG.one_mul]

theorem nonabelian_c2a_four_term_deficit_identity {R : Type} [G : OrdAddGroupUnit R]
    (H1 H2 HA HB HD HDS HZ : R)
    (hZ : HZ = gsub (nsmul 4 H1) H2) :
    let sigma_plus := gsub H2 H1
    let E_Lquot := gsub HDS (gsub (nsmul 2 H1) H2)
    let I_DS := gsub HD HDS
    let I_13 := gsub (nsmul 2 H1) HA
    let I_24 := gsub (nsmul 2 H1) HB
    let I_AB_D := gsub (G.add HA HB) (G.add HZ HD)
    gsub (nsmul 2 sigma_plus) E_Lquot =
      G.add I_DS (G.add I_13 (G.add I_24 I_AB_D)) := by
  rw [hZ]
  dsimp only [gsub]
  have hlhs :
      G.add (nsmul 2 (G.add H2 (G.neg H1)))
            (G.neg (G.add HDS (G.neg (G.add (nsmul 2 H1) (G.neg H2))))) =
      G.add H2 (G.neg HDS) := by
    rw [nsmul_add_right, nsmul_neg, neg_add, neg_neg]
    have h2H2 : nsmul 2 H2 = G.add H2 H2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, nsmul_add_left, nsmul_one]
    rw [h2H2]
    let p := nsmul 2 H1
    change G.add (G.add (G.add H2 H2) (G.neg p)) (G.add (G.neg HDS) (G.add p (G.neg H2))) =
      G.add H2 (G.neg HDS)
    calc G.add (G.add (G.add H2 H2) (G.neg p)) (G.add (G.neg HDS) (G.add p (G.neg H2)))
        = G.add (G.add H2 H2) (G.add (G.neg p) (G.add (G.neg HDS) (G.add p (G.neg H2)))) :=
            G.add_assoc _ _ _
      _ = G.add (G.add H2 H2) (G.add (G.neg p) (G.add (G.add p (G.neg H2)) (G.neg HDS))) := by
            rw [G.add_comm (G.neg HDS)]
      _ = G.add (G.add H2 H2) (G.add (G.add (G.neg p) (G.add p (G.neg H2))) (G.neg HDS)) := by
            rw [← G.add_assoc (G.neg p)]
      _ = G.add (G.add H2 H2) (G.add (G.neg H2) (G.neg HDS)) := by
            rw [← G.add_assoc (G.neg p) p (G.neg H2), G.add_left_neg, G.zero_add]
      _ = G.add (G.add (G.add H2 H2) (G.neg H2)) (G.neg HDS) := (G.add_assoc _ _ _).symm
      _ = G.add H2 (G.neg HDS) := by rw [G.add_assoc H2 H2, add_right_neg, add_zero]
  have hrhs :
      G.add (G.add HD (G.neg HDS))
        (G.add (G.add (nsmul 2 H1) (G.neg HA))
          (G.add (G.add (nsmul 2 H1) (G.neg HB))
            (G.add (G.add HA HB) (G.neg (G.add (G.add (nsmul 4 H1) (G.neg H2)) HD))))) =
      G.add H2 (G.neg HDS) := by
    rw [neg_add, neg_add, neg_neg]
    have h4 : nsmul 4 H1 = G.add (nsmul 2 H1) (nsmul 2 H1) := by
      rw [show (4 : Nat) = 2 + 2 from rfl, nsmul_add_left]
    rw [h4, neg_add]
    let p := nsmul 2 H1
    change G.add (G.add HD (G.neg HDS))
      (G.add (G.add p (G.neg HA))
        (G.add (G.add p (G.neg HB))
          (G.add (G.add HA HB) (G.add (G.add (G.add (G.neg p) (G.neg p)) H2) (G.neg HD))))) =
      G.add H2 (G.neg HDS)
    have hpair :
        G.add (G.add p (G.neg HA)) (G.add p (G.neg HB)) =
        G.add (G.add p p) (G.neg (G.add HA HB)) := by
      rw [neg_add]
      calc G.add (G.add p (G.neg HA)) (G.add p (G.neg HB))
          = G.add p (G.add (G.neg HA) (G.add p (G.neg HB))) := G.add_assoc _ _ _
        _ = G.add p (G.add (G.add (G.neg HA) p) (G.neg HB)) := by rw [← G.add_assoc (G.neg HA) p]
        _ = G.add p (G.add (G.add p (G.neg HA)) (G.neg HB)) := by rw [G.add_comm (G.neg HA) p]
        _ = G.add p (G.add p (G.add (G.neg HA) (G.neg HB))) := by rw [G.add_assoc p (G.neg HA)]
        _ = G.add (G.add p p) (G.add (G.neg HA) (G.neg HB)) := (G.add_assoc _ _ _).symm
    have hnegp : G.add (G.neg p) (G.neg p) = G.neg (G.add p p) := (neg_add p p).symm
    let P := G.add p p; let Q := G.add HA HB
    have hinner :
        G.add (G.add p (G.neg HA))
          (G.add (G.add p (G.neg HB))
            (G.add Q (G.add (G.add (G.add (G.neg p) (G.neg p)) H2) (G.neg HD)))) =
        G.add H2 (G.neg HD) := by
      rw [← G.add_assoc (G.add p (G.neg HA)) (G.add p (G.neg HB)), hpair, hnegp]
      change G.add (G.add P (G.neg Q)) (G.add Q (G.add (G.add (G.neg P) H2) (G.neg HD))) =
        G.add H2 (G.neg HD)
      calc G.add (G.add P (G.neg Q)) (G.add Q (G.add (G.add (G.neg P) H2) (G.neg HD)))
          = G.add P (G.add (G.neg Q) (G.add Q (G.add (G.add (G.neg P) H2) (G.neg HD)))) :=
              G.add_assoc _ _ _
        _ = G.add P (G.add (G.add (G.neg P) H2) (G.neg HD)) := by
              rw [← G.add_assoc (G.neg Q) Q, G.add_left_neg, G.zero_add]
        _ = G.add (G.add P (G.add (G.neg P) H2)) (G.neg HD) := (G.add_assoc _ _ _).symm
        _ = G.add H2 (G.neg HD) := by rw [← G.add_assoc P (G.neg P) H2, add_right_neg, G.zero_add]
    rw [hinner]
    calc G.add (G.add HD (G.neg HDS)) (G.add H2 (G.neg HD))
        = G.add (G.add (G.neg HDS) HD) (G.add (G.neg HD) H2) := by
            rw [G.add_comm HD (G.neg HDS), G.add_comm H2 (G.neg HD)]
      _ = G.add (G.neg HDS) (G.add HD (G.add (G.neg HD) H2)) := G.add_assoc _ _ _
      _ = G.add (G.neg HDS) H2 := by rw [← G.add_assoc HD (G.neg HD) H2, add_right_neg, G.zero_add]
      _ = G.add H2 (G.neg HDS) := G.add_comm _ _
  rw [hlhs, hrhs]

theorem nonabelian_c2a_universal_bound {R : Type} [G : OrdAddGroupUnit R]
    (H1 H2 HA HB HD HDS HZ : R)
    (hZ : HZ = gsub (nsmul 4 H1) H2)
    (hI_DS : G.le G.zero (gsub HD HDS))
    (hI_13 : G.le G.zero (gsub (nsmul 2 H1) HA))
    (hI_24 : G.le G.zero (gsub (nsmul 2 H1) HB))
    (hI_AB_D : G.le G.zero (gsub (G.add HA HB) (G.add HZ HD))) :
    G.le (gsub HDS (gsub (nsmul 2 H1) H2)) (nsmul 2 (gsub H2 H1)) := by
  have hdef_nn :
      G.le G.zero (G.add (gsub HD HDS)
        (G.add (gsub (nsmul 2 H1) HA)
          (G.add (gsub (nsmul 2 H1) HB)
            (gsub (G.add HA HB) (G.add HZ HD))))) :=
    add_nonneg hI_DS (add_nonneg hI_13 (add_nonneg hI_24 hI_AB_D))
  rw [← nonabelian_c2a_four_term_deficit_identity H1 H2 HA HB HD HDS HZ hZ] at hdef_nn
  have h := add_le_add_right hdef_nn (gsub HDS (gsub (nsmul 2 H1) H2))
  rw [G.zero_add, gsub_add_cancel] at h
  exact h

theorem theorem_NA_chiral_break_A4_witness :
    (2 : Nat) ^ 8 = 256 ∧ (3 : Nat) ^ 5 = 243 ∧ (3 : Nat) ^ 5 < (2 : Nat) ^ 8 := by
  decide

end AbelianTowerCore
