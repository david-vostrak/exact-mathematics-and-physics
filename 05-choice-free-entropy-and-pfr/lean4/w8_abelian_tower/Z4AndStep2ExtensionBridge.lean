-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
namespace Z4AndStep2ExtensionBridge

abbrev F2 := Fin 2
abbrev Z4 := Fin 4

def f2Xor (a b : F2) : F2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
def f2And (a b : F2) : F2 := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩

def z4Add (x y : Z4) : Z4 := ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩
def z4Neg (x : Z4) : Z4 := ⟨(4 - x.val) % 4, Nat.mod_lt _ (by decide)⟩
def z4Sub (x y : Z4) : Z4 := z4Add x (z4Neg y)
def z4Mu2 (x : Z4) : Z4 := z4Add x x

def wittSec (a : F2) : Z4 := ⟨a.val, by omega⟩
def wittTwo (b : F2) : Z4 := ⟨2 * b.val, by omega⟩
def wittProj (x : Z4) : F2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem forall_fin2 (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem forall_fin4 (P : Fin 4 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem witt_add_identity (u1 v1 u2 v2 : F2) :
    z4Add (z4Add (wittSec u1) (wittTwo v1)) (z4Add (wittSec u2) (wittTwo v2)) =
      z4Add (wittSec (f2Xor u1 u2)) (wittTwo (f2Xor (f2Xor v1 v2) (f2And u1 u2))) := by
  revert u1 v1 u2 v2
  refine forall_fin2 _ ?_ ?_ <;> refine forall_fin2 _ ?_ ?_ <;>
    refine forall_fin2 _ ?_ ?_ <;> refine forall_fin2 _ ?_ ?_ <;> decide

theorem witt_cocycle_identity (x y z : F2) :
    f2Xor (f2And x y) (f2And (f2Xor x y) z) = f2Xor (f2And y z) (f2And x (f2Xor y z)) ∧
    f2And x y = f2And y x := by
  revert x y z
  refine forall_fin2 _ ?_ ?_ <;> refine forall_fin2 _ ?_ ?_ <;> refine forall_fin2 _ ?_ ?_ <;> decide

theorem z4_exact_seq_and_collapse (x1 x2 : Z4) (b : F2) :
    wittProj (wittTwo b) = ⟨0, by decide⟩ ∧
    z4Mu2 (wittTwo b) = ⟨0, by decide⟩ ∧
    z4Sub (z4Add x1 x2) (z4Sub x1 x2) = z4Mu2 x2 := by
  revert x1 x2 b
  refine forall_fin4 _ ?_ ?_ ?_ ?_ <;> refine forall_fin4 _ ?_ ?_ ?_ ?_ <;>
    refine forall_fin2 _ ?_ ?_ <;> decide

abbrev Z4Vec (d : Nat) := Fin d → Z4
abbrev F2Vec (d : Nat) := Fin d → F2

theorem z4Vec_witt_add_identity (d : Nat) (u1 v1 u2 v2 : F2Vec d) :
    (fun i => z4Add (z4Add (wittSec (u1 i)) (wittTwo (v1 i)))
                    (z4Add (wittSec (u2 i)) (wittTwo (v2 i)))) =
    (fun i => z4Add (wittSec (f2Xor (u1 i) (u2 i)))
                    (wittTwo (f2Xor (f2Xor (v1 i) (v2 i)) (f2And (u1 i) (u2 i))))) := by
  funext i
  exact witt_add_identity (u1 i) (v1 i) (u2 i) (v2 i)

theorem z4Vec_collapse_identity (d : Nat) (x1 x2 : Z4Vec d) :
    (fun i => z4Sub (z4Add (x1 i) (x2 i)) (z4Sub (x1 i) (x2 i))) =
    (fun i => z4Mu2 (x2 i)) := by
  funext i
  exact (z4_exact_seq_and_collapse (x1 i) (x2 i) ⟨0, by decide⟩).2.2

class OrdAbGroup (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  le : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  add_le_add_left : ∀ {a b : R} (c : R), le a b → le (add c a) (add c b)

section SharpZ4Entropy

variable {R : Type} [G : OrdAbGroup R]

def gsub (a b : R) : R := G.add a (G.neg b)

def gnsmul : Nat → R → R
  | 0, _ => G.zero
  | n + 1, x => G.add (gnsmul n x) x

theorem g_add_zero (a : R) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]
theorem g_add_right_neg (a : R) : G.add a (G.neg a) = G.zero := by rw [G.add_comm, G.add_left_neg]

theorem g_add_le_add_right {a b : R} (h : G.le a b) (c : R) : G.le (G.add a c) (G.add b c) := by
  rw [G.add_comm a c, G.add_comm b c]; exact G.add_le_add_left c h

theorem g_add_le_add {a b c d : R} (h1 : G.le a b) (h2 : G.le c d) :
    G.le (G.add a c) (G.add b d) :=
  G.le_trans (g_add_le_add_right h1 c) (G.add_le_add_left b h2)

theorem gnsmul_add_left (m n : Nat) (x : R) :
    gnsmul (m + n) x = G.add (gnsmul m x) (gnsmul n x) := by
  induction n with
  | zero => simp [gnsmul, g_add_zero]
  | succ k ih => rw [Nat.add_succ, gnsmul, ih, gnsmul, G.add_assoc]

theorem gnsmul_add_right (n : Nat) (x y : R) :
    gnsmul n (G.add x y) = G.add (gnsmul n x) (gnsmul n y) := by
  induction n with
  | zero => simp [gnsmul, G.zero_add]
  | succ k ih =>
    simp only [gnsmul, ih]
    calc G.add (G.add (gnsmul k x) (gnsmul k y)) (G.add x y)
        = G.add (gnsmul k x) (G.add (gnsmul k y) (G.add x y)) := G.add_assoc _ _ _
      _ = G.add (gnsmul k x) (G.add x (G.add (gnsmul k y) y)) := by
            rw [← G.add_assoc (gnsmul k y) x y, G.add_comm (gnsmul k y) x, G.add_assoc]
      _ = G.add (G.add (gnsmul k x) x) (G.add (gnsmul k y) y) := (G.add_assoc _ _ _).symm

theorem gnsmul_mono (n : Nat) {x y : R} (h : G.le x y) : G.le (gnsmul n x) (gnsmul n y) := by
  induction n with
  | zero => exact G.le_refl G.zero
  | succ k ih => exact g_add_le_add ih h

theorem gnsmul_le_of_nonneg {m n : Nat} (hmn : m ≤ n) {x : R} (hx : G.le G.zero x) :
    G.le (gnsmul m x) (gnsmul n x) := by
  have hsplit : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
  rw [hsplit, gnsmul_add_left]
  have hdiff : G.le G.zero (gnsmul (n - m) x) := by
    have h0 : gnsmul (n - m) G.zero = G.zero := by
      induction (n - m) with | zero => rfl | succ k ih => simp [gnsmul, ih, G.zero_add]
    rw [← h0]; exact gnsmul_mono (n - m) hx
  have h1 := G.add_le_add_left (gnsmul m x) hdiff
  rw [g_add_zero] at h1
  exact h1

theorem entropic_witt_collapse_6line
    (hW hW_cond iWS hSum_cond hDiff_cond hXbar_U sigPlus sigMinus d0 : R)
    (hchain : hW = G.add hW_cond iWS)
    (hsubadd : G.le hW_cond (G.add hSum_cond hDiff_cond))
    (hsum : G.add hSum_cond d0 = G.add hXbar_U sigPlus)
    (hdiff : G.add hDiff_cond d0 = G.add hXbar_U sigMinus)
    (hdpin : G.le iWS d0) :
    G.le (G.add hW d0) (G.add (gnsmul 2 hXbar_U) (G.add sigPlus sigMinus)) := by

  have h1 : G.le hW (G.add (G.add hSum_cond hDiff_cond) d0) := by
    rw [hchain]; exact g_add_le_add hsubadd hdpin
  have h2 : G.le (G.add hW d0) (G.add (G.add (G.add hSum_cond hDiff_cond) d0) d0) :=
    g_add_le_add_right h1 d0
  have hre : G.add (G.add (G.add hSum_cond hDiff_cond) d0) d0 =
      G.add (G.add hSum_cond d0) (G.add hDiff_cond d0) := by
    calc G.add (G.add (G.add hSum_cond hDiff_cond) d0) d0
        = G.add (G.add hSum_cond (G.add hDiff_cond d0)) d0 := by rw [G.add_assoc hSum_cond hDiff_cond d0]
      _ = G.add hSum_cond (G.add (G.add hDiff_cond d0) d0) := G.add_assoc _ _ _
      _ = G.add hSum_cond (G.add d0 (G.add hDiff_cond d0)) := by rw [G.add_comm (G.add hDiff_cond d0) d0]
      _ = G.add (G.add hSum_cond d0) (G.add hDiff_cond d0) := (G.add_assoc _ _ _).symm
  rw [hre, hsum, hdiff] at h2
  have hrhs : G.add (G.add hXbar_U sigPlus) (G.add hXbar_U sigMinus) =
      G.add (gnsmul 2 hXbar_U) (G.add sigPlus sigMinus) := by
    have h2x : gnsmul 2 hXbar_U = G.add hXbar_U hXbar_U := by simp [gnsmul, G.zero_add]
    rw [h2x]
    calc G.add (G.add hXbar_U sigPlus) (G.add hXbar_U sigMinus)
        = G.add hXbar_U (G.add sigPlus (G.add hXbar_U sigMinus)) := G.add_assoc _ _ _
      _ = G.add hXbar_U (G.add hXbar_U (G.add sigPlus sigMinus)) := by
            rw [← G.add_assoc sigPlus hXbar_U sigMinus, G.add_comm sigPlus hXbar_U, G.add_assoc]
      _ = G.add (G.add hXbar_U hXbar_U) (G.add sigPlus sigMinus) := (G.add_assoc _ _ _).symm
  rw [hrhs] at h2
  exact h2

theorem z4_parametric_entropic_pfr_algebra
    (hDen αNum : Nat)
    (dXUH hXbarU hW d1 d2 mSig d0 : R)
    (hid : G.add (gnsmul 2 dXUH) hXbarU = G.add hW (G.add (gnsmul 2 d2) (gnsmul 2 d1)))
    (hwitt : G.le (G.add hW d0) (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)))
    (hhU : G.le hXbarU (gnsmul 2 d1))
    (hcall1 : G.le (G.add (gnsmul (2 * hDen) d1) (gnsmul αNum d0)) (gnsmul αNum mSig))
    (hcall2 : G.le (gnsmul (2 * hDen) d2) (gnsmul αNum mSig))
    (hd0_nn : G.le G.zero d0) :
    G.le (gnsmul (2 * hDen) dXUH) (gnsmul (3 * hDen + 3 * αNum) mSig) := by
  have hstep1 : G.le (G.add (G.add (gnsmul 2 dXUH) hXbarU) d0)
      (G.add (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1))) := by
    rw [hid]
    have hre : G.add (G.add hW (G.add (gnsmul 2 d2) (gnsmul 2 d1))) d0 =
        G.add (G.add hW d0) (G.add (gnsmul 2 d2) (gnsmul 2 d1)) := by
      rw [G.add_assoc hW, G.add_comm (G.add (gnsmul 2 d2) (gnsmul 2 d1)) d0, ← G.add_assoc hW]
    rw [hre]
    exact g_add_le_add_right hwitt _
  have hstep2 : G.le (G.add (gnsmul 2 dXUH) d0)
      (G.add (G.add hXbarU (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1))) := by
    have hneg := g_add_le_add_right hstep1 (G.neg hXbarU)
    have hlhs : G.add (G.add (G.add (gnsmul 2 dXUH) hXbarU) d0) (G.neg hXbarU) =
        G.add (gnsmul 2 dXUH) d0 := by
      calc G.add (G.add (G.add (gnsmul 2 dXUH) hXbarU) d0) (G.neg hXbarU)
          = G.add (G.add (gnsmul 2 dXUH) d0) (G.add hXbarU (G.neg hXbarU)) := by
              rw [G.add_assoc (gnsmul 2 dXUH) hXbarU d0, G.add_comm hXbarU d0,
                  ← G.add_assoc (gnsmul 2 dXUH) d0 hXbarU, G.add_assoc]
        _ = G.add (gnsmul 2 dXUH) d0 := by rw [g_add_right_neg, g_add_zero]
    have hrhs : G.add (G.add (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1)))
          (G.neg hXbarU) =
        G.add (G.add hXbarU (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1)) := by
      have h2x : gnsmul 2 hXbarU = G.add hXbarU hXbarU := by simp [gnsmul, G.zero_add]
      rw [h2x]
      let T := G.add (gnsmul 3 mSig) (G.add (gnsmul 2 d2) (gnsmul 2 d1))
      have hre1 : G.add (G.add (G.add hXbarU hXbarU) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1)) =
          G.add (G.add hXbarU T) hXbarU := by
        calc G.add (G.add (G.add hXbarU hXbarU) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1))
            = G.add (G.add hXbarU hXbarU) T := G.add_assoc _ _ _
          _ = G.add hXbarU (G.add hXbarU T) := G.add_assoc _ _ _
          _ = G.add hXbarU (G.add T hXbarU) := by rw [G.add_comm hXbarU T]
          _ = G.add (G.add hXbarU T) hXbarU := (G.add_assoc _ _ _).symm
      rw [hre1, G.add_assoc, g_add_right_neg, g_add_zero]
      exact (G.add_assoc _ _ _).symm
    rw [hlhs, hrhs] at hneg
    exact hneg
  have hstep3 : G.le (G.add (gnsmul 2 dXUH) d0)
      (G.add (G.add (gnsmul 4 d1) (gnsmul 2 d2)) (gnsmul 3 mSig)) := by
    have ha := G.le_trans hstep2 (g_add_le_add_right (g_add_le_add_right hhU (gnsmul 3 mSig)) _)
    have hr : G.add (G.add (gnsmul 2 d1) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1)) =
        G.add (G.add (gnsmul 4 d1) (gnsmul 2 d2)) (gnsmul 3 mSig) := by
      have h4 : gnsmul 4 d1 = G.add (gnsmul 2 d1) (gnsmul 2 d1) := gnsmul_add_left 2 2 d1
      rw [h4]
      calc G.add (G.add (gnsmul 2 d1) (gnsmul 3 mSig)) (G.add (gnsmul 2 d2) (gnsmul 2 d1))
          = G.add (G.add (gnsmul 2 d1) (gnsmul 3 mSig)) (G.add (gnsmul 2 d1) (gnsmul 2 d2)) := by
              rw [G.add_comm (gnsmul 2 d2) (gnsmul 2 d1)]
        _ = G.add (gnsmul 2 d1) (G.add (gnsmul 3 mSig) (G.add (gnsmul 2 d1) (gnsmul 2 d2))) := G.add_assoc _ _ _
        _ = G.add (gnsmul 2 d1) (G.add (G.add (gnsmul 2 d1) (gnsmul 2 d2)) (gnsmul 3 mSig)) := by
              rw [G.add_comm (gnsmul 3 mSig)]
        _ = G.add (G.add (gnsmul 2 d1) (G.add (gnsmul 2 d1) (gnsmul 2 d2))) (gnsmul 3 mSig) := (G.add_assoc _ _ _).symm
        _ = G.add (G.add (G.add (gnsmul 2 d1) (gnsmul 2 d1)) (gnsmul 2 d2)) (gnsmul 3 mSig) := by
              rw [G.add_assoc (gnsmul 2 d1) (gnsmul 2 d1) (gnsmul 2 d2)]
    rw [hr] at ha; exact ha
  have hmul_id : ∀ (a b : Nat) (x : R), gnsmul a (gnsmul b x) = gnsmul (a * b) x := by
    intro a b x; induction a with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [gnsmul, ih, Nat.succ_mul, gnsmul_add_left]
  have hscale := gnsmul_mono hDen hstep3
  rw [gnsmul_add_right, gnsmul_add_right, gnsmul_add_right,
      hmul_id, hmul_id, hmul_id, hmul_id] at hscale
  have h2c1 := gnsmul_mono 2 hcall1
  rw [gnsmul_add_right, hmul_id, hmul_id, hmul_id] at h2c1
  have hadd2a := g_add_le_add_right hscale (gnsmul (2 * αNum) d0)
  have h100_le : G.le (gnsmul (2 * hDen) dXUH)
      (G.add (G.add (gnsmul (2 * hDen) dXUH) (gnsmul hDen d0)) (gnsmul (2 * αNum) d0)) := by
    have hpos1 : G.le G.zero (gnsmul hDen d0) :=
      gnsmul_le_of_nonneg (m := 0) (n := hDen) (Nat.zero_le hDen) hd0_nn
    have hpos2 : G.le G.zero (gnsmul (2 * αNum) d0) :=
      gnsmul_le_of_nonneg (m := 0) (n := 2 * αNum) (Nat.zero_le _) hd0_nn
    have hp := g_add_le_add hpos1 hpos2
    rw [G.zero_add] at hp
    have h1 := G.add_le_add_left (gnsmul (2 * hDen) dXUH) hp
    rw [g_add_zero, ← G.add_assoc] at h1
    exact h1
  have h4eq : hDen * 4 = 2 * (2 * hDen) := by omega
  have h2eq : hDen * 2 = 2 * hDen := by omega
  have h3eq : hDen * 3 = 3 * hDen := by omega
  rw [h4eq, h2eq, h3eq] at hadd2a
  have hrhs_re :
      G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * hDen) d2)) (gnsmul (3 * hDen) mSig)) (gnsmul (2 * αNum) d0) =
      G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * αNum) d0)) (gnsmul (2 * hDen) d2)) (gnsmul (3 * hDen) mSig) := by
    calc G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * hDen) d2)) (gnsmul (3 * hDen) mSig)) (gnsmul (2 * αNum) d0)
        = G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * hDen) d2)) (G.add (gnsmul (3 * hDen) mSig) (gnsmul (2 * αNum) d0)) := G.add_assoc _ _ _
      _ = G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * hDen) d2)) (G.add (gnsmul (2 * αNum) d0) (gnsmul (3 * hDen) mSig)) := by
            rw [G.add_comm (gnsmul (3 * hDen) mSig)]
      _ = G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * hDen) d2)) (gnsmul (2 * αNum) d0)) (gnsmul (3 * hDen) mSig) := (G.add_assoc _ _ _).symm
      _ = G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * αNum) d0)) (gnsmul (2 * hDen) d2)) (gnsmul (3 * hDen) mSig) := by
            rw [G.add_assoc (gnsmul (2 * (2 * hDen)) d1), G.add_comm (gnsmul (2 * hDen) d2), ← G.add_assoc (gnsmul (2 * (2 * hDen)) d1)]
  have hbound : G.le
      (G.add (G.add (G.add (gnsmul (2 * (2 * hDen)) d1) (gnsmul (2 * αNum) d0)) (gnsmul (2 * hDen) d2)) (gnsmul (3 * hDen) mSig))
      (gnsmul (3 * hDen + 3 * αNum) mSig) := by
    have hb := g_add_le_add_right (g_add_le_add h2c1 hcall2) (gnsmul (3 * hDen) mSig)
    rw [← gnsmul_add_left, ← gnsmul_add_left] at hb
    have hsum : 2 * αNum + αNum + 3 * hDen = 3 * hDen + 3 * αNum := by omega
    rw [hsum] at hb
    exact hb
  rw [hrhs_re] at hadd2a
  exact G.le_trans h100_le (G.le_trans hadd2a hbound)

theorem z4_bundleA_o23_entropic_pfr_algebra
    (dXUH hXbarU hW d1 d2 mSig d0 : R)
    (hid : G.add (gnsmul 2 dXUH) hXbarU = G.add hW (G.add (gnsmul 2 d2) (gnsmul 2 d1)))
    (hwitt : G.le (G.add hW d0) (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)))
    (hhU : G.le hXbarU (gnsmul 2 d1))
    (hcall1 : G.le (G.add (gnsmul 400 d1) (gnsmul 1503 d0)) (gnsmul 1503 mSig))
    (hcall2 : G.le (gnsmul 400 d2) (gnsmul 1503 mSig))
    (hd0_nn : G.le G.zero d0) :
    G.le (gnsmul 400 dXUH) (gnsmul 5109 mSig) :=
  z4_parametric_entropic_pfr_algebra 200 1503 dXUH hXbarU hW d1 d2 mSig d0 hid hwitt hhU hcall1 hcall2 hd0_nn

theorem z4_bundleB_finite2law_entropic_pfr_algebra
    (dXUH hXbarU hW d1 d2 mSig d0 : R)
    (hid : G.add (gnsmul 2 dXUH) hXbarU = G.add hW (G.add (gnsmul 2 d2) (gnsmul 2 d1)))
    (hwitt : G.le (G.add hW d0) (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)))
    (hhU : G.le hXbarU (gnsmul 2 d1))
    (hcall1 : G.le (G.add (gnsmul 200 d1) (gnsmul 817 d0)) (gnsmul 817 mSig))
    (hcall2 : G.le (gnsmul 200 d2) (gnsmul 817 mSig))
    (hd0_nn : G.le G.zero d0) :
    G.le (gnsmul 200 dXUH) (gnsmul 2751 mSig) :=
  z4_parametric_entropic_pfr_algebra 100 817 dXUH hXbarU hW d1 d2 mSig d0 hid hwitt hhU hcall1 hcall2 hd0_nn

theorem z4_bundleB_finiteCyclic_entropic_pfr_algebra
    (dXUH hXbarU hW d1 d2 mSig d0 : R)
    (hid : G.add (gnsmul 2 dXUH) hXbarU = G.add hW (G.add (gnsmul 2 d2) (gnsmul 2 d1)))
    (hwitt : G.le (G.add hW d0) (G.add (gnsmul 2 hXbarU) (gnsmul 3 mSig)))
    (hhU : G.le hXbarU (gnsmul 2 d1))
    (hcall1 : G.le (G.add (gnsmul 100 d1) (gnsmul 593 d0)) (gnsmul 593 mSig))
    (hcall2 : G.le (gnsmul 100 d2) (gnsmul 593 mSig))
    (hd0_nn : G.le G.zero d0) :
    G.le (gnsmul 100 dXUH) (gnsmul 1929 mSig) :=
  z4_parametric_entropic_pfr_algebra 50 593 dXUH hXbarU hW d1 d2 mSig d0 hid hwitt hhU hcall1 hcall2 hd0_nn

end SharpZ4Entropy

theorem z4_g35free_exponents_cert :

    (9 * 200 + 3 * 1103 = 5109) ∧ (5109 < 13 * 400) ∧
    (7 * 200 + 3 * 1103 = 4709) ∧ (4709 < 24 * 200) ∧
    (8 * 200 + 3 * 1103 = 4909) ∧ (4909 < 25 * 200) ∧ (4909 < 64 * 200) ∧

    (9 * 100 + 3 * 617 = 2751) ∧ (2751 < 14 * 200) ∧
    (7 * 100 + 3 * 617 = 2551) ∧ (2551 < 26 * 100) ∧
    (8 * 100 + 3 * 617 = 2651) ∧ (2651 < 27 * 100) ∧ (2651 < 64 * 100) ∧

    (6 * 100 + 3 * 443 = 1929) ∧ (1929 < 20 * 100) ∧
    (10 * 100 + 6 * 443 = 3658) ∧ (3658 = 2 * 1829) ∧
    (11 * 100 + 6 * 443 = 3758) ∧ (3758 = 2 * 1879) ∧ (1879 < 38 * 50) ∧ (1879 < 64 * 50) := by
  decide

class AbelianGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_left_neg : ∀ a : α, add (neg a) a = zero

def asub {α : Type} [G : AbelianGroup α] (a b : α) : α := G.add a (G.neg b)

section Step2Extension

variable {V Z : Type} [GV : AbelianGroup V] [GZ : AbelianGroup Z]

theorem ab_add_zero {α : Type} [G : AbelianGroup α] (a : α) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem ab_add_right_neg {α : Type} [G : AbelianGroup α] (a : α) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem ab_add_left_cancel {α : Type} [G : AbelianGroup α] {a b c : α} (h : G.add c a = G.add c b) : a = b := by
  have h1 : G.add (G.neg c) (G.add c a) = G.add (G.neg c) (G.add c b) := by rw [h]
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem ab_neg_neg {α : Type} [G : AbelianGroup α] (a : α) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel (c := G.neg a); rw [ab_add_right_neg, G.add_left_neg]

theorem ab_neg_add {α : Type} [G : AbelianGroup α] (a b : α) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel (c := G.add a b); rw [ab_add_right_neg]; symm
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc a b _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
          rw [← G.add_assoc b (G.neg a) (G.neg b), G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.neg a) := by rw [ab_add_right_neg, ab_add_zero]
    _ = G.zero := ab_add_right_neg a

structure BilinearCocycle (V Z : Type) [AbelianGroup V] [AbelianGroup Z] where
  ω : V → V → Z
  add_left : ∀ u v w, ω (AbelianGroup.add u v) w = AbelianGroup.add (ω u w) (ω v w)
  add_right : ∀ u v w, ω u (AbelianGroup.add v w) = AbelianGroup.add (ω u v) (ω u w)

theorem cocycle_zero_left (c : BilinearCocycle V Z) (w : V) : c.ω GV.zero w = GZ.zero := by
  apply ab_add_left_cancel (c := c.ω GV.zero w)
  rw [← c.add_left, GV.zero_add, ab_add_zero]

theorem cocycle_zero_right (c : BilinearCocycle V Z) (u : V) : c.ω u GV.zero = GZ.zero := by
  apply ab_add_left_cancel (c := c.ω u GV.zero)
  rw [← c.add_right, GV.zero_add, ab_add_zero]

theorem cocycle_neg_left (c : BilinearCocycle V Z) (u w : V) :
    c.ω (GV.neg u) w = GZ.neg (c.ω u w) := by
  apply ab_add_left_cancel (c := c.ω u w)
  rw [← c.add_left, ab_add_right_neg, cocycle_zero_left, ab_add_right_neg]

theorem cocycle_neg_right (c : BilinearCocycle V Z) (u w : V) :
    c.ω u (GV.neg w) = GZ.neg (c.ω u w) := by
  apply ab_add_left_cancel (c := c.ω u w)
  rw [← c.add_right, ab_add_right_neg, cocycle_zero_right, ab_add_right_neg]

def extMul (c : BilinearCocycle V Z) (x y : V × Z) : V × Z :=
  (GV.add x.1 y.1, GZ.add (GZ.add x.2 y.2) (c.ω x.1 y.1))

def extInv (c : BilinearCocycle V Z) (x : V × Z) : V × Z :=
  (GV.neg x.1, GZ.add (GZ.neg x.2) (c.ω x.1 x.1))

def liftSection (φ : V → Z) (u : V) : V × Z := (u, φ u)

theorem step2_diff_ratio_same_fiber (c : BilinearCocycle V Z) (φ : V → Z) (u s : V) :
    let a := liftSection φ u
    let b := liftSection φ (asub u s)
    (extMul c a (extInv c b)).1 = s ∧ (extMul c (extInv c b) a).1 = s := by
  dsimp only [liftSection, extMul, extInv, asub]
  have h1 : GV.add u (GV.neg (GV.add u (GV.neg s))) = s := by
    rw [ab_neg_add, ab_neg_neg, ← GV.add_assoc, ab_add_right_neg, GV.zero_add]
  have h2 : GV.add (GV.neg (GV.add u (GV.neg s))) u = s := by
    rw [GV.add_comm]; exact h1
  exact ⟨h1, h2⟩

theorem step2_diff_ratio_commutator_cancellation (c : BilinearCocycle V Z) (φ : V → Z) (u s : V) :
    let a := liftSection φ u
    let b := liftSection φ (asub u s)
    extMul c (extMul c a (extInv c b)) (extInv c (extMul c (extInv c b) a)) =
      (GV.zero, asub (c.ω u s) (c.ω s u)) := by
  dsimp only [liftSection, extMul, extInv, asub]
  let v := GV.add u (GV.neg s)
  have huv : GV.add u (GV.neg v) = s := by
    dsimp only [v]; rw [ab_neg_add, ab_neg_neg, ← GV.add_assoc, ab_add_right_neg, GV.zero_add]
  have hvu : GV.add (GV.neg v) u = s := by rw [GV.add_comm]; exact huv
  change (GV.add (GV.add u (GV.neg v)) (GV.neg (GV.add (GV.neg v) u)), _) = _
  rw [huv, hvu]
  apply Prod.ext
  · exact ab_add_right_neg s
  ·
    have hcancel_base : ∀ (B X Y S : Z),
        GZ.add (GZ.add (GZ.add B X) (GZ.add (GZ.add (GZ.neg B) (GZ.neg Y)) S)) (GZ.neg S) =
        GZ.add X (GZ.neg Y) := by
      intro B X Y S
      calc GZ.add (GZ.add (GZ.add B X) (GZ.add (GZ.add (GZ.neg B) (GZ.neg Y)) S)) (GZ.neg S)
          = GZ.add (GZ.add B X) (GZ.add (GZ.add (GZ.neg B) (GZ.neg Y)) (GZ.add S (GZ.neg S))) := by
              rw [GZ.add_assoc (GZ.add B X), GZ.add_assoc (GZ.add (GZ.neg B) (GZ.neg Y))]
        _ = GZ.add (GZ.add B X) (GZ.add (GZ.neg B) (GZ.neg Y)) := by
              rw [ab_add_right_neg, ab_add_zero]
        _ = GZ.add B (GZ.add X (GZ.add (GZ.neg B) (GZ.neg Y))) := GZ.add_assoc _ _ _
        _ = GZ.add B (GZ.add (GZ.neg B) (GZ.add X (GZ.neg Y))) := by
              rw [← GZ.add_assoc X (GZ.neg B) (GZ.neg Y), GZ.add_comm X (GZ.neg B), GZ.add_assoc]
        _ = GZ.add (GZ.add B (GZ.neg B)) (GZ.add X (GZ.neg Y)) := (GZ.add_assoc _ _ _).symm
        _ = GZ.add X (GZ.neg Y) := by rw [ab_add_right_neg, GZ.zero_add]
    have hbase2 : GZ.add (GZ.add (GZ.neg (φ v)) (c.ω v v)) (φ u) =
        GZ.add (φ u) (GZ.add (GZ.neg (φ v)) (c.ω v v)) := GZ.add_comm _ _
    let B := GZ.add (φ u) (GZ.add (GZ.neg (φ v)) (c.ω v v))
    change GZ.add (GZ.add (GZ.add B (c.ω u (GV.neg v)))
             (GZ.add (GZ.neg (GZ.add (GZ.add (GZ.add (GZ.neg (φ v)) (c.ω v v)) (φ u)) (c.ω (GV.neg v) u))) (c.ω s s)))
             (c.ω s (GV.neg s)) = GZ.add (c.ω u s) (GZ.neg (c.ω s u))
    rw [hbase2]
    change GZ.add (GZ.add (GZ.add B (c.ω u (GV.neg v)))
             (GZ.add (GZ.neg (GZ.add B (c.ω (GV.neg v) u))) (c.ω s s)))
             (c.ω s (GV.neg s)) = GZ.add (c.ω u s) (GZ.neg (c.ω s u))
    rw [ab_neg_add B (c.ω (GV.neg v) u), cocycle_neg_right c s s,
        hcancel_base B (c.ω u (GV.neg v)) (c.ω (GV.neg v) u) (c.ω s s)]

    rw [cocycle_neg_right, cocycle_neg_left, ab_neg_neg]
    dsimp only [v]
    rw [c.add_right, cocycle_neg_right, ab_neg_add, ab_neg_neg, c.add_left, cocycle_neg_left]
    calc GZ.add (GZ.add (GZ.neg (c.ω u u)) (c.ω u s)) (GZ.add (c.ω u u) (GZ.neg (c.ω s u)))
        = GZ.add (GZ.add (c.ω u s) (GZ.neg (c.ω u u))) (GZ.add (c.ω u u) (GZ.neg (c.ω s u))) := by
            rw [GZ.add_comm (GZ.neg (c.ω u u)) (c.ω u s)]
      _ = GZ.add (c.ω u s) (GZ.add (GZ.neg (c.ω u u)) (GZ.add (c.ω u u) (GZ.neg (c.ω s u)))) := GZ.add_assoc _ _ _
      _ = GZ.add (c.ω u s) (GZ.add (GZ.add (GZ.neg (c.ω u u)) (c.ω u u)) (GZ.neg (c.ω s u))) := by
            rw [← GZ.add_assoc (GZ.neg (c.ω u u))]
      _ = GZ.add (c.ω u s) (GZ.neg (c.ω s u)) := by rw [GZ.add_left_neg, GZ.zero_add]

end Step2Extension

structure H3F3 where
  x : Fin 3
  y : Fin 3
  z : Fin 3
  deriving DecidableEq

def h3Mul (a b : H3F3) : H3F3 :=
  { x := ⟨(a.x.val + b.x.val) % 3, Nat.mod_lt _ (by decide)⟩,
    y := ⟨(a.y.val + b.y.val) % 3, Nat.mod_lt _ (by decide)⟩,
    z := ⟨(a.z.val + b.z.val + a.x.val * b.y.val) % 3, Nat.mod_lt _ (by decide)⟩ }

def h3Inv (a : H3F3) : H3F3 :=
  { x := ⟨(3 - a.x.val) % 3, Nat.mod_lt _ (by decide)⟩,
    y := ⟨(3 - a.y.val) % 3, Nat.mod_lt _ (by decide)⟩,
    z := ⟨(3 - a.z.val + a.x.val * a.y.val) % 3, Nat.mod_lt _ (by decide)⟩ }

def dedupH3 : List H3F3 → List H3F3
  | [] => []
  | a :: rest => let r := dedupH3 rest; if a ∈ r then r else a :: r

def prodSetH3 (A B : List H3F3) : List H3F3 :=
  dedupH3 (A.flatMap (fun a => B.map (fun b => h3Mul a b)))

def diffRightH3 (A : List H3F3) : List H3F3 :=
  prodSetH3 A (A.map h3Inv)

def diffLeftH3 (A : List H3F3) : List H3F3 :=
  prodSetH3 (A.map h3Inv) A

def B_H3F3 : List H3F3 :=
  [⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
   ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
   ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
   ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩]

def g0_H3F3 : H3F3 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
def Bp_H3F3 : List H3F3 := B_H3F3.map (fun b => h3Mul (h3Inv g0_H3F3) b)

theorem h3_f3_left_translation_blowup_witness :
    B_H3F3.length = 4 ∧
    (prodSetH3 B_H3F3 B_H3F3).length = 9 ∧
    (prodSetH3 Bp_H3F3 Bp_H3F3).length = 13 ∧
    (diffRightH3 Bp_H3F3).length = 9 ∧
    (diffLeftH3 Bp_H3F3).length = 9 := by
  decide

structure U4 (p : Nat) where
  a : Fin p
  b : Fin p
  c : Fin p
  u : Fin p
  v : Fin p
  w : Fin p
  deriving DecidableEq

def intToFin (p : Nat) (hp : 0 < p) (x : Int) : Fin p :=
  have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  have hlt : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
  ⟨(x % (p : Int)).toNat, by omega⟩

theorem intToFin_val_int (p : Nat) (hp : 0 < p) (x : Int) :
    ((intToFin p hp x).val : Int) = x % (p : Int) := by
  dsimp only [intToFin]
  have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
  omega

theorem intToFin_eq_iff (p : Nat) (hp : 0 < p) (x y : Int) :
    intToFin p hp x = intToFin p hp y ↔ x % (p : Int) = y % (p : Int) := by
  constructor
  · intro h
    have hv := congrArg (fun f : Fin p => (f.val : Int)) h
    rw [intToFin_val_int, intToFin_val_int] at hv
    exact hv
  · intro h
    apply Fin.ext
    dsimp only [intToFin]
    rw [h]

theorem emod_eq_of_sub_eq_zero (p : Int) (x y : Int) (h : x = y) : x % p = y % p := by
  rw [h]

def u4Mk (p : Nat) (hp : 0 < p) (a b c u v w : Int) : U4 p :=
  { a := intToFin p hp a, b := intToFin p hp b, c := intToFin p hp c,
    u := intToFin p hp u, v := intToFin p hp v, w := intToFin p hp w }

def u4One (p : Nat) (hp : 0 < p) : U4 p := u4Mk p hp 0 0 0 0 0 0

def u4Mul (p : Nat) (hp : 0 < p) (x y : U4 p) : U4 p :=
  let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
  let xu : Int := x.u.val; let xv : Int := x.v.val; let xw : Int := x.w.val
  let ya : Int := y.a.val; let yb : Int := y.b.val; let yc : Int := y.c.val
  let yu : Int := y.u.val; let yv : Int := y.v.val; let yw : Int := y.w.val
  { a := intToFin p hp (xa + ya),
    b := intToFin p hp (xb + yb),
    c := intToFin p hp (xc + yc),
    u := intToFin p hp (xu + yu + xa * yb),
    v := intToFin p hp (xv + yv + xb * yc),
    w := intToFin p hp (xw + yw + xa * yv + xu * yc) }

def u4Inv (p : Nat) (hp : 0 < p) (x : U4 p) : U4 p :=
  let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
  let xu : Int := x.u.val; let xv : Int := x.v.val; let xw : Int := x.w.val
  { a := intToFin p hp (-xa),
    b := intToFin p hp (-xb),
    c := intToFin p hp (-xc),
    u := intToFin p hp (-xu + xa * xb),
    v := intToFin p hp (-xv + xb * xc),
    w := intToFin p hp (-xw + xa * xv + xu * xc - xa * xb * xc) }

def u4Comm (p : Nat) (hp : 0 < p) (x y : U4 p) : U4 p :=
  u4Mul p hp (u4Mul p hp (u4Mul p hp x y) (u4Inv p hp x)) (u4Inv p hp y)

private theorem mod_add_congr {p : Int} {a1 a2 b1 b2 : Int}
    (ha : a1 % p = a2 % p) (hb : b1 % p = b2 % p) : (a1 + b1) % p = (a2 + b2) % p := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem mod_mul_congr {p : Int} {a1 a2 b1 b2 : Int}
    (ha : a1 % p = a2 % p) (hb : b1 % p = b2 % p) : (a1 * b1) % p = (a2 * b2) % p := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem mod_neg_congr {p : Int} {a1 a2 : Int}
    (ha : a1 % p = a2 % p) : (-a1) % p = (-a2) % p := by
  have h : ∀ u : Int, (-u) % p = (0 - u) % p := fun u => by simp
  rw [h a1, h a2, Int.sub_emod, ha, ← Int.sub_emod]

theorem u4_mul_assoc (p : Nat) (hp : 0 < p) (x y z : U4 p) :
    u4Mul p hp (u4Mul p hp x y) z = u4Mul p hp x (u4Mul p hp y z) := by
  let P : Int := (p : Int)
  let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
  let xu : Int := x.u.val; let xv : Int := x.v.val; let xw : Int := x.w.val
  let ya : Int := y.a.val; let yb : Int := y.b.val; let yc : Int := y.c.val
  let yu : Int := y.u.val; let yv : Int := y.v.val; let yw : Int := y.w.val
  let za : Int := z.a.val; let zb : Int := z.b.val; let zc : Int := z.c.val
  let zu : Int := z.u.val; let zv : Int := z.v.val; let zw : Int := z.w.val
  have hmod : ∀ t : Int, ((intToFin p hp t).val : Int) % P = t % P := fun t => by
    rw [intToFin_val_int, Int.emod_emod]
  have hrefl : ∀ t : Int, t % P = t % P := fun _ => rfl
  simp only [u4Mul]
  congr 1 <;> apply (intToFin_eq_iff p hp _ _).mpr
  · exact (mod_add_congr (hmod _) (hrefl _)).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by omega)).trans (mod_add_congr (hrefl _) (hmod _)).symm)
  · exact (mod_add_congr (hmod _) (hrefl _)).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by omega)).trans (mod_add_congr (hrefl _) (hmod _)).symm)
  · exact (mod_add_congr (hmod _) (hrefl _)).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by omega)).trans (mod_add_congr (hrefl _) (hmod _)).symm)
  · exact (mod_add_congr (mod_add_congr (hmod _) (hrefl _)) (mod_mul_congr (hmod _) (hrefl _))).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by rw [Int.add_mul, Int.mul_add]; omega)).trans
        (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _))).symm)
  · exact (mod_add_congr (mod_add_congr (hmod _) (hrefl _)) (mod_mul_congr (hmod _) (hrefl _))).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by rw [Int.add_mul, Int.mul_add]; omega)).trans
        (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _))).symm)
  · exact (mod_add_congr
      (mod_add_congr (mod_add_congr (hmod _) (hrefl _)) (mod_mul_congr (hmod _) (hrefl _)))
      (mod_mul_congr (hmod _) (hrefl _))).trans
      ((emod_eq_of_sub_eq_zero P _ _ (by
          rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_assoc]; omega)).trans
        (mod_add_congr
          (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _)))
          (mod_mul_congr (hrefl _) (hmod _))).symm)

theorem u4_mul_inv_right (p : Nat) (hp : 0 < p) (x : U4 p) :
    u4Mul p hp x (u4Inv p hp x) = u4One p hp := by
  let P : Int := (p : Int)
  let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
  let xu : Int := x.u.val; let xv : Int := x.v.val; let xw : Int := x.w.val
  have hmod : ∀ t : Int, ((intToFin p hp t).val : Int) % P = t % P := fun t => by
    rw [intToFin_val_int, Int.emod_emod]
  have hrefl : ∀ t : Int, t % P = t % P := fun _ => rfl
  simp only [u4Mul, u4Inv, u4One, u4Mk]
  congr 1 <;> apply (intToFin_eq_iff p hp _ _).mpr
  · exact (mod_add_congr (hrefl _) (hmod _)).trans (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · exact (mod_add_congr (hrefl _) (hmod _)).trans (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · exact (mod_add_congr (hrefl _) (hmod _)).trans (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · exact (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by rw [Int.mul_neg]; omega))
  · exact (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by rw [Int.mul_neg]; omega))
  · exact (mod_add_congr
      (mod_add_congr (mod_add_congr (hrefl _) (hmod _)) (mod_mul_congr (hrefl _) (hmod _)))
      (mod_mul_congr (hrefl _) (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by rw [Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_assoc]; omega))

theorem u4_comm_formula (p : Nat) (hp : 0 < p) (x y : U4 p) :
    let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
    let xu : Int := x.u.val; let xv : Int := x.v.val
    let ya : Int := y.a.val; let yb : Int := y.b.val; let yc : Int := y.c.val
    let yu : Int := y.u.val; let yv : Int := y.v.val
    u4Comm p hp x y = u4Mk p hp 0 0 0
      (xa * yb - ya * xb)
      (xb * yc - yb * xc)
      (xa * yv + xu * yc - ya * xv - yu * xc +
        (ya * xb - xa * yb) * (xc + yc)) := by
  let P : Int := (p : Int)
  let xa : Int := x.a.val; let xb : Int := x.b.val; let xc : Int := x.c.val
  let xu : Int := x.u.val; let xv : Int := x.v.val; let xw : Int := x.w.val
  let ya : Int := y.a.val; let yb : Int := y.b.val; let yc : Int := y.c.val
  let yu : Int := y.u.val; let yv : Int := y.v.val; let yw : Int := y.w.val
  have hmod : ∀ t : Int, ((intToFin p hp t).val : Int) % P = t % P := fun t => by
    rw [intToFin_val_int, Int.emod_emod]
  simp only [u4Comm, u4Mul, u4Inv, u4Mk]
  congr 1 <;> apply (intToFin_eq_iff p hp _ _).mpr
  · exact (mod_add_congr ((hmod _).trans (mod_add_congr (hmod _) (hmod _))) (hmod _)).trans
      (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · exact (mod_add_congr ((hmod _).trans (mod_add_congr (hmod _) (hmod _))) (hmod _)).trans
      (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · exact (mod_add_congr ((hmod _).trans (mod_add_congr (hmod _) (hmod _))) (hmod _)).trans
      (emod_eq_of_sub_eq_zero P _ _ (by omega))
  · have hxy_a := hmod (xa + ya)
    have hxinv_b := hmod (-xb)
    have hxyx_a : ((intToFin p hp (((intToFin p hp (xa + ya)).val : Int) + ((intToFin p hp (-xa)).val : Int))).val : Int) % P =
        ((xa + ya) + (-xa)) % P :=
      (hmod _).trans (mod_add_congr (hmod _) (hmod _))
    have hxyx_u : ((intToFin p hp
        (((intToFin p hp (xu + yu + xa * yb)).val : Int) + ((intToFin p hp (-xu + xa * xb)).val : Int) +
          ((intToFin p hp (xa + ya)).val : Int) * ((intToFin p hp (-xb)).val : Int))).val : Int) % P =
        ((xu + yu + xa * yb) + (-xu + xa * xb) + (xa + ya) * (-xb)) % P :=
      (hmod _).trans (mod_add_congr (mod_add_congr (hmod _) (hmod _)) (mod_mul_congr hxy_a hxinv_b))
    exact (mod_add_congr (mod_add_congr hxyx_u (hmod _)) (mod_mul_congr hxyx_a (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by
        dsimp only [xa, xb, xc, xu, xv, xw, ya, yb, yc, yu, yv, yw]
        rw [Int.add_mul, Int.mul_neg, Int.mul_neg, Int.add_mul, Int.add_mul, Int.mul_neg,
            Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega))
  · have hxy_b := hmod (xb + yb)
    have hxinv_c := hmod (-xc)
    have hxyx_b : ((intToFin p hp (((intToFin p hp (xb + yb)).val : Int) + ((intToFin p hp (-xb)).val : Int))).val : Int) % P =
        ((xb + yb) + (-xb)) % P :=
      (hmod _).trans (mod_add_congr (hmod _) (hmod _))
    have hxyx_v : ((intToFin p hp
        (((intToFin p hp (xv + yv + xb * yc)).val : Int) + ((intToFin p hp (-xv + xb * xc)).val : Int) +
          ((intToFin p hp (xb + yb)).val : Int) * ((intToFin p hp (-xc)).val : Int))).val : Int) % P =
        ((xv + yv + xb * yc) + (-xv + xb * xc) + (xb + yb) * (-xc)) % P :=
      (hmod _).trans (mod_add_congr (mod_add_congr (hmod _) (hmod _)) (mod_mul_congr hxy_b hxinv_c))
    exact (mod_add_congr (mod_add_congr hxyx_v (hmod _)) (mod_mul_congr hxyx_b (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by
        dsimp only [xa, xb, xc, xu, xv, xw, ya, yb, yc, yu, yv, yw]
        rw [Int.add_mul, Int.mul_neg, Int.mul_neg, Int.add_mul, Int.add_mul, Int.mul_neg,
            Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega))
  · have hxyx_a : ((intToFin p hp (((intToFin p hp (xa + ya)).val : Int) + ((intToFin p hp (-xa)).val : Int))).val : Int) % P =
        ya % P :=
      (hmod _).trans ((mod_add_congr (hmod _) (hmod _)).trans (emod_eq_of_sub_eq_zero P _ _ (by omega)))
    have hxyx_u : ((intToFin p hp
        (((intToFin p hp (xu + yu + xa * yb)).val : Int) + ((intToFin p hp (-xu + xa * xb)).val : Int) +
          ((intToFin p hp (xa + ya)).val : Int) * ((intToFin p hp (-xb)).val : Int))).val : Int) % P =
        (yu + xa * yb - ya * xb) % P :=
      ((hmod _).trans (mod_add_congr (mod_add_congr (hmod _) (hmod _)) (mod_mul_congr (hmod _) (hmod _)))).trans
        (emod_eq_of_sub_eq_zero P _ _ (by rw [Int.add_mul, Int.mul_neg, Int.mul_neg]; omega))
    have hxyx_w : ((intToFin p hp
        (((intToFin p hp (xw + yw + xa * yv + xu * yc)).val : Int) +
         ((intToFin p hp (-xw + xa * xv + xu * xc - xa * xb * xc)).val : Int) +
         ((intToFin p hp (xa + ya)).val : Int) * ((intToFin p hp (-xv + xb * xc)).val : Int) +
         ((intToFin p hp (xu + yu + xa * yb)).val : Int) * ((intToFin p hp (-xc)).val : Int))).val : Int) % P =
        ((xw + yw + xa * yv + xu * yc) + (-xw + xa * xv + xu * xc - xa * xb * xc) +
         (xa + ya) * (-xv + xb * xc) + (xu + yu + xa * yb) * (-xc)) % P :=
      (hmod _).trans (mod_add_congr
        (mod_add_congr (mod_add_congr (hmod _) (hmod _)) (mod_mul_congr (hmod _) (hmod _)))
        (mod_mul_congr (hmod _) (hmod _)))
    exact (mod_add_congr
      (mod_add_congr (mod_add_congr hxyx_w (hmod _)) (mod_mul_congr hxyx_a (hmod _)))
      (mod_mul_congr hxyx_u (hmod _))).trans
      (emod_eq_of_sub_eq_zero P _ _ (by
        dsimp only [xa, xb, xc, xu, xv, xw, ya, yb, yc, yu, yv, yw]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg,
            Int.add_mul, Int.add_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg,
            Int.mul_add, Int.mul_neg, Int.sub_mul, Int.add_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg,
            Int.mul_add, Int.sub_mul, Int.sub_mul]
        simp only [Int.mul_assoc]
        omega))

theorem u4_nested_triple_commutator (p : Nat) (hp : 0 < p) (g1 g2 g3 : U4 p) :
    let a1 : Int := g1.a.val; let b1 : Int := g1.b.val; let c1 : Int := g1.c.val
    let a2 : Int := g2.a.val; let b2 : Int := g2.b.val; let c2 : Int := g2.c.val
    let a3 : Int := g3.a.val; let c3 : Int := g3.c.val
    u4Comm p hp (u4Comm p hp g1 g2) g3 =
      u4Mk p hp 0 0 0 0 0 ((a1 * b2 - a2 * b1) * c3 - a3 * (b1 * c2 - b2 * c1)) := by
  let P : Int := (p : Int)
  have hmod : ∀ t : Int, ((intToFin p hp t).val : Int) % P = t % P := fun t => by
    rw [intToFin_val_int, Int.emod_emod]
  have h0 : ((intToFin p hp 0).val : Int) = 0 := by
    rw [intToFin_val_int, Int.zero_emod]
  rw [u4_comm_formula p hp g1 g2, u4_comm_formula p hp _ g3]
  simp only [u4Mk, h0, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.sub_zero]
  congr 1
  apply (intToFin_eq_iff p hp _ _).mpr
  have hsub : ∀ u v : Int, u - v = u + -v := fun _ _ => by omega
  rw [hsub, hsub]
  exact mod_add_congr (mod_mul_congr (hmod _) rfl) (mod_neg_congr (mod_mul_congr rfl (hmod _)))

theorem u4_step3_lift_dependence_witness (p : Nat) (hp : 2 ≤ p) :
    let hp0 : 0 < p := by omega
    let g1 := u4Mk p hp0 0 0 0 0 0 0
    let g1' := u4Mk p hp0 0 0 0 1 0 0
    let g2 := u4Mk p hp0 0 0 1 0 0 0
    (u4Comm p hp0 g1 g2).u = (u4Comm p hp0 g1' g2).u ∧
    (u4Comm p hp0 g1 g2).v = (u4Comm p hp0 g1' g2).v ∧
    (u4Comm p hp0 g1 g2).w ≠ (u4Comm p hp0 g1' g2).w := by
  dsimp only
  have hp0 : 0 < p := by omega
  have h0 : ((intToFin p hp0 0).val : Int) = 0 := by rw [intToFin_val_int, Int.zero_emod]
  have h1 : ((intToFin p hp0 1).val : Int) = 1 := by
    rw [intToFin_val_int, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [u4_comm_formula p hp0, u4_comm_formula p hp0]
  simp only [u4Mk, h0, h1]
  refine ⟨trivial, trivial, ?_⟩
  intro heq
  have hm := (intToFin_eq_iff p hp0 _ _).mp heq
  have h0m : (0 : Int) % (p : Int) = 0 := Int.zero_emod _
  have h1m : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hL : (0 * 0 + 0 * 1 - 0 * 0 - 0 * 0 + (0 * 0 - 0 * 0) * (0 + 1) : Int) = 0 := by decide
  have hR : (0 * 0 + 1 * 1 - 0 * 0 - 0 * 0 + (0 * 0 - 0 * 0) * (0 + 1) : Int) = 1 := by decide
  rw [hL, hR, h0m, h1m] at hm
  omega

theorem u4_step3_cubic_nonbilinear_witness (p : Nat) (hp : 2 ≤ p) :
    let hp0 : 0 < p := by omega
    let f (sb sc : Int) : Int :=
      ((u4Comm p hp0 (u4Mk p hp0 1 0 0 0 0 0) (u4Mk p hp0 (-1) sb sc 0 0 0)).w.val : Int)
    (f 1 1 - f 1 0 - f 0 1 + f 0 0) % (p : Int) = ((p - 1 : Nat) : Int) := by
  dsimp only
  have hp0 : 0 < p := by omega
  have h0 : ((intToFin p hp0 0).val : Int) = 0 := by rw [intToFin_val_int, Int.zero_emod]
  have h1 : ((intToFin p hp0 1).val : Int) = 1 := by
    rw [intToFin_val_int, Int.emod_eq_of_lt (by omega) (by omega)]
  have hval : ∀ sb sc : Int,
      ((u4Comm p hp0 (u4Mk p hp0 1 0 0 0 0 0) (u4Mk p hp0 (-1) sb sc 0 0 0)).w.val : Int) =
      (-((intToFin p hp0 sb).val : Int) * ((intToFin p hp0 sc).val : Int)) % (p : Int) := by
    intro sb sc
    rw [u4_comm_formula p hp0]
    simp only [u4Mk, intToFin_val_int, h0, h1, Int.mul_zero, Int.zero_mul, Int.zero_add,
      Int.add_zero, Int.sub_zero, Int.one_mul, Int.zero_sub, Int.neg_mul]
  rw [hval 1 1, hval 1 0, hval 0 1, hval 0 0, h0, h1]
  simp only [Int.mul_zero, Int.neg_zero, Int.zero_emod, Int.sub_zero, Int.add_zero,
      Int.mul_one, Int.emod_emod]
  have hm1 : (-1 : Int) % (p : Int) = ((p - 1 : Nat) : Int) := by
    have h1' : ((-1 : Int) + (p : Int)) % (p : Int) = (-1 : Int) + (p : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod_right] at h1'
    omega
  exact hm1

end Z4AndStep2ExtensionBridge
