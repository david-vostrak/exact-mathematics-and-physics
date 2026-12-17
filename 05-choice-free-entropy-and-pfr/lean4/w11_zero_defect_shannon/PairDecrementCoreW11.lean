-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import FlogW10
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11
import CopyLemmaW11
import ExchangeW11
import MarginalW11

namespace PairDecrementCoreW11

open FlogW10 EntropyW10 GibbsW10 FarkasTransferW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11 CopyLemmaW11
open ExchangeW11 MarginalW11

abbrev Pt := (Nat × Nat) × (Nat × Nat)

def xs4 (v : Nat) (u : Pt) : Nat :=
  cond (v.testBit 0) u.1.1 0 ^^^ cond (v.testBit 1) u.2.1 0 ^^^ cond (v.testBit 2) u.1.2 0 ^^^
    cond (v.testBit 3) u.2.2 0

theorem tb_cond (b : Bool) (c k : Nat) : (cond b c 0).testBit k = (b && c.testBit k) := by
  cases b <;> simp

theorem tb_xs4 (v : Nat) (u : Pt) (k : Nat) : (xs4 v u).testBit k =
    ((((v.testBit 0 && u.1.1.testBit k) ^^ (v.testBit 1 && u.2.1.testBit k)) ^^
      (v.testBit 2 && u.1.2.testBit k)) ^^ (v.testBit 3 && u.2.2.testBit k)) := by
  unfold xs4
  simp only [Nat.testBit_xor, tb_cond]

theorem bool_lin : ∀ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
    (((((a0 ^^ b0) && c0) ^^ ((a1 ^^ b1) && c1)) ^^ ((a2 ^^ b2) && c2)) ^^ ((a3 ^^ b3) && c3)) =
    (((((a0 && c0) ^^ (a1 && c1)) ^^ (a2 && c2)) ^^ (a3 && c3)) ^^
    ((((b0 && c0) ^^ (b1 && c1)) ^^ (b2 && c2)) ^^ (b3 && c3))) := by decide

theorem xs4_xor (v w : Nat) (u : Pt) : xs4 (v ^^^ w) u = xs4 v u ^^^ xs4 w u := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, tb_xs4, tb_xs4, tb_xs4]
  simp only [Nat.testBit_xor]
  exact bool_lin _ _ _ _ _ _ _ _ _ _ _ _

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p

def anyB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyB n p

theorem allB_spec (p : Nat → Bool) : ∀ n, allB n p = true → ∀ i, i < n → p i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i k with hik | hik
    · exact ih h.2 i hik
    · have e : i = k := by omega
      subst e
      exact h.1

theorem anyB_spec (p : Nat → Bool) : ∀ n, anyB n p = true → ∃ i, i < n ∧ p i = true := by
  intro n
  induction n with
  | zero => intro h; simp [anyB] at h
  | succ k ih =>
    intro h
    simp only [anyB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, Nat.lt_succ_self k, h⟩
    · obtain ⟨i, hi, hp⟩ := ih h
      exact ⟨i, by omega, hp⟩

def genBy (mA mC : Nat) : Bool :=
  allB 16 (fun i => !mC.testBit i || anyB 16 (fun x =>
    mA.testBit x && mA.testBit (x ^^^ i) && decide (x ^^^ i < 16) && (x ^^^ (x ^^^ i) == i)))

def J (m : Nat) (u : Pt) : List Nat := joint xs4 m u 16

theorem J_gen (mA mC : Nat) (hg : genBy mA mC = true) (u w : Pt) (h : J mA u = J mA w) : J mC u = J mC w := by
  have hA := (joint_eq_iff xs4 mA u w 16).mp h
  refine (joint_eq_iff xs4 mC u w 16).mpr (fun i hi hb => ?_)
  have h1 := allB_spec _ 16 hg i hi
  simp only [hb, Bool.not_true, Bool.false_or] at h1
  obtain ⟨x, hx, hx'⟩ := anyB_spec _ 16 h1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
  obtain ⟨⟨⟨hax, hay⟩, hlt⟩, heq⟩ := hx'
  rw [← heq, xs4_xor x (x ^^^ i) u, xs4_xor x (x ^^^ i) w, hA x hx hax, hA (x ^^^ i) hlt hay]

def fdEq (m1 m2 : Nat) : Bool := genBy m1 m2 && genBy m2 m1

theorem S_fdEq (M : Nat) (L : Law Pt) (m1 m2 : Nat) (h : fdEq m1 m2 = true) :
    entVec L xs4 16 M m1 = entVec L xs4 16 M m2 := by
  simp only [fdEq, Bool.and_eq_true] at h
  exact S_eq_of_iff M L _ _ (fun a b _ _ => ⟨J_gen m1 m2 h.1 b a, J_gen m2 m1 h.2 b a⟩)

def B (L1 L2 : Law Nat) : Law Pt := (L1.prod L1).prod (L2.prod L2)

def Pres {α : Type} (L : Law α) (σ : α → α) : Prop :=
  (∀ g : α → Nat, sumNat (L.pts.map (fun a => g (σ a))) = sumNat (L.pts.map g)) ∧
  (∀ g : α → Int, sumInt (L.pts.map (fun a => g (σ a))) = sumInt (L.pts.map g))

theorem S_pres {α β : Type} [DecidableEq β] (M : Nat) (L : Law α) (σ : α → α) (hp : Pres L σ) (F : α → β) :
    S M L (fun a => F (σ a)) = S M L F := by
  have hc : ∀ v, countEq L.pts (fun a => F (σ a)) v = countEq L.pts F v := by
    intro v
    rw [countEq_as_sumNat, countEq_as_sumNat]
    exact hp.1 (fun a => if F a = v then 1 else 0)
  unfold S
  have e : L.pts.map (fun a => flog M L.pts.length (countEq L.pts (fun a => F (σ a)) (F (σ a)))) =
      L.pts.map (fun a => (fun x => flog M L.pts.length (countEq L.pts F (F x))) (σ a)) := by
    apply List.map_congr_left
    intro a _
    rw [hc]
  rw [e]
  exact hp.2 (fun x => flog M L.pts.length (countEq L.pts F (F x)))

theorem sumNat_swap_self {α : Type} (A : Law α) (H : α × α → Nat) :
    sumNat ((A.prod A).pts.map (fun p => H (p.2, p.1))) = sumNat ((A.prod A).pts.map H) := by
  rw [sumNat_prod_self, sumNat_prod_self]
  exact (sumNat_double_swap A.pts (fun a b => H (a, b))).symm

theorem sumInt_swap_self {α : Type} (A : Law α) (H : α × α → Int) :
    sumInt ((A.prod A).pts.map (fun p => H (p.2, p.1))) = sumInt ((A.prod A).pts.map H) := by
  rw [sumInt_prod_self, sumInt_prod_self]
  exact (sumInt_double_swap A.pts (fun a b => H (a, b))).symm

theorem pres_swapL {α γ : Type} (A : Law α) (C : Law γ) :
    Pres ((A.prod A).prod C) (fun u => ((u.1.2, u.1.1), u.2)) := by
  constructor
  · intro g
    rw [sumNat_prod_left (A.prod A) C, sumNat_prod_left (A.prod A) C]
    exact sumNat_swap_self A (fun p => sumNat (C.pts.map (fun c => g (p, c))))
  · intro g
    rw [sumInt_prod_left (A.prod A) C, sumInt_prod_left (A.prod A) C]
    exact sumInt_swap_self A (fun p => sumInt (C.pts.map (fun c => g (p, c))))

theorem pres_swapR {α γ : Type} (C : Law γ) (A : Law α) :
    Pres (C.prod (A.prod A)) (fun u => (u.1, (u.2.2, u.2.1))) := by
  constructor
  · intro g
    rw [sumNat_prod_left C (A.prod A), sumNat_prod_left C (A.prod A)]
    apply sumNat_map_congr
    intro c _
    exact sumNat_swap_self A (fun p => g (c, p))
  · intro g
    rw [sumInt_prod_left C (A.prod A), sumInt_prod_left C (A.prod A)]
    apply sumInt_map_congr
    intro c _
    exact sumInt_swap_self A (fun p => g (c, p))

def p02 (i : Nat) : Nat := (i &&& 10) ||| ((i &&& 1) <<< 2) ||| ((i &&& 4) >>> 2)
def p13 (i : Nat) : Nat := (i &&& 5) ||| ((i &&& 2) <<< 2) ||| ((i &&& 8) >>> 2)

theorem p02_bits : ∀ i, i < 16 → p02 i < 16 ∧ p02 (p02 i) = i ∧ (p02 i).testBit 0 = i.testBit 2 ∧
    (p02 i).testBit 1 = i.testBit 1 ∧ (p02 i).testBit 2 = i.testBit 0 ∧ (p02 i).testBit 3 = i.testBit 3 := by decide

theorem p13_bits : ∀ i, i < 16 → p13 i < 16 ∧ p13 (p13 i) = i ∧ (p13 i).testBit 0 = i.testBit 0 ∧
    (p13 i).testBit 1 = i.testBit 3 ∧ (p13 i).testBit 2 = i.testBit 2 ∧ (p13 i).testBit 3 = i.testBit 1 := by decide

theorem bool_sw02 : ∀ a0 a1 a2 a3 c0 c1 c2 c3 : Bool,
    ((((a0 && c2) ^^ (a1 && c1)) ^^ (a2 && c0)) ^^ (a3 && c3)) =
    ((((a2 && c0) ^^ (a1 && c1)) ^^ (a0 && c2)) ^^ (a3 && c3)) := by decide

theorem bool_sw13 : ∀ a0 a1 a2 a3 c0 c1 c2 c3 : Bool,
    ((((a0 && c0) ^^ (a1 && c3)) ^^ (a2 && c2)) ^^ (a3 && c1)) =
    ((((a0 && c0) ^^ (a3 && c1)) ^^ (a2 && c2)) ^^ (a1 && c3)) := by decide

def s02 (u : Pt) : Pt := ((u.1.2, u.1.1), u.2)
def s13 (u : Pt) : Pt := (u.1, (u.2.2, u.2.1))

theorem xs4_s02 (i : Nat) (hi : i < 16) (u : Pt) : xs4 i (s02 u) = xs4 (p02 i) u := by
  obtain ⟨_, _, b0, b1, b2, b3⟩ := p02_bits i hi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [tb_xs4, tb_xs4, b0, b1, b2, b3]
  exact bool_sw02 _ _ _ _ _ _ _ _

theorem xs4_s13 (i : Nat) (hi : i < 16) (u : Pt) : xs4 i (s13 u) = xs4 (p13 i) u := by
  obtain ⟨_, _, b0, b1, b2, b3⟩ := p13_bits i hi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [tb_xs4, tb_xs4, b0, b1, b2, b3]
  exact bool_sw13 _ _ _ _ _ _ _ _

def swRel (p : Nat → Nat) (m m' : Nat) : Bool :=
  allB 16 (fun i => !m.testBit i || m'.testBit (p i)) && allB 16 (fun i => !m'.testBit i || m.testBit (p i))

theorem J_sw (σ : Pt → Pt) (p : Nat → Nat) (hx : ∀ i, i < 16 → ∀ u, xs4 i (σ u) = xs4 (p i) u)
    (hp : ∀ i, i < 16 → p i < 16 ∧ p (p i) = i) (m m' : Nat) (hr : swRel p m m' = true) (u w : Pt) :
    J m (σ u) = J m (σ w) ↔ J m' u = J m' w := by
  simp only [swRel, Bool.and_eq_true] at hr
  constructor
  · intro h
    have hA := (joint_eq_iff xs4 m (σ u) (σ w) 16).mp h
    refine (joint_eq_iff xs4 m' u w 16).mpr (fun i hi hb => ?_)
    have h1 := allB_spec _ 16 hr.2 i hi
    simp only [hb, Bool.not_true, Bool.false_or] at h1
    have e := hA (p i) (hp i hi).1 h1
    rw [hx (p i) (hp i hi).1, hx (p i) (hp i hi).1, (hp i hi).2] at e
    exact e
  · intro h
    have hA := (joint_eq_iff xs4 m' u w 16).mp h
    refine (joint_eq_iff xs4 m (σ u) (σ w) 16).mpr (fun i hi hb => ?_)
    have h1 := allB_spec _ 16 hr.1 i hi
    simp only [hb, Bool.not_true, Bool.false_or] at h1
    rw [hx i hi, hx i hi]
    exact hA (p i) (hp i hi).1 h1

theorem entVec_sw (M : Nat) (L : Law Pt) (σ : Pt → Pt) (hpres : Pres L σ) (p : Nat → Nat)
    (hx : ∀ i, i < 16 → ∀ u, xs4 i (σ u) = xs4 (p i) u) (hp : ∀ i, i < 16 → p i < 16 ∧ p (p i) = i)
    (m m' : Nat) (hr : swRel p m m' = true) :
    entVec L xs4 16 M m = entVec L xs4 16 M m' := by
  show S M L (fun a => J m a) = S M L (fun a => J m' a)
  rw [← S_pres M L σ hpres (fun a => J m a)]
  exact S_eq_of_iff M L _ _ (fun a b _ _ => J_sw σ p hx hp m m' hr b a)

theorem xs4_zero (u : Pt) : xs4 0 u = 0 := by simp [xs4]

theorem J_single (m b : Nat) (K : Pt → Nat) (hb : b < 16) (hmb : m.testBit b = true)
    (hK : ∀ u, xs4 b u = K u) (hm : ∀ i, i < 16 → m.testBit i = true → i = 0 ∨ i = b) (u w : Pt) :
    J m u = J m w ↔ K u = K w := by
  constructor
  · intro h
    have e := (joint_eq_iff xs4 m u w 16).mp h b hb hmb
    rw [hK, hK] at e
    exact e
  · intro h
    refine (joint_eq_iff xs4 m u w 16).mpr (fun i hi hb' => ?_)
    rcases hm i hi hb' with e | e
    · subst e; rw [xs4_zero, xs4_zero]
    · subst e; rw [hK, hK]; exact h

theorem xs4_1 (u : Pt) : xs4 1 u = u.1.1 := by simp (config := { decide := true }) [xs4]
theorem xs4_2 (u : Pt) : xs4 2 u = u.2.1 := by simp (config := { decide := true }) [xs4]
theorem xs4_4 (u : Pt) : xs4 4 u = u.1.2 := by simp (config := { decide := true }) [xs4]
theorem xs4_8 (u : Pt) : xs4 8 u = u.2.2 := by simp (config := { decide := true }) [xs4]

theorem mask3 : ∀ i, i < 16 → Nat.testBit 3 i = true → i = 0 ∨ i = 1 := by decide
theorem mask5 : ∀ i, i < 16 → Nat.testBit 5 i = true → i = 0 ∨ i = 2 := by decide
theorem mask17 : ∀ i, i < 16 → Nat.testBit 17 i = true → i = 0 ∨ i = 4 := by decide
theorem mask257 : ∀ i, i < 16 → Nat.testBit 257 i = true → i = 0 ∨ i = 8 := by decide

theorem J_full (u w : Pt) :
    J 65535 u = J 65535 w ↔ ((u.1.1, u.1.2), (u.2.1, u.2.2)) = ((w.1.1, w.1.2), (w.2.1, w.2.2)) := by
  constructor
  · intro h
    have hA := (joint_eq_iff xs4 65535 u w 16).mp h
    have e1 := hA 1 (by decide) (by decide)
    have e2 := hA 2 (by decide) (by decide)
    have e4 := hA 4 (by decide) (by decide)
    have e8 := hA 8 (by decide) (by decide)
    rw [xs4_1, xs4_1] at e1
    rw [xs4_2, xs4_2] at e2
    rw [xs4_4, xs4_4] at e4
    rw [xs4_8, xs4_8] at e8
    rw [e1, e2, e4, e8]
  · intro h
    have h' : u = w := h
    rw [h']

theorem fi_band (L1 L2 : Law Nat) (M : Nat) (hM : 0 < M) :
    entVec (B L1 L2) xs4 16 M 3 + entVec (B L1 L2) xs4 16 M 5 + entVec (B L1 L2) xs4 16 M 17 +
      entVec (B L1 L2) xs4 16 M 257 ≤ entVec (B L1 L2) xs4 16 M 65535 := by
  have e3 : entVec (B L1 L2) xs4 16 M 3 = S M (B L1 L2) (fun u => u.1.1) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => J_single 3 1 (fun u => u.1.1) (by decide) (by decide) xs4_1 mask3 b a)
  have e5 : entVec (B L1 L2) xs4 16 M 5 = S M (B L1 L2) (fun u => u.2.1) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => J_single 5 2 (fun u => u.2.1) (by decide) (by decide) xs4_2 mask5 b a)
  have e17 : entVec (B L1 L2) xs4 16 M 17 = S M (B L1 L2) (fun u => u.1.2) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => J_single 17 4 (fun u => u.1.2) (by decide) (by decide) xs4_4 mask17 b a)
  have e257 : entVec (B L1 L2) xs4 16 M 257 = S M (B L1 L2) (fun u => u.2.2) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => J_single 257 8 (fun u => u.2.2) (by decide) (by decide) xs4_8 mask257 b a)
  have ef : entVec (B L1 L2) xs4 16 M 65535 = S M (B L1 L2) (fun u => ((u.1.1, u.1.2), (u.2.1, u.2.2))) :=
    S_eq_of_iff M _ _ _ (fun a b _ _ => J_full b a)
  rw [e3, e5, e17, e257, ef]
  have h0 : S M (B L1 L2) (fun u => u.1.1) = ((L2.prod L2).pts.length : Int) * S M (L1.prod L1) (fun q => q.1) :=
    S_prod_fst M (L1.prod L1) (L2.prod L2) (fun q => q.1) hM
  have h2 : S M (B L1 L2) (fun u => u.1.2) = ((L2.prod L2).pts.length : Int) * S M (L1.prod L1) (fun q => q.2) :=
    S_prod_fst M (L1.prod L1) (L2.prod L2) (fun q => q.2) hM
  have h1 : S M (B L1 L2) (fun u => u.2.1) = ((L1.prod L1).pts.length : Int) * S M (L2.prod L2) (fun q => q.1) :=
    S_prod_snd M (L1.prod L1) (L2.prod L2) (fun q => q.1) hM
  have h3 : S M (B L1 L2) (fun u => u.2.2) = ((L1.prod L1).pts.length : Int) * S M (L2.prod L2) (fun q => q.2) :=
    S_prod_snd M (L1.prod L1) (L2.prod L2) (fun q => q.2) hM
  have hp1 : S M (L1.prod L1) (fun q => q.1) + S M (L1.prod L1) (fun q => q.2) ≤ S M (L1.prod L1) (fun q => (q.1, q.2)) :=
    (S_prod_pair_band M L1 L1 (fun x => x) (fun x => x) hM).1
  have hp2 : S M (L2.prod L2) (fun q => q.1) + S M (L2.prod L2) (fun q => q.2) ≤ S M (L2.prod L2) (fun q => (q.1, q.2)) :=
    (S_prod_pair_band M L2 L2 (fun x => x) (fun x => x) hM).1
  have hP1 : S M (B L1 L2) (fun u => (u.1.1, u.1.2)) =
      ((L2.prod L2).pts.length : Int) * S M (L1.prod L1) (fun q => (q.1, q.2)) :=
    S_prod_fst M (L1.prod L1) (L2.prod L2) (fun q => (q.1, q.2)) hM
  have hP2 : S M (B L1 L2) (fun u => (u.2.1, u.2.2)) =
      ((L1.prod L1).pts.length : Int) * S M (L2.prod L2) (fun q => (q.1, q.2)) :=
    S_prod_snd M (L1.prod L1) (L2.prod L2) (fun q => (q.1, q.2)) hM
  have hout : S M (B L1 L2) (fun u => (u.1.1, u.1.2)) + S M (B L1 L2) (fun u => (u.2.1, u.2.2)) ≤
      S M (B L1 L2) (fun u => ((u.1.1, u.1.2), (u.2.1, u.2.2))) :=
    (S_prod_pair_band M (L1.prod L1) (L2.prod L2) (fun q => (q.1, q.2)) (fun q => (q.1, q.2)) hM).1
  have k1 := Int.mul_le_mul_of_nonneg_left hp1 (Int.natCast_nonneg ((L2.prod L2).pts.length))
  have k2 := Int.mul_le_mul_of_nonneg_left hp2 (Int.natCast_nonneg ((L1.prod L1).pts.length))
  rw [Int.mul_add] at k1 k2
  rw [h0, h1, h2, h3]
  rw [hP1, hP2] at hout
  omega

theorem J_one (u w : Pt) : J 1 u = J 1 w := by
  refine (joint_eq_iff xs4 1 u w 16).mpr (fun i hi hb => ?_)
  have : i = 0 := by
    have key : ∀ i, i < 16 → Nat.testBit 1 i = true → i = 0 := by decide
    exact key i hi hb
  subst this
  rw [xs4_zero, xs4_zero]

theorem entVec_one (L : Law Pt) (M : Nat) (hM : 0 < M) : entVec L xs4 16 M 1 = 0 := by
  have e : entVec L xs4 16 M 1 = S M L (fun _ => (0 : Nat)) :=
    S_eq_of_iff M L _ _ (fun a b _ _ => ⟨fun _ => rfl, fun _ => J_one b a⟩)
  rw [e]
  exact S_const_eq_zero M L 0 hM

def mk (tab : List Nat) (i : Nat) : Nat := tab.getD i 0

def hv (tab : List Nat) (L : Law Pt) (M : Nat) (i : Nat) : Int := entVec L xs4 16 M (mk tab i)

inductive PR where
  | sub (i j k l : Nat)
  | nonneg (i : Nat)
  | zero (i : Nat)
  | fi (a b c d e : Nat)
  | sw02 (i j : Nat)
  | sw13 (i j : Nat)

def PR.row : PR → LinRow
  | .sub i j k l => [⟨k, 1⟩, ⟨l, 1⟩, ⟨i, -1⟩, ⟨j, -1⟩]
  | .nonneg i => [⟨i, -1⟩]
  | .zero i => [⟨i, 1⟩]
  | .fi a b c d e => [⟨a, 1⟩, ⟨b, 1⟩, ⟨c, 1⟩, ⟨d, 1⟩, ⟨e, -1⟩]
  | .sw02 i j => [⟨i, 1⟩, ⟨j, -1⟩]
  | .sw13 i j => [⟨i, 1⟩, ⟨j, -1⟩]

def PR.ok (tab : List Nat) : PR → Bool
  | .sub i j k l => fdEq (mk tab i ||| mk tab j) (mk tab k) && fdEq (mk tab i &&& mk tab j) (mk tab l)
  | .nonneg _ => true
  | .zero i => mk tab i == 1
  | .fi a b c d e => (mk tab a == 3) && (mk tab b == 5) && (mk tab c == 17) && (mk tab d == 257) && (mk tab e == 65535)
  | .sw02 i j => swRel p02 (mk tab i) (mk tab j)
  | .sw13 i j => swRel p13 (mk tab i) (mk tab j)

theorem p02_inv : ∀ i, i < 16 → p02 i < 16 ∧ p02 (p02 i) = i := fun i hi => ⟨(p02_bits i hi).1, (p02_bits i hi).2.1⟩
theorem p13_inv : ∀ i, i < 16 → p13 i < 16 ∧ p13 (p13 i) = i := fun i hi => ⟨(p13_bits i hi).1, (p13_bits i hi).2.1⟩

theorem pr_band (tab : List Nat) (L1 L2 : Law Nat) (r : PR) (hr : r.ok tab = true) (M : Nat) (hM : 0 < M) :
    evalRow r.row (hv tab (B L1 L2) M) ≤ ((2 : Nat) : Int) * ((B L1 L2).pts.length : Int) := by
  have hW : 0 ≤ ((B L1 L2).pts.length : Int) := Int.natCast_nonneg _
  cases r with
  | sub i j k l =>
    simp only [PR.ok, Bool.and_eq_true] at hr
    have hb := elem_band (.submod (mk tab i) (mk tab j)) (B L1 L2) xs4 16 M hM
    have hk : hv tab (B L1 L2) M k = entVec (B L1 L2) xs4 16 M (mk tab i ||| mk tab j) := (S_fdEq M _ _ _ hr.1).symm
    have hl : hv tab (B L1 L2) M l = entVec (B L1 L2) xs4 16 M (mk tab i &&& mk tab j) := (S_fdEq M _ _ _ hr.2).symm
    show 1 * hv tab (B L1 L2) M k + (1 * hv tab (B L1 L2) M l + (-1 * hv tab (B L1 L2) M i +
      (-1 * hv tab (B L1 L2) M j + 0))) ≤ _
    rw [hk, hl]
    exact hb
  | nonneg i =>
    exact elem_band (.nonneg (mk tab i)) (B L1 L2) xs4 16 M hM
  | zero i =>
    simp only [PR.ok, beq_iff_eq] at hr
    show 1 * entVec (B L1 L2) xs4 16 M (mk tab i) + 0 ≤ _
    rw [hr, entVec_one _ M hM]
    omega
  | fi a b c d e =>
    simp only [PR.ok, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hr
    have h := fi_band L1 L2 M hM
    show 1 * entVec (B L1 L2) xs4 16 M (mk tab a) + (1 * entVec (B L1 L2) xs4 16 M (mk tab b) +
      (1 * entVec (B L1 L2) xs4 16 M (mk tab c) + (1 * entVec (B L1 L2) xs4 16 M (mk tab d) +
      (-1 * entVec (B L1 L2) xs4 16 M (mk tab e) + 0)))) ≤ _
    rw [ha, hb, hc, hd, he]
    omega
  | sw02 i j =>
    simp only [PR.ok] at hr
    have h := entVec_sw M (B L1 L2) s02 (pres_swapL L1 (L2.prod L2)) p02 xs4_s02 p02_inv _ _ hr
    show 1 * entVec (B L1 L2) xs4 16 M (mk tab i) + (-1 * entVec (B L1 L2) xs4 16 M (mk tab j) + 0) ≤ _
    rw [h]
    omega
  | sw13 i j =>
    simp only [PR.ok] at hr
    have h := entVec_sw M (B L1 L2) s13 (pres_swapR (L1.prod L1) L2) p13 xs4_s13 p13_inv _ _ hr
    show 1 * entVec (B L1 L2) xs4 16 M (mk tab i) + (-1 * entVec (B L1 L2) xs4 16 M (mk tab j) + 0) ≤ _
    rw [h]
    omega

def prRows (cert : List (Nat × PR)) : List SlackedUbRow := cert.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩)

def allOk (tab : List Nat) : List (Nat × PR) → Bool
  | [] => true
  | p :: rest => p.2.ok tab && allOk tab rest

theorem allOk_mem (tab : List Nat) : ∀ cert : List (Nat × PR), allOk tab cert = true → ∀ p, p ∈ cert → p.2.ok tab = true := by
  intro cert
  induction cert with
  | nil => intro _ p hp; cases hp
  | cons q rest ih =>
    intro h p hp
    simp only [allOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with e | e
    · rw [e]; exact h.1
    · exact ih h.2 p e

theorem pd_compiler (tab : List Nat) (target : LinRow) (cert : List (Nat × PR))
    (hok : allOk tab cert = true) (hcert : verifySlackedFarkas target (prRows cert) [] = true)
    (L1 L2 : Law Nat) :
    LimNonpos (fun M => evalRow target (hv tab (B L1 L2) M)) (B L1 L2).pts.length :=
  farkas_limit_compiler target (prRows cert) [] (fun M => hv tab (B L1 L2) M) _ hcert
    (fun r hr => by
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      exact limNonpos_of_band _ 2 _ (fun M hM => pr_band tab L1 L2 p.2 (allOk_mem tab cert hok p hp) M hM))
    (fun r hr => by cases hr)

def pdTab : List Nat := [1, 3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 4097, 8193, 16385, 32769, 15, 51, 195, 771, 3075, 12291, 49155, 85, 165, 1285, 2565, 20485, 40965, 153, 105, 2313, 1545, 36873, 24585, 4369, 8721, 17425, 34833, 8481, 4641, 33825, 18465, 16705, 33345, 5185, 10305, 33153, 17025, 9345, 6273, 255, 3855, 61455, 13107, 52275, 50115, 15555, 21845, 43605, 42405, 23205, 39321, 26265, 26985, 38505, 65535]

def pdTarget : LinRow := [⟨0, 2358⟩, ⟨1, 4256⟩, ⟨2, 4363⟩, ⟨3, -9088⟩, ⟨4, 224⟩, ⟨5, 1440⟩, ⟨6, 72⟩, ⟨8, 117⟩, ⟨9, -1640⟩, ⟨10, 1440⟩, ⟨17, -2240⟩, ⟨25, -2240⟩, ⟨33, 2736⟩, ⟨41, -1440⟩, ⟨44, 2592⟩]

def pdCert : List (Nat × PR) := [(2240, .fi 1 2 4 8 66), (3770, .nonneg 0), (2736, .sub 3 12 33 0), (2592, .sub 6 9 44 0), (800, .sub 17 25 66 0), (1440, .sub 17 60 66 5), (1440, .sub 25 41 60 10), (2016, .sw02 1 4), (2664, .sw02 6 3), (2736, .sw02 12 9), (2123, .sw13 2 8), (3688, .sw13 9 3)]

theorem pd_ok : allOk pdTab pdCert = true := by decide

theorem pd_cert : verifySlackedFarkas pdTarget (prRows pdCert) [] = true := by decide

theorem pair_decrement_entropy_core (L1 L2 : Law Nat) :
    LimNonpos (fun M => evalRow pdTarget (hv pdTab (B L1 L2) M)) (B L1 L2).pts.length :=
  pd_compiler pdTab pdTarget pdCert pd_ok pd_cert L1 L2

end PairDecrementCoreW11
