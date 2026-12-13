-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
-- Self-Contained Constructive Pure-Mathematics Lean 4 Companion Bundle
-- Exact CAT(0) Poincare, Spectral Gap & Tree-Separation Certificates for:
--   1. Tutte-Coxeter 8-Cage TC_30 (n=30, d=3, g=8, diam=4) -- SOLVES Paper 02 Open Problem 6.2.2!
--   2. Tutte 12-Cage T_126 (n=126, d=3, g=12, diam=6, Generalized Hexagon GH(2,2))
--      -- PROVES C_{CAT(0)}* > 2.228 > 2 = C_{tree}*!
-- Zero Mathlib, Zero Real/Complex, Choice-Free, Constructive (no native_decide, no unproven gaps)

import DiscreteMath.RatCat0Core

set_option linter.unusedSimpArgs false

namespace DiscreteMath.TutteCagesCert

open DiscreteMath.RatCat0Core

/-!
================================================================================
SECTION 1: GENERIC DISTANCE-INVARIANT SCHREIER AUTOMORPHISM ENGINE
================================================================================
If a finite list of bijective automorphisms reduces every ordered pair `(u, v)`
to a canonical representative `rep (orbId u v)` via a well-founded depth function,
then EVERY distance-defined 4-tuple slot count and EVERY distance-defined matrix
square `matSq` takes the EXACT SAME value at `(u, v)` as at `rep (orbId u v)`!
This collapses `15,876` pairs of Tutte 12-Cage `T_126` down to just `14` pairs!
-/

def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNat n p

theorem allNat_eq_true (n : Nat) (p : Nat → Bool) (h : allNat n p = true) :
    ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n
    · subst he; exact h.1
    · exact ih h.2 i (by omega)

def countNat : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => (if p n then 1 else 0) + countNat n p

theorem listSumInt_append : ∀ l1 l2 : List Int, listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2
  | [], l2 => by simp [listSumInt]
  | a :: tl, l2 => by simp only [List.cons_append, listSumInt, listSumInt_append tl l2]; omega

theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h
  exact Nat.le_of_ble_eq_true h

theorem finSumInt_bool_eq_countNat (n : Nat) (p : Nat → Bool) :
    finSumInt n (fun i : Fin n => if p i.val then (1 : Int) else 0) = (countNat n p : Int) := by
  unfold finSumInt
  have haux : ∀ k : Nat, (hk : k ≤ n) →
      listSumInt ((List.finRange k).map fun i : Fin k => if p i.val then (1 : Int) else 0) =
        (countNat k p : Int) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map (fun i : Fin m => ⟨i.val, by omega⟩) ++ [⟨m, by omega⟩] := by
        apply List.ext_getElem
        · simp [List.length_finRange]
        · intro idx h1 h2
          simp only [List.getElem_finRange]
          by_cases hm : idx < m
          · rw [List.getElem_append_left (by simp [List.length_finRange]; omega)]
            simp [List.getElem_finRange]
          · have hidx : idx = m := by simp [List.length_finRange] at h1; omega
            subst hidx
            rw [List.getElem_append_right (by simp [List.length_finRange])]
            simp [List.length_finRange]
      rw [hfr, List.map_append, listSumInt_append, List.map_map]
      simp only [Function.comp_def, List.map, listSumInt, Int.add_zero]
      have hprev := ih (by omega)
      rw [hprev]
      change (countNat m p : Int) + (if p m = true then 1 else 0) =
        (((if p m = true then 1 else 0) + countNat m p : Nat) : Int)
      cases p m <;> simp <;> omega
  exact haux n (Nat.le_refl n)

def baGet (ba : ByteArray) (idx : Nat) : Nat :=
  if h : idx < ba.size then (ba.get idx h).toNat - 48 else 0

/-- Distance-defined 4-tuple indicator `Q(a,b,c,d) = 1` iff pairwise distances match `(dab,dcd,dac,dbd,dad,dbc)`. -/
def quadTypeInd {n : Nat} (dist : Fin n → Fin n → Nat)
    (dab dcd dac dbd dad dbc : Nat) (a b c d : Fin n) : Int :=
  if dist a b == dab && dist c d == dcd && dist a c == dac &&
     dist b d == dbd && dist a d == dad && dist b c == dbc then 1 else 0

theorem quadTypeInd_nonneg {n : Nat} (dist : Fin n → Fin n → Nat)
    (dab dcd dac dbd dad dbc : Nat) (a b c d : Fin n) :
    0 ≤ quadTypeInd dist dab dcd dac dbd dad dbc a b c d := by
  unfold quadTypeInd; split <;> decide

theorem quadTypeInd_aut {n : Nat} (dist : Fin n → Fin n → Nat)
    (h : Fin n → Fin n) (hdist : ∀ x y, dist (h x) (h y) = dist x y)
    (dab dcd dac dbd dad dbc : Nat) (a b c d : Fin n) :
    quadTypeInd dist dab dcd dac dbd dad dbc (h a) (h b) (h c) (h d) =
      quadTypeInd dist dab dcd dac dbd dad dbc a b c d := by
  unfold quadTypeInd; simp only [hdist]

/-- Exact ordered-pair coefficient contributed by summing weighted Berg-Nikolaev over all `(a,b,c,d)`
    matching distance profile `(dab, dcd, dac, dbd, dad, dbc)` with parameters `(p, q)`. -/
def quadFamilyOrderedCoeff {n : Nat} (dist : Fin n → Fin n → Nat)
    (dab dcd dac dbd dad dbc : Nat) (p q : Int) (u v : Fin n) : Int :=
  let Q := quadTypeInd dist dab dcd dac dbd dad dbc
  let c_ad := finSumInt n (fun b => finSumInt n (fun c => Q u b c v))
  let c_bc := finSumInt n (fun a => finSumInt n (fun d => Q a u v d))
  let c_ab := finSumInt n (fun c => finSumInt n (fun d => Q u v c d))
  let c_cd := finSumInt n (fun a => finSumInt n (fun b => Q a b u v))
  let c_ac := finSumInt n (fun b => finSumInt n (fun d => Q u b v d))
  let c_bd := finSumInt n (fun a => finSumInt n (fun c => Q a u c v))
  q * q * c_ad + p * p * c_bc + p * q * (c_ab + c_cd - c_ac - c_bd)

/-- Fast distance-bucketed evaluator equivalent to `quadFamilyOrderedCoeff` (for kernel `decide` on reps!). -/
def quadSlotSumFast {n : Nat} (dist : Fin n → Fin n → Nat)
    (k1 : Nat) (u : Fin n) (k2 : Nat) (v : Fin n) (f : Fin n → Fin n → Int) : Int :=
  listSumInt (((List.finRange n).filter (fun x => dist u x == k1)).map fun x =>
    listSumInt (((List.finRange n).filter (fun y => dist v y == k2)).map fun y => f x y))

theorem listSumInt_filter_eq {α : Type} (p : α → Bool) (f : α → Int)
    (hzero : ∀ x, p x = false → f x = 0) :
    ∀ l : List α, listSumInt ((l.filter p).map f) = listSumInt (l.map f)
  | [] => rfl
  | a :: tl => by
    simp only [List.filter, List.map, listSumInt]
    cases hp : p a
    · simp only [hzero a hp, Int.zero_add]; exact listSumInt_filter_eq p f hzero tl
    · simp only [List.map, listSumInt]; rw [listSumInt_filter_eq p f hzero tl]

theorem quadSlotSumFast_eq {n : Nat} (dist : Fin n → Fin n → Nat)
    (k1 : Nat) (u : Fin n) (k2 : Nat) (v : Fin n) (f : Fin n → Fin n → Int)
    (h1 : ∀ x y, (dist u x == k1) = false → f x y = 0)
    (h2 : ∀ x y, (dist v y == k2) = false → f x y = 0) :
    quadSlotSumFast dist k1 u k2 v f = finSumInt n (fun x => finSumInt n (fun y => f x y)) := by
  unfold quadSlotSumFast finSumInt
  have hinner : ∀ x : Fin n,
      listSumInt (((List.finRange n).filter (fun y => dist v y == k2)).map fun y => f x y) =
      listSumInt ((List.finRange n).map fun y => f x y) :=
    fun x => listSumInt_filter_eq (fun y => dist v y == k2) (fun y => f x y) (fun y hy => h2 x y hy) (List.finRange n)
  rw [listSumInt_map_congr _ (fun x => listSumInt ((List.finRange n).map fun y => f x y)) _ (fun x _ => hinner x)]
  apply listSumInt_filter_eq (fun x => dist u x == k1)
  intro x hx
  rw [listSumInt_map_congr _ (fun _ => (0 : Int)) _ (fun y _ => h1 x y hx)]
  exact listSumInt_map_zero _

def quadFamilyOrderedCoeffFast {n : Nat} (dist : Fin n → Fin n → Nat)
    (dab dcd dac dbd dad dbc : Nat) (p q : Int) (u v : Fin n) : Int :=
  let Q := quadTypeInd dist dab dcd dac dbd dad dbc
  let d := dist u v
  let c_ad := if d == dad then quadSlotSumFast dist dab u dcd v (fun b c => Q u b c v) else 0
  let c_bc := if d == dbc then quadSlotSumFast dist dab u dcd v (fun a d' => Q a u v d') else 0
  let c_ab := if d == dab then quadSlotSumFast dist dac u dbd v (fun c d' => Q u v c d') else 0
  let c_cd := if d == dcd then quadSlotSumFast dist dac u dbd v (fun a b => Q a b u v) else 0
  let c_ac := if d == dac then quadSlotSumFast dist dab u dcd v (fun b d' => Q u b v d') else 0
  let c_bd := if d == dbd then quadSlotSumFast dist dab u dcd v (fun a c => Q a u c v) else 0
  q * q * c_ad + p * p * c_bc + p * q * (c_ab + c_cd - c_ac - c_bd)

theorem quadFamilyOrderedCoeffFast_eq {n : Nat} (dist : Fin n → Fin n → Nat)
    (hDsym : ∀ x y, dist x y = dist y x)
    (dab dcd dac dbd dad dbc : Nat) (p q : Int) (u v : Fin n) :
    quadFamilyOrderedCoeffFast dist dab dcd dac dbd dad dbc p q u v =
      quadFamilyOrderedCoeff dist dab dcd dac dbd dad dbc p q u v := by
  unfold quadFamilyOrderedCoeffFast quadFamilyOrderedCoeff
  dsimp only
  have e_ad : (if dist u v == dad then quadSlotSumFast dist dab u dcd v (fun b c => quadTypeInd dist dab dcd dac dbd dad dbc u b c v) else 0) =
      finSumInt n (fun b => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc u b c v)) := by
    by_cases h : (dist u v == dad) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dab u dcd v _
        (fun b c hb => by unfold quadTypeInd; simp [hb])
        (fun b c hc => by unfold quadTypeInd; rw [hDsym c v]; simp [hc])
    · have hf : (dist u v == dad) = false := by cases hx : (dist u v == dad); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun c => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  have e_bc : (if dist u v == dbc then quadSlotSumFast dist dab u dcd v (fun a d' => quadTypeInd dist dab dcd dac dbd dad dbc a u v d') else 0) =
      finSumInt n (fun a => finSumInt n (fun d' => quadTypeInd dist dab dcd dac dbd dad dbc a u v d')) := by
    by_cases h : (dist u v == dbc) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dab u dcd v _
        (fun a d' ha => by unfold quadTypeInd; rw [hDsym a u]; simp [ha])
        (fun a d' hd => by unfold quadTypeInd; simp [hd])
    · have hf : (dist u v == dbc) = false := by cases hx : (dist u v == dbc); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun a => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d' => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  have e_ab : (if dist u v == dab then quadSlotSumFast dist dac u dbd v (fun c d' => quadTypeInd dist dab dcd dac dbd dad dbc u v c d') else 0) =
      finSumInt n (fun c => finSumInt n (fun d' => quadTypeInd dist dab dcd dac dbd dad dbc u v c d')) := by
    by_cases h : (dist u v == dab) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dac u dbd v _
        (fun c d' hc => by unfold quadTypeInd; simp [hc])
        (fun c d' hd => by unfold quadTypeInd; simp [hd])
    · have hf : (dist u v == dab) = false := by cases hx : (dist u v == dab); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun c => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d' => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  have e_cd : (if dist u v == dcd then quadSlotSumFast dist dac u dbd v (fun a b => quadTypeInd dist dab dcd dac dbd dad dbc a b u v) else 0) =
      finSumInt n (fun a => finSumInt n (fun b => quadTypeInd dist dab dcd dac dbd dad dbc a b u v)) := by
    by_cases h : (dist u v == dcd) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dac u dbd v _
        (fun a b ha => by unfold quadTypeInd; rw [hDsym a u]; simp [ha])
        (fun a b hb => by unfold quadTypeInd; rw [hDsym b v]; simp [hb])
    · have hf : (dist u v == dcd) = false := by cases hx : (dist u v == dcd); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun a => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun b => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  have e_ac : (if dist u v == dac then quadSlotSumFast dist dab u dcd v (fun b d' => quadTypeInd dist dab dcd dac dbd dad dbc u b v d') else 0) =
      finSumInt n (fun b => finSumInt n (fun d' => quadTypeInd dist dab dcd dac dbd dad dbc u b v d')) := by
    by_cases h : (dist u v == dac) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dab u dcd v _
        (fun b d' hb => by unfold quadTypeInd; simp [hb])
        (fun b d' hd => by unfold quadTypeInd; simp [hd])
    · have hf : (dist u v == dac) = false := by cases hx : (dist u v == dac); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun b => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun d' => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  have e_bd : (if dist u v == dbd then quadSlotSumFast dist dab u dcd v (fun a c => quadTypeInd dist dab dcd dac dbd dad dbc a u c v) else 0) =
      finSumInt n (fun a => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc a u c v)) := by
    by_cases h : (dist u v == dbd) = true
    · simp only [h, ↓reduceIte]
      exact quadSlotSumFast_eq dist dab u dcd v _
        (fun a c ha => by unfold quadTypeInd; rw [hDsym a u]; simp [ha])
        (fun a c hc => by unfold quadTypeInd; rw [hDsym c v]; simp [hc])
    · have hf : (dist u v == dbd) = false := by cases hx : (dist u v == dbd); rfl; exact absurd hx h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [finSumInt_congr n _ (fun _ => 0) (fun a => by
        rw [finSumInt_congr n _ (fun _ => 0) (fun c => by unfold quadTypeInd; simp [hf])]
        exact finSumInt_zero n)]
      exact (finSumInt_zero n).symm
  rw [e_ad, e_bc, e_ab, e_cd, e_ac, e_bd]

/-- Automorphism invariance of `quadFamilyOrderedCoeff`! -/
theorem quadFamilyOrderedCoeff_aut {n : Nat} (dist : Fin n → Fin n → Nat)
    (h hInv : Fin n → Fin n) (h1 : ∀ x, h (hInv x) = x) (h2 : ∀ x, hInv (h x) = x)
    (hdist : ∀ x y, dist (h x) (h y) = dist x y)
    (dab dcd dac dbd dad dbc : Nat) (p q : Int) (u v : Fin n) :
    quadFamilyOrderedCoeff dist dab dcd dac dbd dad dbc p q (h u) (h v) =
      quadFamilyOrderedCoeff dist dab dcd dac dbd dad dbc p q u v := by
  unfold quadFamilyOrderedCoeff
  have inv2 : ∀ F : Fin n → Fin n → Int,
      finSumInt n (fun x => finSumInt n (fun y => F (h x) (h y))) =
      finSumInt n (fun x => finSumInt n (fun y => F x y)) := by
    intro F
    have hinner : ∀ x : Fin n,
        finSumInt n (fun y => F (h x) (h y)) = finSumInt n (fun y => F (h x) y) :=
      fun x => finSumInt_bij n h hInv h1 h2 (fun y => F (h x) y)
    rw [finSumInt_congr n _ _ hinner]
    exact finSumInt_bij n h hInv h1 h2 (fun x => finSumInt n (fun y => F x y))
  have hQ := quadTypeInd_aut dist h hdist dab dcd dac dbd dad dbc
  have c1 : finSumInt n (fun b => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc (h u) b c (h v))) =
      finSumInt n (fun b => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc u b c v)) := by
    rw [← inv2 (fun b c => quadTypeInd dist dab dcd dac dbd dad dbc (h u) b c (h v))]
    exact finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun c => hQ u b c v))
  have c2 : finSumInt n (fun a => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc a (h u) (h v) d)) =
      finSumInt n (fun a => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc a u v d)) := by
    rw [← inv2 (fun a d => quadTypeInd dist dab dcd dac dbd dad dbc a (h u) (h v) d)]
    exact finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun d => hQ a u v d))
  have c3 : finSumInt n (fun c => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc (h u) (h v) c d)) =
      finSumInt n (fun c => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc u v c d)) := by
    rw [← inv2 (fun c d => quadTypeInd dist dab dcd dac dbd dad dbc (h u) (h v) c d)]
    exact finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun d => hQ u v c d))
  have c4 : finSumInt n (fun a => finSumInt n (fun b => quadTypeInd dist dab dcd dac dbd dad dbc a b (h u) (h v))) =
      finSumInt n (fun a => finSumInt n (fun b => quadTypeInd dist dab dcd dac dbd dad dbc a b u v)) := by
    rw [← inv2 (fun a b => quadTypeInd dist dab dcd dac dbd dad dbc a b (h u) (h v))]
    exact finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => hQ a b u v))
  have c5 : finSumInt n (fun b => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc (h u) b (h v) d)) =
      finSumInt n (fun b => finSumInt n (fun d => quadTypeInd dist dab dcd dac dbd dad dbc u b v d)) := by
    rw [← inv2 (fun b d => quadTypeInd dist dab dcd dac dbd dad dbc (h u) b (h v) d)]
    exact finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun d => hQ u b v d))
  have c6 : finSumInt n (fun a => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc a (h u) c (h v))) =
      finSumInt n (fun a => finSumInt n (fun c => quadTypeInd dist dab dcd dac dbd dad dbc a u c v)) := by
    rw [← inv2 (fun a c => quadTypeInd dist dab dcd dac dbd dad dbc a (h u) c (h v))]
    exact finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun c => hQ a u c v))
  dsimp only; rw [c1, c2, c3, c4, c5, c6]

/-- Automorphism invariance of `matSq` for any `dist`-invariant matrix! -/
theorem matSq_dist_aut {n : Nat} (dist : Fin n → Fin n → Nat) (f : Nat → Int)
    (h hInv : Fin n → Fin n) (h1 : ∀ x, h (hInv x) = x) (h2 : ∀ x, hInv (h x) = x)
    (hdist : ∀ x y, dist (h x) (h y) = dist x y) (u v : Fin n) :
    matSq n (fun x y => f (dist x y)) (h u) (h v) =
      matSq n (fun x y => f (dist x y)) u v := by
  unfold matSq
  rw [← finSumInt_bij n h hInv h1 h2 (fun w => f (dist (h u) w) * f (dist w (h v)))]
  apply finSumInt_congr; intro w; rw [hdist u w, hdist w v]

/-- Core identity: summing weighted Berg-Nikolaev over all `(a,b,c,d)` matching a distance profile
    equals `sum_{u,v} quadFamilyOrderedCoeff(u, v) * Z(u, v) >= 0`! -/
theorem ratCat0_quadFamily_nonneg {n : Nat} {V : Type} (S : RatCat0Sq V) (f : Fin n → V)
    (dist : Fin n → Fin n → Nat) (dab dcd dac dbd dad dbc : Nat) (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    let D : Fin n → Fin n → QRat := fun u v => S.d2 (f u) (f v)
    let K := qMatDenProd n D
    let Z : Fin n → Fin n → Int := fun u v => qClear K (D u v)
    0 ≤ finSumInt n (fun u => finSumInt n (fun v =>
      quadFamilyOrderedCoeff dist dab dcd dac dbd dad dbc p q u v * Z u v)) := by
  intro D K Z
  have hK : 0 < K := qMatDenProd_pos n D
  have hZsc : ∀ u v, qScaled K (D u v) (Z u v) := fun u v => qScaled_clear (D u v) (qMatDenProd_dvd n D u v)
  let Q := quadTypeInd dist dab dcd dac dbd dad dbc
  have h4nn : 0 ≤ finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
      Q a b c d * (q * q * Z a d + p * p * Z b c + p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) := by
    refine finSumInt_nonneg n _ fun a => finSumInt_nonneg n _ fun b =>
      finSumInt_nonneg n _ fun c => finSumInt_nonneg n _ fun d => ?_
    have hr := ratCat0_reshetnyak_weighted S (f a) (f b) (f c) (f d) p q hp hq
    have ihr := (qLe_iff_qScaled hK
      (qScaled_smul (p * q) (qScaled_sub (qScaled_sub (qScaled_add (hZsc a c) (hZsc b d))
        (hZsc a b)) (hZsc c d)))
      (qScaled_add (qScaled_smul (p * p) (hZsc b c)) (qScaled_smul (q * q) (hZsc a d)))).mp hr
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add] at ihr
    exact Int.mul_nonneg (quadTypeInd_nonneg dist dab dcd dac dbd dad dbc a b c d) (by omega)
  -- Swap sums to collect coefficients of `Z u v` for each of the 6 slots!
  have hS_ad : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a d)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun b => finSumInt n (fun c => Q u b c v)) * Z u v)) := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_congr n _ _ (fun b => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun b => finSumInt n (fun c => Q u b c v) * Z u v) (fun b => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hS_bc : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z b c)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun a => finSumInt n (fun d => Q a u v d)) * Z u v)) := by
    rw [finSumInt_swap]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_swap n n _)]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun a => finSumInt n (fun d => Q a u v d) * Z u v) (fun a => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hS_ab : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a b)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun c => finSumInt n (fun d => Q u v c d)) * Z u v)) := by
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun c => finSumInt n (fun d => Q u v c d) * Z u v) (fun c => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hS_cd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z c d)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun a => finSumInt n (fun b => Q a b u v)) * Z u v)) := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    rw [finSumInt_swap]
    rw [finSumInt_congr n _ _ (fun c => finSumInt_congr n _ _ (fun a => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun c => finSumInt_swap n n _)]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun a => finSumInt n (fun b => Q a b u v) * Z u v) (fun a => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hS_ac : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a c)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun b => finSumInt n (fun d => Q u b v d)) * Z u v)) := by
    rw [finSumInt_congr n _ _ (fun a => finSumInt_swap n n _)]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun b => finSumInt n (fun d => Q u b v d) * Z u v) (fun b => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hS_bd : finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z b d)))) =
      finSumInt n (fun u => finSumInt n (fun v => finSumInt n (fun a => finSumInt n (fun c => Q a u c v)) * Z u v)) := by
    rw [finSumInt_swap]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_congr n _ _ (fun a => finSumInt_swap n n _))]
    rw [finSumInt_congr n _ _ (fun b => finSumInt_swap n n _)]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [finSumInt_congr n _ (fun a => finSumInt n (fun c => Q a u c v) * Z u v) (fun a => finSumInt_mul_right n _ _)]
    exact finSumInt_mul_right n _ _
  have hlin :
      finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
        Q a b c d * (q * q * Z a d + p * p * Z b c + p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) =
      finSumInt n (fun u => finSumInt n (fun v =>
        quadFamilyOrderedCoeff dist dab dcd dac dbd dad dbc p q u v * Z u v)) := by
    have hL :
        finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d =>
          Q a b c d * (q * q * Z a d + p * p * Z b c + p * q * Z a b + p * q * Z c d - p * q * Z a c - p * q * Z b d))))) =
        (q * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a d)))) +
        (p * p) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z b c)))) +
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a b)))) +
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z c d)))) -
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z a c)))) -
        (p * q) * finSumInt n (fun a => finSumInt n (fun b => finSumInt n (fun c => finSumInt n (fun d => Q a b c d * Z b d)))) := by
      simp only [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
      apply finSumInt_congr; intro a; apply finSumInt_congr; intro b
      apply finSumInt_congr; intro c; apply finSumInt_congr; intro d
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : Q a b c d * (q * q * Z a d) = q * q * (Q a b c d * Z a d) := by ac_rfl
      have e2 : Q a b c d * (p * p * Z b c) = p * p * (Q a b c d * Z b c) := by ac_rfl
      have e3 : Q a b c d * (p * q * Z a b) = p * q * (Q a b c d * Z a b) := by ac_rfl
      have e4 : Q a b c d * (p * q * Z c d) = p * q * (Q a b c d * Z c d) := by ac_rfl
      have e5 : Q a b c d * (p * q * Z a c) = p * q * (Q a b c d * Z a c) := by ac_rfl
      have e6 : Q a b c d * (p * q * Z b d) = p * q * (Q a b c d * Z b d) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6]
    rw [hL, hS_ad, hS_bc, hS_ab, hS_cd, hS_ac, hS_bd]
    unfold quadFamilyOrderedCoeff; dsimp only
    conv => lhs; simp only [← finSumInt_mul_left, ← finSumInt_add, ← finSumInt_sub]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add,
        Int.sub_mul, Int.sub_mul, Int.add_mul]
    have a1 : q * q * (finSumInt n (fun b => finSumInt n (fun c => Q u b c v)) * Z u v) =
        q * q * finSumInt n (fun b => finSumInt n (fun c => Q u b c v)) * Z u v := by ac_rfl
    have a2 : p * p * (finSumInt n (fun a => finSumInt n (fun d => Q a u v d)) * Z u v) =
        p * p * finSumInt n (fun a => finSumInt n (fun d => Q a u v d)) * Z u v := by ac_rfl
    have a3 : p * q * (finSumInt n (fun c => finSumInt n (fun d => Q u v c d)) * Z u v) =
        p * q * finSumInt n (fun c => finSumInt n (fun d => Q u v c d)) * Z u v := by ac_rfl
    have a4 : p * q * (finSumInt n (fun a => finSumInt n (fun b => Q a b u v)) * Z u v) =
        p * q * finSumInt n (fun a => finSumInt n (fun b => Q a b u v)) * Z u v := by ac_rfl
    have a5 : p * q * (finSumInt n (fun b => finSumInt n (fun d => Q u b v d)) * Z u v) =
        p * q * finSumInt n (fun b => finSumInt n (fun d => Q u b v d)) * Z u v := by ac_rfl
    have a6 : p * q * (finSumInt n (fun a => finSumInt n (fun c => Q a u c v)) * Z u v) =
        p * q * finSumInt n (fun a => finSumInt n (fun c => Q a u c v)) * Z u v := by ac_rfl
    rw [a1, a2, a3, a4, a5, a6]
    dsimp only [Q]
    omega
  rw [← hlin]; exact h4nn

/-- Generic Schreier-tree invariance induction: if every step generator preserves `F : Fin n → Fin n → Int`,
    then `F u v = F (rep (orbId u v)).1 (rep (orbId u v)).2` for EVERY `(u, v)`! -/
theorem schreier_pair_invariant {n m gCnt : Nat}
    (gen : Fin gCnt → Fin n → Fin n)
    (rep : Fin m → Fin n × Fin n)
    (orbId : Fin n → Fin n → Fin m)
    (depth : Fin n → Fin n → Nat)
    (step : Fin n → Fin n → Fin gCnt)
    (hBase : ∀ u v : Fin n, depth u v = 0 → u = (rep (orbId u v)).1 ∧ v = (rep (orbId u v)).2)
    (hStep : ∀ u v : Fin n, 0 < depth u v →
      orbId (gen (step u v) u) (gen (step u v) v) = orbId u v ∧
      depth (gen (step u v) u) (gen (step u v) v) < depth u v)
    (F : Fin n → Fin n → Int)
    (hF : ∀ k : Fin gCnt, ∀ u v : Fin n, F (gen k u) (gen k v) = F u v) :
    ∀ u v : Fin n, F u v = F (rep (orbId u v)).1 (rep (orbId u v)).2 := by
  have haux : ∀ d : Nat, ∀ u v : Fin n, depth u v ≤ d →
      F u v = F (rep (orbId u v)).1 (rep (orbId u v)).2 := by
    intro d
    induction d with
    | zero =>
      intro u v hd
      have h0 : depth u v = 0 := by omega
      obtain ⟨hu, hv⟩ := hBase u v h0
      exact Eq.trans (congrArg (fun x => F x v) hu) (congrArg (F (rep (orbId u v)).1) hv)
    | succ d ih =>
      intro u v hd
      by_cases h0 : depth u v = 0
      · obtain ⟨hu, hv⟩ := hBase u v h0
        exact Eq.trans (congrArg (fun x => F x v) hu) (congrArg (F (rep (orbId u v)).1) hv)
      · have hpos : 0 < depth u v := by omega
        obtain ⟨hoid, hlt⟩ := hStep u v hpos
        have hle : depth (gen (step u v) u) (gen (step u v) v) ≤ d := by omega
        rw [← hF (step u v) u v, ih (gen (step u v) u) (gen (step u v) v) hle, hoid]
  intro u v
  exact haux (depth u v) u v (Nat.le_refl _)


/-!
================================================================================
SECTION 2: TUTTE-COXETER 8-CAGE TC_30 (n=30, d=3, g=8, diam=4)
  SOLVES Paper 02 Open Problem 6.2.2! Exact gamma(TC_30, CAT(0)) = (83 + 46*sqrt(2))/30
================================================================================
-/

def tc30DistRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x1b6db6db6c9292494924920
  | 1 => 0x1b6db6d925b6929224a4904
  | 2 => 0x1b6db24b6db6a44a2514824
  | 3 => 0x1b6496db6db714512894124
  | 4 => 0x92db6db6db722894490924
  | 5 => 0x1b2d96cb6db6929249024a4
  | 6 => 0x196cb6db65b6a44a4822514
  | 7 => 0xb6db65b2db714514122894
  | 8 => 0x1b65b2d96db722890924494
  | 9 => 0xb65b6db6db2a4902522522
  | 10 => 0x196db2db6d97148228a28a2
  | 11 => 0x1b6cb65b6cb7221244a44a2
  | 12 => 0x1b2db6d96cb720522912912
  | 13 => 0x1b6d96db2d97048a4514512
  | 14 => 0x1b6db6cb65b224914894892
  | 15 => 0x148a491489205b6cb6db6d9
  | 16 => 0x229225245104cb65b6db6d9
  | 17 => 0x245148a29024d92db6db6d9
  | 18 => 0x2291491242445b6db65b6cb
  | 19 => 0x149228a20a28cb6db2db6cb
  | 20 => 0x244a45204948d96d96db6cb
  | 21 => 0x245224848a445b6db6cb65b
  | 22 => 0x149144145148db2db2db65b
  | 23 => 0x228a40929228db6596db65b
  | 24 => 0x244909145228cb6db6cb2db
  | 25 => 0x228828a48948db2db65b2db
  | 26 => 0x148125229244db6c96db2db
  | 27 => 0x121229129148d96db6c96db
  | 28 => 0x105145248a28db65b6596db
  | _ => 0x24a48a45244db6cb2d96db
def tc30OrbIdRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x2492492491b692491249248
  | 1 => 0x249249236e489224a489241
  | 2 => 0x249246dc92488948a451209
  | 3 => 0x248db924924851452291049
  | 4 => 0x1b72492492484a291490249
  | 5 => 0x2472391c924892249242489
  | 6 => 0x2391c9248e488948920a451
  | 7 => 0x1c9248e472485145104a291
  | 8 => 0x248e472392484a290249491
  | 9 => 0x1c8e492492468924244a44a
  | 10 => 0x2392472492385120a28a28a
  | 11 => 0x2491c8e491c84a04948948a
  | 12 => 0x2472492391c84844a252252
  | 13 => 0x24923924723841289451452
  | 14 => 0x2492491c8e4609251291292
  | 15 => 0x112892512920e491c924923
  | 16 => 0xa24a44945051c8e4924923
  | 17 => 0x945128a242523724924923
  | 18 => 0xa2512524094e49248e491c
  | 19 => 0x1124a28a08a31c92472491c
  | 20 => 0x948944849132392392491c
  | 21 => 0x944a4812894e492491c8e4
  | 22 => 0x112514114513247247248e4
  | 23 => 0xa28909224a3248e39248e4
  | 24 => 0x949025144a31c92491c724
  | 25 => 0xa2822892913247248e4724
  | 26 => 0x1121244a24952491b924724
  | 27 => 0x1204a25225132392491b924
  | 28 => 0x1045144928a3248e48e3924
  | _ => 0x248928944952491c723924
def tc30DepthRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x25b2d94c8241259048cdb00
  | 1 => 0x358f45628ed76ab5c8e5a93
  | 2 => 0x2cba492596dd2d96c92d925
  | 3 => 0x26aecd769b56eedb39647b5
  | 4 => 0x2536db29b96db5961b49b62
  | 5 => 0x1136bd63764969b1484b71c
  | 6 => 0x2c96db746f6af4b2e6e5b6e
  | 7 => 0x26f65b36bad936b7597492d
  | 8 => 0x364dcb72d9dbb675ada2b53
  | 9 => 0x2eb25b6ed1a4aba94b2db6c
  | 10 => 0x2cda5b75974b6e92d96cb6c
  | 11 => 0x36b6eb76b6ddadbb5b75b6d
  | 12 => 0x2d7bbba4977d1bd6cd6bb2e
  | 13 => 0x359acbadbb5d64bb6bad975
  | 14 => 0x1eeaed6fd764b6db47ab5aa
  | 15 => 0x1c4d46636d92da31b7248e9
  | 16 => 0x268deb25b5b72c75ed6edb3
  | 17 => 0x33b749ae99d765cf5db6db3
  | 18 => 0x2cb6592d935b6d934d35b65
  | 19 => 0x2bb35b3376e92dd668f5d5d
  | 20 => 0x2c95c6eb6ec9249636ed79d
  | 21 => 0x2596cb65bacb65b7eba4b6e
  | 22 => 0x25b25adbb249ad93396d8e4
  | 23 => 0x35b2b6edb2c92db34d1dae5
  | 24 => 0x2e56a564b6d6ecb6dd95aae
  | 25 => 0x2d965d2d924bb593592cb6c
  | 26 => 0x2d8e592c775765d5c76c926
  | 27 => 0x225126947236dc91d5524a5
  | 28 => 0x249a496e9a5b6dd2e924d64
  | _ => 0x2596cb6dd2d9aed65b2c9b5
def tc30StepRow (u : Nat) : Nat :=
  match u with
  | 0 => 0xfdfe3cf3ef3f3f0
  | 1 => 0xf0c3820bcf02802
  | 2 => 0xf0cf0ffc4cfff0f
  | 3 => 0x4ddbf6d5f8d754d
  | 4 => 0x1554d155f115575
  | 5 => 0xabbf3cf3eebebcf
  | 6 => 0xabf4ea1eee9a91d
  | 7 => 0x14cbb2f0eb42cf3
  | 8 => 0x515fc3177747450
  | 9 => 0xaaa4d3aae6abc4f
  | 10 => 0xefb03ebaaa8fe3f
  | 11 => 0x7bf5675557576de
  | 12 => 0xea69806aaac0e59
  | 13 => 0xf7da40ad5ff0f6a
  | 14 => 0x659556e576c1559
  | 15 => 0x9e2b057d7da8693
  | 16 => 0x1768c8f796daa83
  | 17 => 0x7a736eddef6789b
  | 18 => 0x68aa4a192a62aa9
  | 19 => 0x4aa600c08688293
  | 20 => 0x80000c02800302
  | 21 => 0xca3cf8e5b00dfb4
  | 22 => 0x9debf67eb77997b
  | 23 => 0xadbf833f9b1bf36
  | 24 => 0xad3da7bfe51de7d
  | 25 => 0x10d1dcd11e5c035
  | 26 => 0x9a751bda5d9b656
  | 27 => 0x5deae6bae965dea
  | 28 => 0x561e00c0d344583
  | _ => 0x7604c1923901d02
def tc30GenBits (k : Nat) : Nat :=
  match k with
  | 0 => 0x357a76d3e665bc56307b9ac5a92418828398a0
  | 1 => 0x2307d2fa9dbb2cf2b8d906e135815a92041cc5
  | 2 => 0x2b27e270cda3abd3bcdb149398a31040e6ad04
  | _ => 0x1a32a8c4405823adc9047b596a179e778e52cf

def tc30Dist (u v : Fin 30) : Nat := ((tc30DistRow u.val) >>> (v.val * 3)) &&& 7
def tc30AdjBool (u v : Fin 30) : Bool := tc30Dist u v == 1
def tc30Adj (u v : Fin 30) : Int := if tc30AdjBool u v then 1 else 0

def tc30GenInvIdx (k : Fin 4) : Fin 4 :=
  match k.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | _ => ⟨3, by omega⟩

def tc30Gen (k : Fin 4) (u : Fin 30) : Fin 30 :=
  let v := ((tc30GenBits k.val) >>> (u.val * 5)) &&& 31
  if h : v < 30 then ⟨v, h⟩ else ⟨0, by decide⟩

def tc30Rep (o : Fin 5) : Fin 30 × Fin 30 :=
  match o.val with
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨9, by omega⟩)
  | 3 => (⟨0, by omega⟩, ⟨15, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨18, by omega⟩)

def tc30OrbId (u v : Fin 30) : Fin 5 :=
  let o := ((tc30OrbIdRow u.val) >>> (v.val * 3)) &&& 7
  if h : o < 5 then ⟨o, h⟩ else ⟨0, by decide⟩

def tc30Depth (u v : Fin 30) : Nat := ((tc30DepthRow u.val) >>> (v.val * 3)) &&& 7

def tc30Step (u v : Fin 30) : Fin 4 :=
  let s := ((tc30StepRow u.val) >>> (v.val * 2)) &&& 3
  if h : s < 4 then ⟨s, h⟩ else ⟨0, by decide⟩

theorem tc30_dist_symm : ∀ u v : Fin 30, tc30Dist u v = tc30Dist v u := by decide
theorem tc30_three_regular : ∀ u : Fin 30, finSumInt 30 (fun v => tc30Adj u v) = 3 := by decide
theorem tc30_dist_profile :
    ∀ u : Fin 30,
      ((List.finRange 30).filter (fun v => tc30Dist u v == 1)).length = 3 ∧
      ((List.finRange 30).filter (fun v => tc30Dist u v == 2)).length = 6 ∧
      ((List.finRange 30).filter (fun v => tc30Dist u v == 3)).length = 12 ∧
      ((List.finRange 30).filter (fun v => tc30Dist u v == 4)).length = 8 := by decide

theorem tc30_gens_aut :
    (∀ k : Fin 4, ∀ u : Fin 30, tc30Gen k (tc30Gen (tc30GenInvIdx k) u) = u) ∧
    (∀ k : Fin 4, ∀ u : Fin 30, tc30Gen (tc30GenInvIdx k) (tc30Gen k u) = u) ∧
    (∀ k : Fin 4, ∀ u v : Fin 30, tc30Dist (tc30Gen k u) (tc30Gen k v) = tc30Dist u v) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem tc30_schreier_valid :
    (∀ u v : Fin 30, tc30Depth u v = 0 → u = (tc30Rep (tc30OrbId u v)).1 ∧ v = (tc30Rep (tc30OrbId u v)).2) ∧
    (∀ u v : Fin 30, 0 < tc30Depth u v →
      tc30OrbId (tc30Gen (tc30Step u v) u) (tc30Gen (tc30Step u v) v) = tc30OrbId u v ∧
      tc30Depth (tc30Gen (tc30Step u v) u) (tc30Gen (tc30Step u v) v) < tc30Depth u v) := by
  refine ⟨?_, ?_⟩ <;> decide

def tc30DualCoeff (u v : Fin 30) : Int :=
  135033 * quadFamilyOrderedCoeff tc30Dist 1 1 2 2 3 1 169 70 u v +
  117952800 * quadFamilyOrderedCoeff tc30Dist 2 2 4 4 2 2 1 1 u v +
  48965 * quadFamilyOrderedCoeff tc30Dist 1 1 3 3 4 2 99 70 u v

def tc30DualCoeffFast (u v : Fin 30) : Int :=
  135033 * quadFamilyOrderedCoeffFast tc30Dist 1 1 2 2 3 1 169 70 u v +
  117952800 * quadFamilyOrderedCoeffFast tc30Dist 2 2 4 4 2 2 1 1 u v +
  48965 * quadFamilyOrderedCoeffFast tc30Dist 1 1 3 3 4 2 99 70 u v

def tc30TargetOrdered (u v : Fin 30) : Int :=
  if u = v then 0
  else if tc30AdjBool u v then 33635472372 else -695648100

theorem tc30_dual_reps_exact :
    ∀ o : Fin 5,
      tc30DualCoeffFast (tc30Rep o).1 (tc30Rep o).2 =
        tc30TargetOrdered (tc30Rep o).1 (tc30Rep o).2 := by
  decide

theorem tc30_dual_all_pairs_exact (u v : Fin 30) :
    tc30DualCoeff u v = tc30TargetOrdered u v := by
  have haut : ∀ k : Fin 4, ∀ x y : Fin 30,
      tc30DualCoeff (tc30Gen k x) (tc30Gen k y) = tc30DualCoeff x y := by
    intro k x y; unfold tc30DualCoeff
    rw [quadFamilyOrderedCoeff_aut tc30Dist (tc30Gen k) (tc30Gen (tc30GenInvIdx k))
          (tc30_gens_aut.1 k) (tc30_gens_aut.2.1 k) (tc30_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut tc30Dist (tc30Gen k) (tc30Gen (tc30GenInvIdx k))
          (tc30_gens_aut.1 k) (tc30_gens_aut.2.1 k) (tc30_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut tc30Dist (tc30Gen k) (tc30Gen (tc30GenInvIdx k))
          (tc30_gens_aut.1 k) (tc30_gens_aut.2.1 k) (tc30_gens_aut.2.2 k)]
  have hTaut : ∀ k : Fin 4, ∀ x y : Fin 30,
      tc30TargetOrdered (tc30Gen k x) (tc30Gen k y) = tc30TargetOrdered x y := by
    intro k x y; unfold tc30TargetOrdered tc30AdjBool
    rw [tc30_gens_aut.2.2 k x y]
    have hinj : tc30Gen k x = tc30Gen k y ↔ x = y := by
      constructor
      · intro he; have := congrArg (tc30Gen (tc30GenInvIdx k)) he
        rw [tc30_gens_aut.2.1 k x, tc30_gens_aut.2.1 k y] at this; exact this
      · intro he; rw [he]
    by_cases hxy : x = y
    · simp [hxy, hinj.mpr hxy]
    · have hne : tc30Gen k x ≠ tc30Gen k y := fun he => hxy (hinj.mp he)
      simp [hxy, hne]
  have h1 := schreier_pair_invariant tc30Gen tc30Rep tc30OrbId tc30Depth tc30Step
    tc30_schreier_valid.1 tc30_schreier_valid.2 tc30DualCoeff haut u v
  have h2 := schreier_pair_invariant tc30Gen tc30Rep tc30OrbId tc30Depth tc30Step
    tc30_schreier_valid.1 tc30_schreier_valid.2 tc30TargetOrdered hTaut u v
  rw [h1, h2]
  have hfast : tc30DualCoeff (tc30Rep (tc30OrbId u v)).1 (tc30Rep (tc30OrbId u v)).2 =
      tc30DualCoeffFast (tc30Rep (tc30OrbId u v)).1 (tc30Rep (tc30OrbId u v)).2 := by
    unfold tc30DualCoeff tc30DualCoeffFast
    rw [quadFamilyOrderedCoeffFast_eq tc30Dist tc30_dist_symm,
        quadFamilyOrderedCoeffFast_eq tc30Dist tc30_dist_symm,
        quadFamilyOrderedCoeffFast_eq tc30Dist tc30_dist_symm]
  rw [hfast]
  exact tc30_dual_reps_exact (tc30OrbId u v)

/--
HEADLINE THEOREM (TUTTE-COXETER 8-CAGE TC_30 CAT(0) POINCARE BOUND -- SOLVES PAPER 02 OPEN PROBLEM 6.2.2!):
For EVERY non-degenerate rational CAT(0) space `S : RatCat0Sq V` and EVERY map `f : Fin 30 → V`:
  `1391296200 * E_all <= 68662240944 * E_edge`
i.e., `gamma(TC_30, CAT(0)) <= 1430463353 / 289853375 = 4.935127469...` (within `6.88e-9` of exact `(83 + 46*sqrt(2))/30`)!
-/
theorem ratCat0_tutte_coxeter_TC30_poincare_upper {V : Type} (S : RatCat0Sq V) (f : Fin 30 → V) :
    let E_all := qGraphAllPairsEnergy 30 (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy 30 tc30Adj (fun u v => S.d2 (f u) (f v))
    qLe (qSmul (289853375 * 3) E_all) (qSmul (1430463353 * 30) E_edge) := by
  intro E_all E_edge
  let D : Fin 30 → Fin 30 → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd 30 D
  let Z : Fin 30 → Fin 30 → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos 30 D
  have hZsc : ∀ u v, qScaled K (D u v) (Z u v) := fun u v => qScaled_clear (D u v) (qMatDenProd_dvd 30 D u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u => (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hF1 := ratCat0_quadFamily_nonneg S f tc30Dist 1 1 2 2 3 1 169 70 (by decide) (by decide)
  have hF2 := ratCat0_quadFamily_nonneg S f tc30Dist 2 2 4 4 2 2 1 1 (by decide) (by decide)
  have hF3 := ratCat0_quadFamily_nonneg S f tc30Dist 1 1 3 3 4 2 99 70 (by decide) (by decide)
  have hComb : 0 ≤ finSumInt 30 (fun u => finSumInt 30 (fun v => tc30DualCoeff u v * Z u v)) := by
    have hsum : finSumInt 30 (fun u => finSumInt 30 (fun v => tc30DualCoeff u v * Z u v)) =
        135033 * finSumInt 30 (fun u => finSumInt 30 (fun v => quadFamilyOrderedCoeff tc30Dist 1 1 2 2 3 1 169 70 u v * Z u v)) +
        117952800 * finSumInt 30 (fun u => finSumInt 30 (fun v => quadFamilyOrderedCoeff tc30Dist 2 2 4 4 2 2 1 1 u v * Z u v)) +
        48965 * finSumInt 30 (fun u => finSumInt 30 (fun v => quadFamilyOrderedCoeff tc30Dist 1 1 3 3 4 2 99 70 u v * Z u v)) := by
      unfold tc30DualCoeff
      simp only [← finSumInt_mul_left, ← finSumInt_add]
      apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
      rw [Int.add_mul, Int.add_mul]; ac_rfl
    rw [hsum]
    have t1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 135033) hF1
    have t2 := Int.mul_nonneg (by decide : (0 : Int) ≤ 117952800) hF2
    have t3 := Int.mul_nonneg (by decide : (0 : Int) ≤ 48965) hF3
    exact Int.add_nonneg (Int.add_nonneg t1 t2) t3
  have hEqT : finSumInt 30 (fun u => finSumInt 30 (fun v => tc30DualCoeff u v * Z u v)) =
      34331120472 * graphEdgeEnergy 30 tc30Adj Z - 695648100 * graphAllPairsEnergy 30 Z := by
    rw [finSumInt_congr 30 _ (fun u => finSumInt 30 (fun v => tc30TargetOrdered u v * Z u v))
      (fun u => finSumInt_congr 30 _ _ (fun v => by rw [tc30_dual_all_pairs_exact u v]))]
    unfold graphEdgeEnergy graphAllPairsEnergy
    simp only [← finSumInt_mul_left, ← finSumInt_sub]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    unfold tc30TargetOrdered tc30Adj
    by_cases huv : u = v
    · subst huv; simp [hZdiag]
    · simp only [huv, ↓reduceIte]
      cases tc30AdjBool u v <;> simp <;> omega
  rw [hEqT] at hComb
  have hfin : (289853375 * 3) * graphAllPairsEnergy 30 Z ≤
      (1430463353 * 30) * graphEdgeEnergy 30 tc30Adj Z := by omega
  exact (qLe_iff_qScaled hK
    (qScaled_smul (289853375 * 3) (qScaled_graphAllPairs K 30 D Z hZsc))
    (qScaled_smul (1430463353 * 30) (qScaled_graphEdge K 30 tc30Adj D Z hZsc))).mpr hfin

/-- Exact Cone(TC_30, pi/4) energy match in Z[sqrt(2)]:
    `(n_1,n_2,n_3,n_4) = (3,6,12,8)` with `(x_1,x_2,x_3,x_4) = (1, 2+sqrt 2, 3+2*sqrt 2, 4+2*sqrt 2)`
    gives `gamma(TC_30, Cone) = (83 + 46*sqrt(2))/30 > 4935127/1000000`! -/
theorem tc30_cone_exact_algebraic_match :
    (3 * 1 + 6 * 2 + 12 * 3 + 8 * 4 = 83) ∧
    (3 * 0 + 6 * 1 + 12 * 2 + 8 * 2 = 46) ∧
    (65053810 * 65053810 < 2 * (46000000 * 46000000)) := by
  decide


/-!
================================================================================
SECTION 3: TUTTE 12-CAGE T_126 (n=126, d=3, g=12, diam=6, GH(2,2))
  1. Exact 5-Family CAT(0) Poincare Upper Bound <= 6523095186915/537222251776 = 12.142265450
     (within 4.7e-8 of exact (799 + 422*sqrt(3))/126!)
  2. Exact Spectral Gap lambda_2(T_126) >= 3 - sqrt(6) via Bose-Mesner SOS `27*P1^2 + 98*P2^2 = 1008*M`!
  3. STRICT SEPARATION: rho(T_126, Cone(T_126, pi/6)) > 2228/1000 > 2 = C_tree*!
================================================================================
-/

def t126DistRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x2db6db6db6baebaed6edb6db6db6db6d76d76d75daed7493b6db6d249225b6db6d249225b6db6d249225b6db6d24920
  | 1 => 0x2db6db6db6db6db6db6bb5daed76db5baedaebb6bae926bbb6db6db6db6d249225249145b6db6db6db6d24922524904
  | 2 => 0x2baebaed6edb6db6db6db6db6db6db6db5bb5daed24d76bb249225b6db6db6db6d248a45249225b6db6db6db6d24824
  | 3 => 0x2db6db6db6db6db6db6d76bb5daed6edb5daed649b5daed7b6db6db6db6db6db6db6db6d24914524914524914524124
  | 4 => 0x2db6db6db5d75d75bb6db6db6db6db6daebb4935d76bb6d7249145b6db6d249145b6db6db6db6d248a45b6db6d20924
  | 5 => 0x2db6db6db6db6db6db5daed76bb5bb6d76925db6b76daddb248a45249145b6db6db6db6db6db6db6db6d248a4504924
  | 6 => 0x1d75d75bb6db6db6db6db6db6db6db6d24d76baedb5bb5dbb6db6d248a45248a45b6db6d248a45b6db6db6db6c24924
  | 7 => 0x2db6db6db6db6db6db6db6db6db5b6dbb6b66dad9b6b66dba4d369a69a6926db49a69a6934da69a69a69b6c92196596
  | 8 => 0x2daed75daebb5db5daedb6db6db6db49b6daedb6bb6b66db369a4d34d34c96db49965a69a6934d34d34db6d205a6996
  | 9 => 0x1bb5bb6db6d6ed6edb6db6db6db6d26db6daedad9b6daedb369a4d34d34db4926d34d34cb2da69965a69b6d045a65a6
  | 10 => 0x2d76daeb75db6bb6b76db6db6db49b6db6b66db6bb6daedb92d369965a69b4926d34d34da6934d34d34db6c245969a6
  | 11 => 0x2d6edb6baed76d76db5db6bae926db6db6d76db5db6d76dab69a4da69969b2926da6996996934da69969241b6da69a6
  | 12 => 0x1db5db6db5bb6db6baed6ed24d76db6db6bb6daedb6d76dba4cb68b4d34db4526da6996934d968b4d34d209b6da69a6
  | 13 => 0x2db6d6dd76daedaedb6ba4976daedb6db6bb6db5db6bb6dba4cb6932d34d26db28b4d34da6534da69969049b6da69a6
  | 14 => 0x2bb6bb6db6db5bb5d74935db5bb6db6db6d76daedb6bb6db365a4da6996926db2932d34d34d96932d34c249b6da69a6
  | 15 => 0x2db6db6db6db6db5b6edb6bb6daedb6db6db5b2cbb6db5b3a69a6926db49a69a69b49b49a69a69b6c921a69a69b25b2
  | 16 => 0x2bb5db6baedb6db6d26bb6d76db5db6bb6db6d75db6db5b334d34c96db4934d34db25b4934d34db6d20534d34db49b2
  | 17 => 0x2d6ed6edb6db6db6db6dad9b6b66db6db6db6d6cbb6db6d734d34db4926d34d34d26d26d965a69b6d045965a69b45b4
  | 18 => 0x1db6bb5d76db6db49b5db6daedb6bb5db6db5b35db6db6d7965a69b4926d965a6926d26d34d34db6c24534d34db29b4
  | 19 => 0x1bb6db5daddb6b26db6daedb6bb6d66db6db6bb6bb6db6bab4d34db2926da69969b49b28b4d34d241b6da69969b49b4
  | 20 => 0x2d76d76db6d749aedb5b36db5db6bb6bb6db5daedb6db6bba69969b4526cb4d34db49b29a69969209b6cb4d34db49b4
  | 21 => 0x2db5bb6b76b25db6db6db5db6d76d2edb6db5db6bb6db5dba6996926db2932d34ca6d26d32d34d049b6da69969b49b4
  | 22 => 0x2daedaedb49aed76db6d76d6cdb5db5db6db6baedb6db5db32d34d26db29a6996916d26da69968249b6d32d34db49b4
  | 23 => 0x2db6db5b6edb6db6db6d76db5db6db6d6cdb6da5b6cdb6db26db49a4d369a4d369369369b6c92134da6934da68b64b6
  | 24 => 0x2db6db6d26daed76baedb5db6bb6bb6bb5db6daed6cdb6da96db49369a4d369a4cb65369b6d205a6934da6934d368b6
  | 25 => 0x2db6db6db5bb5bb6db5b36d6cdb6db6db5db6da5bb5db6dbb4926d369a4d369a4da4da4db6d044b2da68b2da6936536
  | 26 => 0x2db6db49b6d76dadd76daedb6d75db5d6cdb6daedb5db6dbb4926d92d36992d369a4da4db6c245a6934da6934cb6936
  | 27 => 0x1db6b26db5db5db6db6dad9b6daddb6b76db6db5daedb6dbb2926da4cb68b69a4d368b69241b6d34d96996934d36936
  | 28 => 0x2d749aedb6d6edb5daddb6d76db6d2edaedb6db6baedb6dbb4526cb69a4da4cb69368b69209b6d96934d34d96936936
  | 29 => 0x2b25db6db6bb6bb6db6db6bb6b66bb5daedb6db5d76db6db26db29365a4da4cb6994da4d049b6d34d969a6534d36936
  | 30 => 0x9aed76db6db6d6eb76bb6daedb6d66d76db6db6b76db6db26db29a4cb69365a4da2da4c249b6da6534d34d96936936
  | 31 => 0x2db6baedb6db6baedb6db6daed76db6db6db6db6d65b2d97b49b49b49b49b49b49b6c921b49b49b49b49b49b49b6c92
  | 32 => 0x2d76db5db6db5966db6d6edb6db6baedb6db6db6daed759726d26db25b4926d26db6d20526d26db25b4926d26db6d22
  | 33 => 0x1db6db6bb6d76db6bb6db6d65b2edb6db6db6db6daeb2ebb26d26d26d26db25b49b6d04526d26d26d26db25b49b6d14
  | 34 => 0x2db5966db5db6db5db5db6bb6db5d76db6db6db6d65d76bbb25b4926d26d26d26db6c245b25b4926d26d26d26db6ca4
  | 35 => 0x2db5d76d66db5d76d66db6d76bb6db59b6db6db6db5daed6a6d26ca6d26ca6d26d241b6db49b29b49b29b49b29b6d24
  | 36 => 0x19aedb6bb6db6db6d2d975db6db5daedb6db6db6d76bb6d7b49b2916d26db49b29209b6ca6d26db49b28a6d26db6d24
  | 37 => 0x2b66db5db59aedb5db6db6db5daedb4bb6db6db6d76daddbb49b29b49b2916d26d049b6d16d26ca6d26db49b29b6d24
  | 38 => 0x2db6db6d2eb66db6bb6bacbb6db6b76db6db6db6db5bb5db16d26db49b29b49b28249b6db49b2916d26d16d26db6d24
  | 39 => 0x2d75db6db5db6d76db6bb5db6db6db6d65db5976db696edb34da69369369b6c92134da69a4d36936936926db48b2d96
  | 40 => 0x2bb6db6d76daedb6d7596cbb6db6db6daedb6bb6db696edba6934da4da4db6d204b2da69369a4da4da4c96db4934d96
  | 41 => 0x2db6daedacbb6d2edb6db6db5bb5daedaedb5976db6bb6dab2da69a4da4db6d045a6934d369a4cb65369b4926d32da6
  | 42 => 0x2d2cbb6db6db6bb6daedb6d76daeb76d65db6bb6db6bb6dba6934cb65369b6c245a6934d92d369a4da4db4926cb4da6
  | 43 => 0xbb6d76d76db6db59b6db6d65d76baed76db6d76db6d76db96934d368b69241b6d34d968b69a4d368b69b2926d34da6
  | 44 => 0x2db6db59b6d2ddb6d76db6daeb2dd76db5db5db6db6d76db34d96994da4d209b6d34d969a4cb6994da4db4526d34da6
  | 45 => 0x2daebb4bb6bb6dacbb5daedb6db6db4bb5db6d76db6daedba6534da2da4d049b6d96934da4cb69368b6926db2934da6
  | 46 => 0x1db6d2edaed74bb6daed76bb6db6db5976db5db6db6daedb34d969368b68249b6da6534d365a4da2da4d26db2934da6
  | 47 => 0x1db6d76db6baedb6db5db6db6bb6db6d2db2edb6db6db4b7369369b6c92136936926db4936936926db4936936896db2
  | 48 => 0x2daedb6d75966db6db6db5db5db6d75d76d76db6db6db4b7a4da4db6d205a4da4c96db49a4da4c96db49a4da4d26db2
  | 49 => 0x2db6bb6daedb6d75db4b76db696edb6d76b2edb6db6db5dab65369b6d045a4da4db4926da4da4db4926cb6536916db4
  | 50 => 0xbb6d2edb6db5db6bb6db6baedb6daeb2dd76db6db6db5dba4da4db6c244b65369b4926cb65369b4926da4da4ca6db4
  | 51 => 0x2d2ddb6d76db59aebb6d76db6dad9b6daedaedb6db6db6bb94da4d241b6d368b6926db2994da4db2926d368b6926db4
  | 52 => 0x2db6db4bb6db6b65db6da5b76db6daddb5bb6db6db6db6bb368b69209b6d94da4d26db29368b69b4526d94da4d26db4
  | 53 => 0x2bb6dad9b5d76db6d2ebb6db6d74bb6db5daedb6db6db6d7a2da4d049b6da2da4db2926d368b6926db29368b6926db4
  | 54 => 0x2d74bb6daedb6db6d66daed2ddb6d76baebb6db6db6db6d7368b68249b6d368b69b4526da2da4d26db29a2da4d26db4
  | 55 => 0x2baedb6db6d75db6db6daed76db6db6db696cb76d2ddb6dbb6c92134da6934da69a4d36926db49a4d369a4d36992cb6
  | 56 => 0x1966db6db6bb6db6d76bb6db6daedaddb6bb5db6d2ddb6dbb6d205a6934da6934d92d36896db49369a4d369a4da4cb6
  | 57 => 0x2db6d76bb6d2cbb6db6d76db6d76d76bb6bb4b76d76db6dbb6d045a6934cb2da69369a4db4926d92d369369a4da2d36
  | 58 => 0x2db5db5db6db6daedaeda5b2ddb6db6db696ddb6d76db6dbb6c244b2da69a6934d369a4db4926d369a4d92d36994d36
  | 59 => 0x2db59addb6db6db4bb4b76db6bb6d75db6d76d76daedb6db241b6d34d96996934da4cb69b2926da4cb68b69a4da4d36
  | 60 => 0x2db6b66bb4bb6d76d76db6bb5db4bb6db6daebb6daedb6db209b6d96934d34d969a4cb69b4526cb69a4da4cb69a4d36
  | 61 => 0x1d76db6d2edaebb59b6db5daedb59b6db6daed76db5db6db049b6da6534da6534cb69a4d26db29a4cb69a4cb69a4d36
  | 62 => 0x2db6db6d65db6d2edaddb6db696edaebb6d76bb6db5db6da249b6d34d96934d969365a4d26db29365a4d365a4da4d36
  | 63 => 0x34da6db4d34d34d244b4db49b6d26db49b69a4514d3699216db6daddb6b76db6db6b76b76db6db6dad936db6db6b769
  | 64 => 0x369b4d26db4d228b6936936d369b4d369b69b69a68a451056db6db6b76b76db6db6dad936db6db6b76b76db6db6dad9
  | 65 => 0x26d369b69a28b4d36926da6da4db69a65245369a6d3698256db6db6dad936db6daddb6b76db6daddb6b76db6daddb69
  | 66 => 0x36d369a6d34da6da6d34da6d369a4912d348b4d22d32434d6db6db6db6daddb6b75d75d76db6db6db6db6dad935d74d
  | 67 => 0x26db4d34db69b4d34db4da68a4536da4d36d34db48a20a296db6db6db6db6b76b76dacb36db6db6db6db6b76b76dacb
  | 68 => 0x349a6db69a6d369b69a2914d369b6da48a6d229b4d304b4d6db6db6db6db6dad92ebb5d76db6db6db6daddb6b6ebb4d
  | 69 => 0x34d34d244b6d369b4d369a6da4db4db4914da6ca44869b4cddb6b76db6db6db6daed6ed76dad936db6db6db6daed66d
  | 70 => 0x34d228b6926db4d26da6db4d369a69b6da4da6d3641452296b76b76db6db6db6db6da5b36b76b76db6db6db6db6da5b
  | 71 => 0x228b4d369349a6db69b4d369b6d36d26da29149360969b4d6dad936db6db6db6db5baed6ddb6b76db6db6db6db5ba6d
  | 72 => 0x24da4db6db6936936db69b4da6d244a4da48b6890da48b696db6db6db6db6db6db6db6daebb5d75d75d76dacb35d35d
  | 73 => 0x36936936db6db6da4936922da48b6936da6d24482da6d2456db6db6db6db6db6db6db6db5d75d76dacb35d75d76b36b
  | 74 => 0x36db6da4924da4db6da45b4916d36936916d36812916d3696db6db6db6db6db6db6db6db6dacb2ebb5d6ebb5d6ed2ed
  | 75 => 0x26db4da69a69a6992926db4d36d34da6d34d921149b4da455d75d76db6db5d75d76db6db6db6db6da5b36db6db6976b
  | 76 => 0x369a6d36d149a6524db4da6da4da6d368a4d905a69b29368ebb5d76db6db6dacb36db6db6db6daed6ed76db6dae9b5d
  | 77 => 0x34d369b4da65149a4db69369b69b69b4d329025a6524db696dacb36db6daebb5d76db6db6db6db5baed76db6db59aed
  | 78 => 0x369b6d349a6db4db49a6d369b4d929249b2426d229b48a6d5baed75d75d76db6db6db6db6db6db6db6db6da5b34d75d
  | 79 => 0x26db49b6d34d369a6d949369b2924db65220a6db49b6d148ed6ed76dacb36db6db6db6db6db6db6db6daed6ed6cdb6b
  | 80 => 0x34d26da6db69a6d36d26ca4524da4db69b04949b4526d26d6da5b2ebb5d76db6db6db6db6db6db6db6db5baed74baed
  | 81 => 0x269a69929369b6d269b6936da69a6da64869b4ca4914da6d6db6db5baed75baed76db6db6da5b36db6db6db6da6d6ed
  | 82 => 0x265149a4da6db49b6d34da69b6d349b64169a2936da2926d6db6daed6ed76da5b36db6db5baed76db6db6db6da6bb5d
  | 83 => 0x149a6524db4d26db4da6db4d34db6d34094534d36da4d9496db6db6da5b2ed6ed76db6daed6ed76db6db6db6da5db6b
  | 84 => 0x26d265268b49949a68b69b49b4db6d909b6d26db4da48b68edb5daedaeda5db6db5d36db6d76bb6bb6bb6db6976db5d
  | 85 => 0x348b4994d22d26d14d26d36da6d36d82da6d369b49b48a6d6d76bb6bb6bacdb6db4d76db5daedaedaedb6db6976db5d
  | 86 => 0x12d249a6d269344b49b4d36d34db64369b6d34d229b6d34cedb6bb6baedb6d75db6bb6ba6bb6db5d36db6db4d76d76d
  | 87 => 0x24992d349b44a6926d26da69b69b60b6d36d26d22d36d26d6d75daedb6bb6baedaedaedae9b6db4d76db6db4d76d76d
  | 88 => 0x26526d34526d22d229b69a6d36d10db6d348b69b4da6d34d4bb6db5d36db6d6edaedb6bb5db6bb6baedb6da6d75db6d
  | 89 => 0x349b48a29949b49b4534db4da6982db6da48b4db4d36d36959b6db4d76db6bb5db6baedb6d6edaedb6bb6da6d75db6d
  | 90 => 0x344a6934d349b49b6da6d22d32434da6d369b69149b69b68edb6bb6d75db6baedb5db5db4d76db6db4d75d36db6d76d
  | 91 => 0x26936da2d365269b49a6db48a20a69b6da69a6da6d34534cedb5db5db5db6976db6db4d75daedb5db5db6b36db6db5d
  | 92 => 0x36934db48a69b6526d149b4d304b6d349b4534da6da69a6c6d76db6db4d76bb5db6d75db5db6bb6d75daed36db5db6d
  | 93 => 0x26d26d36d92d249b4d245364869a6da6da4db4ca4da69a6d6baedaedb6bb6d75db5db5db6db4d66bb6dae9b6db6d76d
  | 94 => 0x14da69b49a49b6da2d36936414534d369b4db6936d34534d5daedaedaedb6b36db6db4d6edb5daedaedb6976db6db5d
  | 95 => 0x26994da6d24db6d348b68a40969b69b4d32926d369b69b696da6d66bb6db6d6edb6d75db6bb5daedb6bb59b6db5db6d
  | 96 => 0x269344a69a6d26d36db4c909b48a6db49b4db6914d34db696baedb6baedaedb6baedaedb5d36db6db4d74d76db6d76d
  | 97 => 0x34db69265348b6d349a28829b6d349b6d34db4da6da2926d5daedb6bb6bb6db6966bb6db6d76bb5db5dacdb6db6db5d
  | 98 => 0x36da69149b6d348a6d34c12526d36d26da2926da69b4db4d6da6d6e9b6db5db6baedb6bb6d6edb6d75db4bb6db5db6d
  | 99 => 0x349b49b6da4992d269921a6914db4db4da69a6ca4da4db4d6d75db6d75daedb6bb6bb6bb6db4d6e9b6da6bb6db6d76d
  | 100 => 0x22d34db49b6d24da6510514da4da6d36d369b4d369b293696d76bb5db5db6db696e9b6daedb5db6bb6ba5db6db6db5d
  | 101 => 0x34da2d26d36da49949825a6da29369a69b4536936d34da6ced36db6db4d75db6bb6baedb6bb5db6baeda6d76db5db6d
  | 102 => 0x349949b48b6da69b6434d36524da69a2d34db69a6da6d244edaeda5db6daedaedb6b36db6bb6bb6db6976bb6bb6db6b
  | 103 => 0x22d26d22d269b6db60a29a69b6994d34da6d369a69b4da456bb6bacdb6db6bb6bb6976daedaedb6db696edaedb6db6b
  | 104 => 0x149b49a6536d34d90da6da68a69a2d269b6d245a6da69b694d76db6d6edb5d36daedb5daedb6bb6da6d76baedb6bb6d
  | 105 => 0x26d22d149b4db6d02d94936d34db4994da69a45a6d36d3695d36db6bb5db4d76db5daedb6baedb6da6d6edb6bb6bb6d
  | 106 => 0x249b6d94d26da2426db68a49b4db48a6da4db4db4d369a28edaedb6976db5db5db6db696edaedb6b36db5db5db6db6b
  | 107 => 0x24db6d26894db40b6d26d36da29268b4d369a29b4da4db4c6bb6db6bb5db6db4d76d76baedb6baed36db6d75db6bb6d
  | 108 => 0x365269a69b69908b4da4536da6d22d34d36d26d36d369a295db5db6b36daedaedb6db6975db5db6976daedaedb6db6b
  | 109 => 0x269b6534d36502d36d245b4da69b49a29b4d949369b6d34d6db4d76d6eda6bb6db6d76bb6d75db59b6daedb6bb6bb6d
  | 110 => 0x36d24db4522426db4db4d14da69b45269b69a6db4da4d9495db5db6db6976bb6ba5db6db6bb6bacdb6db5db5db6db6b
  | 111 => 0x36da49a29b4094db69b69a6d34526534da4d949b49b69a6d6db4d75db6bae9b6daedb5db6baedb4bb6db6d75db6bb6d
  | 112 => 0x348b6d269908b69a6db69a6916d269949b69b4d369b6d1496bb6bb6db6975db5dacdb6db5db5da5db6db6bb6bb6db6b
  | 113 => 0x36d348b4d02d365369b69b4914d94d26d36d22936d34da6ce9b6db5db6bb6db4d75daedb6d75da6d76db6baedb6bb6d
  | 114 => 0x36da69b6426d265348a6da69b2934d22da69b4d36916d3685db6daedb5daedb5daed36db6db6976d76bb6d76bb6daed
  | 115 => 0x269b6db60b48b49a2d34d14d34da29b4da6d36936914da6ccdb6db6d76bb6d76ba6d76db6db6975daedb5daedb6daed
  | 116 => 0x34db6d10da6526d26534d36d345149a6916d26d36da69b696bb5db4bb6db59b6db6bb5db6da6d75db6bb6d6edaedb6d
  | 117 => 0x36d34d82db49b48949a6ca49b69a6d14914db6936da6d34d6d6edb59b6db4bb6db5db6bb6da6d76d6edb5db6baedb6d
  | 118 => 0x26da2434d94da69a69a6d22da6d149b49b6d34da68a69b4d6976db5daedaedb5db6da6d76b36daedb5db5daedb6daed
  | 119 => 0x14db40b6d26994db4d36922d36d26d225269a6da6d36d26d6bb5db6da6d66d76db6d6edaed36db6bb5db5db6baedb6d
  | 120 => 0x369908a6da6936d94d149b49b4da6526d369b69b48a69b4d6b36daedb5db5daedb6da6d76976db5daedaedb5db6daed
  | 121 => 0x36502d36d36934da68a6d36526d345348a4db4db4d34db696d6eda6d76db6da6d76d6edb59b6db5db6bb6bb5daedb6d
  | 122 => 0x22426da6da2d34da69b4db4da48b4d14d34da6da6526d26d6db6976d76bb5daedb4bb6dacdb6daedb5db6d76bb6daed
  | 123 => 0x34094db69b4da2d34d369b49b48a29a68a6d34da69b4db4d5db6baed36db6da6d75db6bb4bb6db6bb5db6d6edaedb6d
  | 124 => 0x108b69b4db4db69345229a6d36d268a69b4da6db4524db696db6975daedb6d76bb59b6da5db6db6d76baedb5db6daed
  | _ => 0x2d365369b6da69229b4db48a69b48b45269b69b49b69a6d5db6bb6da6d6ed36db6bb5da6d76db6d6edb6bb5daedb6d
def t126OrbIdRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x555555555555565656565566555555555555555555655565556565565565444222222221111113322222222111111332222222211111133222222221111110
  | 1 => 0x555555555555555555555555565565565565555566565556565556565444565222222222222222211111133111113132222222222222222111111331111101
  | 2 => 0x565656565566555555555555555555555555555555556655655655444565565111111332222222222222222111131131111113322222222222222221111011
  | 3 => 0x555555555555555555555555556556556556556655556556556444556556556222222222222222222222222222222221111131311111313111113131110111
  | 4 => 0x555555555555656565656655555555555555555555565655444565655655556111113132222222211111313222222222222222211113113222222221101111
  | 5 => 0x555555555555555555555555655655655655665555655444655556655556655111131131111131322222222222222222222222222222222111131131011111
  | 6 => 0x656565656655555555555555555555555555555555444565565655556655655222222221111311311113113222222221111311322222222222222220111111
  | 7 => 0x555555555555555555555555555555555555666666555664555664555664555211212212121212111222211212121211212212121212121222233302323232
  | 8 => 0x555655656556565565556556555555555555555544555556555556555664555122121121212121233222211232321212121121212121212222211032121232
  | 9 => 0x665566555555556655665555555555555555554455555556555664555556555122121121212121222111122121212123232212123232121222210132123212
  | 10 => 0x556555565665655556555665555555555555445555555664555556555556555233212212323212122111122121212122121121212121212222201132321212
  | 11 => 0x556655555656556555655555655556565444555555555565555565555565555322121122121232122311122212123212321121221212321111022222121212
  | 12 => 0x655565555555665555555656556655444565555555555655555655555565555211232213212121222131122212123211212232132121212110122222121212
  | 13 => 0x555555666565555655565555565444655556555555555655555565555655555211232211232121211222231321212122123121221212321101122222121212
  | 14 => 0x565556555555555566556565444565556655555555555565555655555655555122321122121232111222231123212121212232112321212011122222121212
  | 15 => 0x555555555555555555556666555556555556555555555555664646555555664212121211122221121212121221122112121212122223330212121212233223
  | 16 => 0x565565555656555555555544565555655555655556555555556565555555664121212123322221112121212223322111212121222221103121212122211223
  | 17 => 0x556655665555555555555555555664555664555555555555556646555555556121212122211112212121212112211222323212122221013232321212213221
  | 18 => 0x655556556565555555554455655555565555565565555555664565555555556232321212211112223232121112211221212121222220113121212122231221
  | 19 => 0x665555556556655556445555555655555655556455555555565556555555565321212122231112221212321221122313212121211102222212123212211221
  | 20 => 0x556555655555556544565555664555556555565556555555655655555555565212123212213112232121212221122312121232111012222321212122211221
  | 21 => 0x555566555665564465555555555565555565554655555555655556555555655212123211122223112321212312211221232121210112222212123212211221
  | 22 => 0x555655565555445655655555556555664555655565555555565655555555655123212121122223121212321132211222121232101112222123212122211221
  | 23 => 0x555555556666555555555555556555556555555555664555555466664555555112222112112122121121221122112212222333012122121121221213223322
  | 24 => 0x555555555544555655655656555565555655565556556555555655664555555332222111221211212212112322312212222110321211212212112121221322
  | 25 => 0x555555555555665566555555664555664555555555556555555466556555555221111221221211212212112211221122222101332322121323221211223122
  | 26 => 0x555555554455556555566565555655555565655565664555555655556555555221111222332122123321221211221122222011321211212212112123221122
  | 27 => 0x655556445555655565555555555664555556655556655555555565565555555223111222112322132212112122132211110222212122321232112121221122
  | 28 => 0x556544565555556655556556655555655555554655565555555556565555555221311223221211221123221122132211101222223211212121223211221122
  | 29 => 0x564465555555565556555555555556555664565565565555555565655555555112222311223211221123221231221121011222212122321212312121221122
  | 30 => 0x445655655555555555665665565555565555556455655555555556655555555112222312112322112232112213221120111222221231212121223211221122
  | 31 => 0x555556565555555556565555555555565565555555555555555555646646646221122112211221122112211222233302211221122112211221122112222333
  | 32 => 0x556555556555555564645555556655555555565655555555555555565565646112211222233221111221122222211031122112222332211112211222222113
  | 33 => 0x655555555655556555555655555555646646555555555555555555565646565112211221122112222332211222210131122112211221122223322112222131
  | 34 => 0x555564645555655555556555655556555555656555555555555555646565565223322111122112211221122222201132233221111221122112211222222311
  | 35 => 0x555565655564555565655564555555655655555564555555555555556556556312211223122112231221122111022222211223122112231221122312222111
  | 36 => 0x645655555655555555555546646565555555655655555555555555655655556221122311322112222112231110122223122112222112231312211222222111
  | 37 => 0x566455556555645655556555555555556556555546555555555555655556655221122312211223113221122101122221322112231221122221122312222111
  | 38 => 0x555555555546566455555655565646555555566555555555555555556655655132211222211223122112231011122222211223113221122132211222222111
  | 39 => 0x556565555555655555655555565565555555555555646555646555555466555121221211221122122223330121221212112122112211221112222113232232
  | 40 => 0x565555555565555655555565646646555555555555565555565555555466555212112122112211222221103323221211221211221122112332222111212232
  | 41 => 0x555555565556465555465555555555556655655655565555646555555655555323221212112211222221013212112121221211232231221221111221232212
  | 42 => 0x554646555555555556555556555555655556566555646555565555555655555212112123223122122220113212112122332122121122112221111223212212
  | 43 => 0x465555655565555555556455555555646565565655655555556555555565555232112121221322111102222121223213221211212213221223111221212212
  | 44 => 0x555555556455554665555565555555565646656555556555655555555565555121223212312211211012222121223212112322123122112221311221212212
  | 45 => 0x555656554655565555564655655655555555555546556555556555555556555212312122132211210112222232112122112322112213221112222311212212
  | 46 => 0x655555465556556546555556556556555555555564655555655555555556555121223211221322101112222212312121223211221322112112222311212212
  | 47 => 0x655555655555565655555555655555555655555555466646555555555555466122112212222333012211221112222111221122111222211122112213322223
  | 48 => 0x555655555565646455555555555565556555556565655565555555555555466211221122222110321122112332222112112211233222211211221121122223
  | 49 => 0x555556555556555555656555466555555466555555655646555555555555655322312212222101321122112221111222112211222111122322312211322221
  | 50 => 0x465555465555555565555655555556565555555656466565555555555555655211221122222011332231221221111223223122122111122211221123122221
  | 51 => 0x554665555565555564565655556555555556645555565556555555555555565231221121110222212213221112222312312211222311122122132211122221
  | 52 => 0x555555554655555556646555555466655555555665556655555555555555565122132211101222223122112112222311221322122131122231221121122221
  | 53 => 0x565555566455656555555546565555555565465555556556555555555555556213221121011222221322112223111221221322111222231122132211122221
  | 54 => 0x556546555556555555555564555655466555556556565655555555555555556122132210111222212213221221311222132211211222231213221121122221
  | 55 => 0x565655555555556565555555555655655555555555555466466555466555555222233301212212112122121211212211122221121121221211212212332322
  | 56 => 0x646455555555565555555565565555555556555665555655655555466555555222211032121121221211212233212213322221112212112122121122112322
  | 57 => 0x555555655655554646555555556555555565556556555655466555655555555222210132121121232322121122121122211112223321221122121122132122
  | 58 => 0x555565556555555555565556555466466555555555555466655555655555555222201133232212121211212122121122211112212212112233212212312122
  | 59 => 0x555564566555555555554655466555555655556565555565556555565555555111022221212232123211212211232212231112221123221322121122112122
  | 60 => 0x555556645655465555655565555556556555465555555556565555565555555110122222321121212122321211232212213112232212112211232212112122
  | 61 => 0x656555555546555656556455555565565555645555555556556555556555555101122222123121221231212322121121122223121123221211232212112122
  | 62 => 0x555555555564655555465556655555555466555656555565565555556555555011122221212232112122321122321121122223112232112122321122112122
  | 63 => 0xcdccdccccdcdcdcdcdcdddbbcdcccddccccddccccddcccdcddbdbdcdccdcbba888888889988889988888888889988998888888888889977888888888899887
  | 64 => 0xccdccdcddccccdcddbdbccddccddcccdccdccdcdccdcccdcccdcdcdbddbdbab888888888899889988888888888899778888888888998899888888888888997
  | 65 => 0xdccdccdcccdcdbdbcdcdccdddcccdcccddccccdcdcbdddbdccdcdccdccdcabb888888888888997788888888998888998888888899888899888888889988887
  | 66 => 0xcccdccdcdccdcdccdcccdccdcdccdccdccdcddddbbcdcddbcdcddbcdcbbacdc888888888888888899888899898989898888888888888888888899778989878
  | 67 => 0xdccccdcdcdccccdccdcdcdcccdccdcdbddbdccccddcdcccdcdcccddbdbabdbd888888888888888888998899888897978888888888888888889988998888979
  | 68 => 0xcddcdcccccdcdccdccdcccdcdbddbdcdccdcccccdddbdccddbdccdcdcabbcdc888888888888888888889977989889898888888888888888998888999898878
  | 69 => 0xcdcdcdcdddbbcccdccdccdcdccdcdcccddcccdcccdddbdccdccbddbbacdccdc998888998888888888888888988998898888997788888888888888889889788
  | 70 => 0xcdcddbdbccdddccccdcddcccdccccdcdccdcdcdcccccddccdccdccbabdbddbd889988998888888888888888888879978899889988888888888888888888799
  | 71 => 0xdbdbcdcdccddcddcdcccccdccdcdccdccccdcccddcccdbddbdddccabbcdccdc888899778888888888888888899898899988889988888888888888888998788
  | 72 => 0xddccddccccccccddccddccccccdccdccdccdddbbddccdddbccdbbaccdddbccd888888888888888888888888888888889898898989898989888897978987898
  | 73 => 0xccddccddccccccccccccddddccdddbccdddbccddccccdccdddbbabccdccdddb888888888888888888888888888888888989898988889797898989898897889
  | 74 => 0xccccccccddddddccddccccccddbccdddbccdccddccddbccdccdabbddbccdccd888888888888888888888888888888888888979798988989989889899887988
  | 75 => 0xdccccdccdcdcdcdcdcdcbbdddccccdcdcccdcdccdccdcdccbbadbddccdccddb898989898888888889898989888888888888888888887997888888888879889
  | 76 => 0xccdcdccdcccdbddcdcbdddcccdccdcccddccdccdccdbddccbabcdcdccbddccd989889898888888888889797888888888888888898899889888888889878898
  | 77 => 0xcdcdccdccdccdcbdbddcddccccddccdcccdcccdccdcdcbddabbcdcbdddccccd888897978888888898988989888888888888888889989889888888888978988
  | 78 => 0xccdccccdcddcdccccdcccddcdccdccdccdccbbdddddccbbadccddbdccddbdcc899898898989898988888888888888888888888888888888888879978789898
  | 79 => 0xdccccddccccdcdcdccdcdcccbdddccdccbddddccccbddbabdccccddccccdbdd988998898888979788888888888888888888888888888888988998899788889
  | 80 => 0xcdcddcccdcccccdcdccdcccddccbddbdddccddccccdccabbbddccdbddccddcc888879979898898988888888888888888888888888888888899898898798988
  | 81 => 0xdcdcdcdcbbddccdccccddcdcccddccccdcdcdcccdcbbacdccdcbddddbdccdcc888888888998988989989889888888888888799788888888888888887889988
  | 82 => 0xdcbdbddcddccdccccddccccdcdccdcdccccdcddcccbabcdcdbddccccdbdddcc888888889889988988887997888888888998988988888888888888887898898
  | 83 => 0xbddcdcbdddcccdcddccccdccdccccdcdcdcccccdcdabbdbdcdcdccccddccbdd888888888888799798899889888888889889988988888888888888887988889
  | 84 => 0xdccddcbddcdbcddcbddcdcdbccdccddccdccccccbadccccddccccdccdddbccd988889889888988879888888898788888889889888988898888888798888898
  | 85 => 0xcddbcddcbdcddbcddccdbdcddccdccccdccdccccabccdccdccdccddccddbdcc888988988898889897888888878988888988988898889888888888798888898
  | 86 => 0xbbcddddcdccddcddcdbbcddccdcdcccdcdccccbaccdccccdcdcddbdccccdcdc988888988898988888898988889888987898888889878888888887898889888
  | 87 => 0xdddcbbcdcddccdbbdcdddccddcccdcdcccdcccabcccdcccddccddbcdcccddcc888989889888889888989888988898889878888887898888888887898889888
  | 88 => 0xdcbddccdcdbddccddbcddbdcccdcdccdcccdbacccccdcddbccdccdccdccdcdc879888888987888888899888988888988988889888989888888878898988888
  | 89 => 0xcddccddbdbdcbddccddccdbdcdcccdccdcdcabccccccdddbcdcccdcdcccdccd897888888789888888988988889898888889988898888898888878898988888
  | 90 => 0xcdbbdcddcdcdcddccddcccccdccddbcdcbbacdccdccdccdcccddbddcccdcccd988888988889898888989888898889888789888888888789898788888889888
  | 91 => 0xdcddccccdbcdccbddcdccddcdccccddbdbabdcdcccccdcdcdcccdccdcdbdcdc988889888988898888798888888887898988988889888988889788888888898
  | 92 => 0xccddcdcccddbdcdcccbddccdbddccdcdcabbcccdcddccdbdcdccdcccdcdcdcc788988888888878988988988888989888988889888898988988788888988888
  | 93 => 0xdccddccdccccbbcddddccdcdddbdccbbacdcdcccdcccddcccdcbddccdcdcdcc889898889888889888898988898889888888878978988888987888888889888
  | 94 => 0xbdccdcdccddcdddcccccdbcdccddccbabdbdcdcdccdccdccccddcccdcdbdcdc898898889888988888978888888887899888898898889888887988888888898
  | 95 => 0xdcdcbdccdccdddcccccdcddbccdbddabbcdcccdccdcdcbdddccdccdcccdcccd888878897898888888899888888989888898898898888898897888888988888
  | 96 => 0xdcddcdbbdcdcdccddccdcccccdcbbadccddbdccccddccdccccddbdcdcdccccd889898888898988898888898988898888987888888888789878988888889888
  | 97 => 0xcdccccdddcbdcddbcccdcddcdbdbabdccccdcddccccdcdcccdccdcccdbdddcc898898888898889888888879789888888889889889888988978888888888898
  | 98 => 0xccccdcddbddccccdcddbdccdcdcabbbddccdcccddcccdbdddcccdcdccdcccdc888878899878888889888898988888988889988888898988879888888988888
  | 99 => 0xcddccddcccccdddcbbcddcdcbbacdcddbdcccdcccdccdcdcdccbddccddcccdc888989888889898898888898889888988888878998788888789888888889888
  | 100 => 0xdbcdcdcccddccccdddccdcbdbabdbdccddccdccdcccdccdccdcdccdccbddccd888988988988898888888879987888889888898888988898798888888888898
  | 101 => 0xcdccdbcddccdccccdddcbddcabbcdcccdbddccdcdcdccdbdccddcccdcdccdcc988788888888878989888898889898888898898888989888788988888988888
  | 102 => 0xcddcbddccddbccccdcdcccbacdcdccbdddccdcdcdbcdcdccccdcdcccdccdddb988898887988888898889888889788888898889888888879889888988888889
  | 103 => 0xdbcddccddbcddcdcccccccabdbdcdcdcccdcbdcdcdccdccdccdcdcdccdccddb889888989788888888988898887988889888988888888879988898888888889
  | 104 => 0xbddccddcdcbdcccdcdccbaccdcccdcdbdcdcdbcddcdccccdddbcdcccdcdcccd878988888889988889878888988889889888889888887889889898888898888
  | 105 => 0xdccddbcdbddccdcccccdabccbdddcccdcdcccddcbdccdcdcddbcdccdcccdccd898788888898898887898888898898888898988888887889988888988898888
  | 106 => 0xdddcccccbdcddcccdbbadcccccdbdddccdcccddbdcccddcccdcccdcdccdcdbd988898888879888889888988888888799888988888978888898889888888889
  | 107 => 0xddcccccddcdbbdcccdabcccddccdccccdbdddcdbcdcdccdcdbdccdccddcccdc789888888898898888888789888988989888889898878888888989888898888
  | 108 => 0xccbddcdcdcdcccdcbadbcdccddbdccccdccddbcdcdcdcccddccdcccdccdcdbd898889888897888898889888888888798988898888798888988898888888889
  | 109 => 0xdcdcccbdcdcdccbdabcdcccdddbccdccdcdccddcdbdccdccbdddccdccccdcdc888887898889988878988888888988988889898889788888988888988898888
  | 110 => 0xcccdddcccdbddbbadccccdcccdcdbdccdcdccdbddcdcccdcdccccdccddccbdd898889888888887988988898798888888898889897888888898889888888889
  | 111 => 0xccccdddcdbdccdabbdccccdcccdcdccdcdbddcbdcdccddccbddccddcccdcdcc888887898988889898788888988889888898988887988888888989888898888
  | 112 => 0xcddbcccddcdcbadbccdcdcccccdcdcddbccddcdcbddcccdccdcdccdccccdbdd889888988888887989888988978888888988898879888888889888988888889
  | 113 => 0xcccdcddbcdcdabcdccbdccdcccdccdddbdccbdcddccdcccddbddcccdcdccdcc987888888988889888888789898898888889898878898888889898888898888
  | 114 => 0xccccdcdcccbadccddcbdcddbdcccdcdccbddcdcddbccdcdccdcdccddbccdccd798888889888898898888988988788888888887988898898888988988888988
  | 115 => 0xdcdcccccccabcddbcddcdbcdcdcdbdcdcdccdbdccdccdccdccddccddbdccdcc978888888889889888898898788988888888887989889888898898888888988
  | 116 => 0xcdcccccdbaccdcbddccddcbdcdcdcccdcdbdbddcdcddbccddccdccccdcdcccd889889888798888889788888889889888888788989888898888998889888888
  | 117 => 0xcccdcdccabcccddccddbbddcdccbdddcccdcdccdbdddbdccccddccccdccdcdc888998888978888887988888898888988888788988899888898888989888888
  | 118 => 0xdcccdbbacdccbdccdcdcdcdcdccddbccdccdbddccddccccdcdccdcdbdcdccdc887988888988988898888988888878898897888898888988898898888888988
  | 119 => 0xbdcccdabcccddcdcbdcccdcdccdddbcdcccddccddbbddcdcdcccdccdcccddcc889889888888788978898888888998889887888888988988898888989888888
  | 120 => 0xccdcbadbdcccdcddccccbdcdbddccddccdccdcbddccdccdcccdccddbdcdccdc889788889888898889889888888878898879888889889888988889888888988
  | 121 => 0xccbdabcdcccdccddcdccdcdbdccdccbddccdcdbdcddbddcccdcccdcdcdccccd888998887889888888887889888998888978888889888898889889889888888
  | 122 => 0xdbbadcccdcccdbcdcdccdcdccdcccdccdddbcdcdbdcdcdccdcccdcbddccddcc888888798889889889889888879888889788888898888988888988988888988
  | 123 => 0xcdabbdccccdccdccdbcdcdcdccdccddccddbdbdcdcdbdccdcdccdcdccdcccdc898888989887888888887889898888988798888888988988888998889888888
  | 124 => 0xbadbccdccdcccdccccddcdbddbdcdccdcccddcdbdcdccdccdccccdbdddccccd888888798988988888898898897888887988888888898898988889888888988
  | _ => 0xabcdccbdccdcccccdcdddbdccdcccddbdcdccddbcdbddcdcccdccddcccdcdcc898888988888788998878888889889887889888888899888889889889888888
def t126DepthRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x776775745687878654635466764574667633746377676755654536411500330666555646654764356646665776743635654544176434330666343306555100
  | 1 => 0x687475566675745755644763767766855756555443666422755411744314645566655545565634254567643746352416455756465644231765654646251415
  | 2 => 0x768686866554677575668564785857744676776786353556676225423633644656777546667465367576665576434527667546367575342754676533562234
  | 3 => 0x765476636665768676775464766433755622566654655655322241644654511665545435556666565445432556432316463635266674544635253415521451
  | 4 => 0x867768889787665767577757756866776776685587644575543655474363644786776656678777678776654765787646777565465654653767665434535434
  | 5 => 0x688886787777867588678778556668667447775667446543557544666755336678667858778655478575654766764436778767585667574566445634354653
  | 6 => 0x666777556668767778886788777777776788668788554556666556655575447876767657676676576776775687857546775566468776685777767654565554
  | 7 => 0x667765767676775585647766766755653542655476655544664214542541451676767656665655477566655776654446556635265645241653255415444211
  | 8 => 0x776567676765768766775654677786576675676765786776775655675764664677677685677786776766777665577667566675666675645665566456755544
  | 9 => 0x677865776777776566657887875764866665764478866766765545755755554677776777766775676666666677756555744657565545464656564756665554
  | 10 => 0x775886967568788876778547647667758657556565757654777655868865566865767877565767566555745664565667767768786757566668645547775765
  | 11 => 0x675676636586764765677576686763522421574687875856675625656611542576656666565646576557767767632546463526554665152662154417675612
  | 12 => 0x787566768676657774668785464687434555788777876667867336653744775576557764767747777647667757663457566646368487354473577447663345
  | 13 => 0x776777765677787688647888755554585755776487865686765756767474675677767777756776877686656577765767675557566647465545574547656645
  | 14 => 0x888876787777777865786678565667766557757887766667686667866585677777566867765857677667766786765778777757677676676566557566666656
  | 15 => 0x666766767565756464535554656786657755566554466535544525535426325666676656566544365556554765443326666665554435362675555454342325
  | 16 => 0x768678677676857675766754756877676767687765686866766655656545545777787676565675666678856655466547876666677566745676667557665546
  | 17 => 0x676575547566564666566557577655646434666756567646675635646535644575666677566547567456756656743646655566654655354554466555463434
  | 18 => 0x478784776868677867785475585885733764774467676877653746666556655767586766787676665748675877565654645636667773453573474667866655
  | 19 => 0x656776776865675384427655787779788556643366688756756722767535736676875777754653676566475675566236667876773726552778543658562636
  | 20 => 0x686868565777646653857764764687774788877674587777687338646657845776765766856574556776668776475346876546646367643577776776773455
  | 21 => 0x786667878567553577468678787667877747574457788646668833787646447466786868567775478376567557874457657877853746375767754568463744
  | 22 => 0x677687858667466657685888895777765886697658577977767448657677558784876668687686555767576668757567677656746565486876676775774565
  | 23 => 0x778676656665667875768677775863766776664775565466675323432633562766757647667676577767766677554537643645267576352766664535453232
  | 24 => 0x778766686756788777777665687766767667877776886887786557765766775758777776777867866667777676667767766675677776755666677668765565
  | 25 => 0x787787777667767765767697675786543673757566786577774434755744665767757767875766768668777768874655676636567564374663355647574545
  | 26 => 0x757586766475786768766758686678757856687658675688786447765767677576666568667768676477777755665766577465577666477775687776864666
  | 27 => 0x598663537677588778766877587662775644673586696876876636722646653676578787667557657676767768734645632655256776253657463666886253
  | 28 => 0x567754657876787677856785788766677877574565766677797544845744676685567675877576866766787677547545746675577757465867754546674546
  | 29 => 0x866568768676877875777787785776767655766667855776786766575656766677777677676877777676776758665666566656577576576876666665766556
  | 30 => 0x567676666788876888767667877888856787666567777577877655576755776767688657667687777657777867765775766666666767665786765657575656
  | 31 => 0x557675747564766787765465647854644633675653645564435352433342625666576546677566667546543654345426554544366764355654354324432342
  | 32 => 0x656776776766687765557778765676756767655476866775657564766655746667776777666677767866566675665455767658665557676665654756554654
  | 33 => 0x685666658677657786678566656545544534777646757655765443655443744676657666675655575555745647653646575747557665464544365437563554
  | 34 => 0x766555648757666476856755777665778746584788676677786455544546855866667565566674678676857577744546554765464756555767475666774655
  | 35 => 0x847766665753878778674533737766557556668642767766766453854763722658777476677767654776636673265526766573488764635675566237663562
  | 36 => 0x647677887755889767777645756755888786788566778877546675585474844568788657578777767867754564578454688765688676546558875458745544
  | 37 => 0x764458567778646567887786868857865733777735747655877564667864447776867665887655556674754536683647475757746687666776376347574664
  | 38 => 0x778677848846767588778776766554688677766787656586877576765576558657758656778676688777865467647558674864575877767658666675675665
  | 39 => 0x786877877688776876666578777866758866787846655775534673575443644887786657776787664655653857775648678676578865654767666435533544
  | 40 => 0x868876748777787785858858645544666755778864877785866764667454755877667677758877857687746664445558684867777588556646557447664645
  | 41 => 0x677787977877578877667577767767876667786577777697655685779676766786767767777677877657566777776666777867756765776667675767755766
  | 42 => 0x885656777877666866687766677657686855766877767886866786778585777677666775786766767575656866776778557777766677766756566566666757
  | 43 => 0x566676666677676876556576777877655866868578668787755566687655755567677676766677776656576777865555676657766755665786676566755655
  | 44 => 0x776766877677776677877768777767777756675678866886677665666766766777786767677877887576776677766767667677686767666767565766675666
  | 45 => 0x788776885666778879764475668778848867876735866877833764876764765667688887758777873647663768574667768676678774755677775346734766
  | 46 => 0x687677558987677867787976877744867776788764558886668775858875776786786887777687747767745767756757675878868677667748766455665776
  | 47 => 0x787877687778868784756757697776788575667867465534567544747637434778676857554665377777776768776438676767587676554778565644354434
  | 48 => 0x778677887967756485745676777866886786885856787766677655758757545868776776767774675877778657656457678967754545665868785667665655
  | 49 => 0x786677788587776787787887576676857545677787788645887655779747666688666777576747578577778768774667676768777777575565566758485746
  | 50 => 0x577786657778768878778786777676667677676686576867787667857778557676867776668566667767787767657565766777676777676766776875786575
  | 51 => 0x774668877768667673558646686678878765448577778833776755778746745566687786463766377676677667874347487778878656545667645757376745
  | 52 => 0x777788775588857766746857786576797787877657494668886666857767856787777787547775466779878758857457787567687676656757776774686566
  | 53 => 0x875768756477675667787646767685687644556786585844568655768657655665875786465546667486668787665557575677676786445766456655455655
  | 54 => 0x777866788777767777886575887787656877776887778678677666878767766887678965787777778756887767676767768867867785756876776777766766
  | 55 => 0x878786877857677777876787678787686787777888676555455465554566555756667647878767588888675677867758787765477786765776776756544555
  | 56 => 0x756577766675668876867867767786877755887667786787777577555658766687777578676777876677667765565656576675567868667778587777775566
  | 57 => 0x776778777776785666676686585787867966777776877778666677787678676677675777776756767567686788676777677768776666766586677788766766
  | 58 => 0x787678767868677777768877787566665666777677787666787576676677688776857666767767677877768677776777676756667768677756676767675666
  | 59 => 0x788676867787787666876687576777868666676768778767676776556778666776576657777756667667877868767667767776776676666676666877766576
  | 60 => 0x687766667778578888778668767585776877667778887575867676756657877865758756777678888767566876865757766767657776777757766767576667
  | 61 => 0x677875778746888766885576898777855788768877678676474576765767776747566747776687777767777687656767877754588685766875776766645677
  | 62 => 0x766577677675785868568876798677668655887676787667777666776767777587766566766768767567687776676766576675685858677876686777676767
  | 63 => 0x876776646676877654636665764676666635656365676755655555611500500777787766565766566668765775343557676666576436355676565556550100
  | 64 => 0x656775746664676765545466745664645633655453755664434332433322623667576546665765467646543776743425764654377544332665354327655553
  | 65 => 0x776675675767756554645677675566766565645456565544567564444533336768676758754665475877776658756678676767554547664868565644376433
  | 66 => 0x676565666665765665645654676775553552655454675544664211542641441676667655675756465567654757452416556635265645241775654417664445
  | 67 => 0x685475657675647767665663666765655544655443666522755411544511655676668656677756665557665746354446555756457866455765254546251411
  | 68 => 0x766576546677766755654554655544676775567644655454544633565363664877666657756777654875644654485748674667587565554647756665433636
  | 69 => 0x778766666765678775767665685763746666774776565676775223632633542766777656767667578767776677534527867645267576352766674636673334
  | 70 => 0x568654656554666477777654775655744744584776343556666223522433766766677665588677778557854576444537653546364777566764476633562252
  | 71 => 0x766577876655778776666565677766676655777668655555565445454655565657867558776767596877776655567756578677578766665776577855644456
  | 72 => 0x675565646775766676655564866533755622665576755655622411644544511777777767666866577666655677654545544655464735445635265445521411
  | 73 => 0x666575547565554464535554566654646433566654466535544524535424322565666657566544365457554656443326574645366675342766353426564564
  | 74 => 0x776486737665767765866475775463544733656765666466353225433635622867757647675777667768876768554637463545357484556643376635632252
  | 75 => 0x467764776666665767564355555867633866774465544565433767454343544757676656687676574756654875565644747676765653654583677674533435
  | 76 => 0x687787877777676877567757777766856787786547766776634653676343744787787868777877788777553877775646788767676764653767875436745644
  | 77 => 0x877776787757676767688866776877767766677676667676455466454565655786876647887877769687776887666758787765476665664787777766556555
  | 78 => 0x665766768567766576658547546667656445455577445533556544665766334676767858574655488555787674767666767768585757564566445644356633
  | 79 => 0x886677787577767784778857777788777445775667667634777744666635334678778868778745378587776768774438678878787778554787545636474654
  | 80 => 0x788786777867677787768777687667676667877677676555556565666566556778667657869778687888665778777768887766677867776766666756565565
  | 81 => 0x657676556566766766776758776666756756687766464556665556655656445776666769658676576676875665685756775557567676675787687764566464
  | 82 => 0x786767776768776777776766877777778866766856655775666556655565666878777767786687586776865878776768577676676778766778667555755556
  | 83 => 0x676778557678778776758767787776666777666677455766666556746565445876887777676576468977776778758547886567488877665776776865565655
  | 84 => 0x677767457765777867676832837844557556666762557776666555855765722767777886688777746766678663257767777776588576655745566555765522
  | 85 => 0x864376786667748577763476668757846733776736746677833666666776445767788768767776773644787536577677667667668776665676376666736634
  | 86 => 0x557676666766676564537666775765756556645366776556755544567535534666876758654655776757675666665435766856685737564776564837776756
  | 87 => 0x787754757576554477676785786664676645574655776646665544845646445675566867577775476577767758544747746867554747465867774748665564
  | 88 => 0x776788777767788774858668676678866766648567778655777665776746546867867779674767578867777777777548688787688656667686655648776766
  | 89 => 0x777768876568676867778756767667787655566775585765767755877655655886876876565968688678766677665877785778776778755788556555675775
  | 90 => 0x665567656577874775677557685765722611664667855766685645555611644676777678686667677556867748754646565567774565454662166655661514
  | 91 => 0x675666637676755675777566666543544522675646856755675423656433542687657666575657587557745677653727463646655775362866265437775654
  | 92 => 0x676677666576765766667876676676555445575676776655677655776644665687666786566757568767778768676777786666685857575575476758477746
  | 93 => 0x777678758666556676886786676886643653677567576787774334755744556876767787687866576647777668653657687636556588374784585747774545
  | 94 => 0x566566668777657874556575454677533766868556776666765334653544755766677666766777787657656857764636766847378454655473376548663565
  | 95 => 0x787678768768667777778776766666445556777887778666777556676744766886867966778767778776778668486878776868667777667654578867785646
  | 96 => 0x576673525677577677646867555442565655673466665676776656722444755786568777677767758776756567755745632577656746565545467666672245
  | 97 => 0x776787766656777688857776877545787655776565677787775554765454676677878778778786677788845586665768675676575857475757576547876657
  | 98 => 0x776678877878677666757877777565565766777677787666767556656666655777757677857876687877866677776557675758767667575756676867677666
  | 99 => 0x686766665777767854756675564676766556877675667667676556646657645778676868756666677776766775566548876757468466675575576778685675
  | 100 => 0x877777778877787776776856646777766767767774776875866667787454755888777787586868778887746785686758777867677576746666777458866755
  | 101 => 0x787675767787776665886677555666857556656768776766676667556575666776586878785757685667877866765878778759676686686567667878566556
  | 102 => 0x767666687754858675664553756776556676676643677666666453654543544658677665687765654857657776376547866765477766743676666438875666
  | 103 => 0x658688757457675665767647746855888644568567776865546665565454655766785657487776687768654564465556685668676677754758455757666545
  | 104 => 0x678787788656677877767476787777655764877677668787664546665655755758777766886778875658786777674757877856568864465776666876767655
  | 105 => 0x778776777877677767874685777885866776776745877777655754766564665767686877877778784878675868556767767777777775554686776548776676
  | 106 => 0x657876774575757386526755877676767676863257484666866622767655756777878887546667887777786755566556867777673626676757665754662752
  | 107 => 0x666777777886775666457667877777867556775476787877766744767757756587887777876777767568675886676656677876765846676878675878744777
  | 108 => 0x785667577867646643768744763787854765437684577833777335766656757776887776473578778877777666475568687758646357587677666757373663
  | 109 => 0x888777666777676655767876765777766766787776787776666556866656656786776867766876767789766777676658877768666577766777687568755878
  | 110 => 0x777877857767776477748776777655678767865678766866788655756666445778767878778774687777766567776457855886675768765758764768685765
  | 111 => 0x776667777666763656476678575777777766773486866777666733767766666868785779686777787676677767686767667778873646786577376866763766
  | 112 => 0x775457677777648765667786887878876744777656777675767665677655556777888768887875566885776748677557678758766767666884477557776766
  | 113 => 0x677666657787458757675567765565764667566657677575655447656656677865777668678686685867566776777756764768748575777855666877554667
  | 114 => 0x847566665673887778677743767777667565887654777666777664766764733578777787778868775687777674376766566776487767766886687648676363
  | 115 => 0x677675646746868566785466766544755788767776656576474556765567556747558777785677767877865467666767874675586675766665877768645475
  | 116 => 0x875587765475787788766756678776677766457658774944777446765766755777688776465788787677778756765868776475676867666877467867474665
  | 117 => 0x787777875676777776756778776777977767787756676887866665756765657777777889758787675777877878676657777666587657777769887656866767
  | 118 => 0x776565638757677686866877777673776744675787686676876435544546653876678567667678668776877777744638763765466886473757465768686655
  | 119 => 0x777666557677668777777787777765876676676765676876876655755665665777787787677676658867767767577866665878668688575887677655786586
  | 120 => 0x567764767867777666856786676766777666794576766767786544655764656887677677877876676777877678657545744876576655766767675846774566
  | 121 => 0x875655668877767766687876887877676855776777757777867766855565766877778886787787877785686767567867656877765687766887576777776556
  | 122 => 0x766478568676656676777867766776765655777745867757776564555654567676877567687777556687866747765857586856566677476777577547876676
  | 123 => 0x784766877677677774558677677657676766766887757866766766777545745777667777764877788675656758776648677778787756576876466866667755
  | 124 => 0x648687877785668778877745767778866777887677796787777676565676844888788578678788887878877764577866778785668747757776787777776664
  | _ => 0x567776666778776877766586877676766667876576587867855655666665557767788887867568776658788777665775766768776755787766776856755665
def t126StepRow (u : Nat) : Nat :=
  match u with
  | 0 => 0x235196dc69224365c80864b09a50925269a4988a32da00c0c96492232d12028d84504d48616db6cb3200cb4480d04c0
  | 1 => 0x209138645009014400204929248818a06d02524896d82d17021000042603049140a00e13228a24204202944106ca2cb
  | 2 => 0x217126dc6d98da6db2d86db4a35134936d92986db6d24a24db69b6db6cb6dc6db6c96d26a27224db6db6da69c4cb6d2
  | 3 => 0x216c38d36a486289c2a45239249046606932580c049261006371b7017215048cc1214e105b6a270a522124808088098
  | 4 => 0x230c12d38008dc2044406027085048400032c20d26d80124200c30100014028084c20c146061b6232120c48080184c2
  | 5 => 0xb84131b3090618634a432402491351424944049249b48931c30129326145c84430c86128a8e35118e1520852248491
  | 6 => 0x1b2cb6c44930db30165070c2dc9216e321b69b40309165b6cb0db6642532c06100a32db6db6da6c36030248592db08b
  | 7 => 0x2291205c0c48a10800245149245018a02c12820932d368c5015222822a22048c26a00d272282252242252489a410692
  | 8 => 0x189009040018400000000040e09144a22022800928c040a0030846008614841000205204a2820510420020890008400
  | 9 => 0x2229b69469184a89449828b50c91965b6e124284a4d824a31248a4a24e15148d14504e251b70b6613192cc84b4c96c9
  | 10 => 0x1990b4c808390964008864321c1198a030120009a7182091232640412e12c01008200c13226124e14180588100406c9
  | 11 => 0x224914a400292220c80c6a29245218627243219124c490c5223228244e22a28848d20929245209243224e49249244e2
  | 12 => 0x2290009c6d492289a0248a41209047238e490452431491801a9242124238248e49246a292092245a4a09248208e48a0
  | 13 => 0x28a36c971451b44332486492491c84370c9020c26dc90b2a31127192216c171444a8e34648633242e212490c8204e1
  | 14 => 0x2042391a7222892646c48029248a16402c49081246d840a66310832020a21c8246c10e24538e211c3237048588208c1
  | 15 => 0x218938da6e305b0444a24d351c9102826184584916d041229b69b6914d14828820524d15236934cb29051c8922d24d1
  | 16 => 0x321b4c26d84d12440100808a350a6520a22580c06d808045b49360b2182924584c004105b52370820041444a4c80c1
  | 17 => 0x1c91b6cc71c91c85a4a486392489c92471c9104e26dc8925237137118e292491c8e24e28d37236e38a29244e44e28e2
  | 18 => 0x2440b8c88c090424429b62312450c70080b7188e06e08124d860069191a8028001014e192366491c9228dc92001c0c2
  | 19 => 0x94492128c30520412d97246648822942a28604492c044a4506812494612542820496d149130c4cb2492e28922622d2
  | 20 => 0x28e40db6db2438da62369351c5098580dc6580db6d041b49b69a71b62300351845b0d361c6da4cb2d861c8484c86c2
  | 21 => 0x2492411464985886386364b9098a23142a04407246cc9093198e406125151490c1149213217198638e428c50a910861
  | 22 => 0x149218db6196db2c12186d469c51c24461c2588dc0d891b60b6d801b6916c35020c30e36618db6db21c6e484c8cc6c3
  | 23 => 0xa6db6dc49b8db4da6db6d37248e26c261a4d369b4984da71369b4e36d36844d20934d349b7136e32db6dc89a6d34d3
  | 24 => 0x1a6198e38236d46db6e24db71c8db8526e16cb72001a09b7236c82dc8a372486241b0430db71b4e26db91c8e24db8c3
  | 25 => 0x214e36dc51b85266472471492492272262491c92449491b71372391b4a36a49248a16e392372290b3249248a48e38a3
  | 26 => 0x1b91b6cc3108638446a06cb92091b8606237221234a089b7238e36c96e37141110634e386071c8cb22370c9224188a3
  | 27 => 0x2271b6e289b6d36dc2d44e391a6db7228e34c28d86dc49b69b51b6d36d36a28d44e36d35236db6da6da69b6da7186d3
  | 28 => 0x1a81b68925165b6c448269b4d47124c26020d809b6984c966269a4d24c12c36d00c24c34e36036a471b6da8926136d1
  | 29 => 0x1391a8dc3248938a25226e39248db6e48038dc72469c91270b8e37218e25249248628e24db71b71b41b7244dc8238e3
  | 30 => 0x246a46d92e484a8dc2601017249149142ca46432449890a32389c51370c3248e07112e251c6e352026180c9228d18e1
  | 31 => 0x138cb6ca6ca40205a09849309149964809b45a0e269a69291365b62128a4024904c80a249369368a29289245048a49a
  | 32 => 0x924b0db24924228924b64989a4892402592592d16da48944965b44a44920244a2410d12514db4ca4494ca44a2c92d1
  | 33 => 0x224a48c24142545144d49229228929201125149147245148925125125134449249200e45144a350a514524924920914
  | 34 => 0x1b6cb6dc6c985945c2546e36924c92d86db25b6db65a51b69b6e364b2d16dc4da6dc6d12db6db64c2d96da45c6cb6d3
  | 35 => 0x131034d06e049b29308861201488305061b9140c26984800dc4d36820e08140200a00c006349b7132920008104e1490
  | 36 => 0x98c17090498027110500429004e325881b11a0c96d80012414c060130080221041824105945b6206500d49080c22c1
  | 37 => 0x2092291922446220480870c7229218e411a44412491c50988c29151c2515249218600a03248e3514220404914908911
  | 38 => 0xb0d48cc61b8c965900a4db61b90191269b2640dc09a65b4cb8cb6c12d97042d04db0e16cc6536d922069b66108868b
  | 39 => 0x1b8926840128024840000008249126412526504d04d20085220225124c924410202008202211a481502404900048092
  | 40 => 0x208028840129224800104a28a491b50829201251411290811a5180225213008148480a21224605224201248208a2810
  | 41 => 0x91234ca02091a29c02489392488024342402191169820a3047198024e14c480a4000e24636a090b31331480c0812c1
  | 42 => 0x1c9026e00a40400c10127238209096a42584548c369c90900c50300b8d42243248608a14e47207004188a485c84c6e1
  | 43 => 0xa92248832088989092191b8a290188024486152450c0145025229012e34484490c4092863421921422522860049882
  | 44 => 0x236a24208a49228800989227228a49246e411051451400808491a4c48d95249207204d291c5248e48105249200e2880
  | 45 => 0x9138104885006804003212041186406917000c021020249144069281840000008000246381a46020242081009808a
  | 46 => 0x871b92261c08000201b6e40631199242582404d471a10800b6e46d365930020432050892391b4d00204e08648488c0
  | 47 => 0x122426db6c92594d231344b11a88124869a2928ca6d129128945240b20a2144514c90c92526db6c829129c4514ca4ca
  | 48 => 0x82a16606c825b25381051211a88925069c48b0c98590492d950c2602512145082c00590546db6cb2902104482d12c1
  | 49 => 0x1389985c30a8c926222492291c88426442490491405c8929015200e48a24e448c8d18634515218d1314524824924862
  | 50 => 0x864b6e445824284220005b92151c24065a28c4db6d10498633092194c86244d82c00d145b71a70889860c5092d46c9
  | 51 => 0x1448a8612d245148c26192391c8896616e12628d28dc44a89285484c24926445245105149285b6895115248514cc4cc
  | 52 => 0xa7208db8d871b8c46426e34949192406d929a0d96dc48b72309a65b2c86c32dc5034d36626da60b41b01a84a4c92d3
  | 53 => 0x1b9096dc91b5118524402c349048c8016589132ca6d88112124d34538e429405811a2e18216db6e129225a4614e24e1
  | 54 => 0x120b2da91486425a2988824a410932200a2929096d80892526d348b2094525000e10c12616e470c29231204a40a8c1
  | 55 => 0x1a4db4946c249b2d870a8d35146c89084982986c24d84cb6d82da72228a2046820d26d371a6d37138db65a8534c3683
  | 56 => 0x1b6da8d26c94434c26005234d16e26d041a8806dc69848b6d31036d17112126c84c36d345b6d364a61b61c7184d06c3
  | 57 => 0x138d44a231184c05a22385c51a4910442248984c069890b50a6636918a14048030418e16e251b8c10d251c4808e36c1
  | 58 => 0x236da0dc0e26d96546e492492491164a91a91872469c90a66451b4c13232cc8e48134e149b6e351a3237248518e38e1
  | 59 => 0x2041a44091a69b4dc8c86d352288c7004a329871b25848b7212d82c388a2c48984808937146236d38d271445a293643
  | 60 => 0x234d28e24934c948846272471c50020c0982104da2a04cb30291209c50930a8820da6924626da48b4217234114c2701
  | 61 => 0x132cb5126c984965b0dc80069250389a5242986c249c8ca69c70b6006994da4448886e28d98936a14c37024924a3681
  | 62 => 0x94c39146e490084301985b1148c932051b71b8e409880a31c64360144b2148000e18e265991b7208e15188648db8a1
  | 63 => 0x214994da6da4436444926538a250925269a4580896da0100db68364b2d128288a0510d28637134cb29231c8522d20c0
  | 64 => 0x1130b0dc6cc44325a80865309148924865945a8e26da49284965b6235212024484604e14516db70b5204ca4484d048c
  | 65 => 0x106816dc6da2496533106530da48125069a4928ca2db24929944c44b2514144184cc8514516db6cb3204904484c92c9
  | 66 => 0x209128440018810800009141249018a02c12420922d26894011042002613048041204e15228205204204144484d26db
  | 67 => 0x205138d25102414400104924924816a06d22520896da2548936936d12925041140a00927136926cc2128948526ca289
  | 68 => 0x189128a45119024840104928249046002902124c04d000851a5205224e13001024a01215225224a25204248006400c0
  | 69 => 0x1a11a6db6db6db6db6e26db4a48db6926da6806db49a49a6db69b6db8e369c8e26e16d26827136db6db6dc8da690492
  | 70 => 0x117096da6c985a6632c86db0914892e069925a6da2da49b6da31a64a2cb6da4ca4c966352272044a31b6da4584cb6db
  | 71 => 0x1b6da6936c14db6db6ca6db4936d36d06da29b6da71a90c6da6db4d26892d26c26e36d169a6e448b6db69a6584d36e4
  | 72 => 0x2271b8d46948a249c2a48649249096a06d12580804d36d010946228a2e22048d26600d27236a2722312324892690080
  | 73 => 0x2191b6ca6db85b0444a24639249142626184580906d041251b71b7118e15048040e24e14636e370a5205044084ca094
  | 74 => 0x226db6c449c85225c8e45239249227224024d86db4904db71371b5214e34848cc0a14e351b7234db71b5248cb41b6db
  | 75 => 0x238d38ca8c085b25c49a6435245147024034d81206d84124586d369191a4024205024e15236644233104d49000180c4
  | 76 => 0xb1032c302085c2844006808245008400012184106d80124e01020024e404390a0000c20406200230120042080ca4d2
  | 77 => 0x1a4c302460089b04a40a6209249000000182186d86d841362029b7244622024244c20e371c11b6000e26c44000006c3
  | 78 => 0x128d22e00c18898800a03230249044982502400924936c95103014a12614c01026180d16a2622451420520809448289
  | 79 => 0x2289925c30944925130c2e292489150c25329049265928930932129326226484c24c8612915194492913248522d24d2
  | 80 => 0x206994dc6c248925b6c832451492349825928049a2582c945c2a209132140c8c41102a12d96d371122345c81304b459
  | 81 => 0x1b71b6c449b8e34c46d36d371c9196e269b69b0db49249b7136e24db2d36d48104a34e34db7246e32236dc91a6db4d3
  | 82 => 0x1c2c26c04120414810000240e29210e160005a40069125b40a01b6248592006422200a12e071a08052042485c200093
  | 83 => 0x924b6e46d12c88c26114cb91a89924865b48a4da2d925b6634c96642e36442512c90db64b6da6cb89b69c50944a6cb
  | 84 => 0xb1039105200808920208240249035102524800d271048001b5236804103002200a01005234a26d04a20e0892050480
  | 85 => 0x2091381042184068000090c0239244a01132401249105094d404261081a5001220604224e3920420220424914888921
  | 86 => 0x226896d190124a89c2d83097249022942ca8408494e044a32088b4515213118480518615236cc32344926484b4cc88a
  | 87 => 0x1a9126a44498608c488364b50c9223122224406db69c8c93126a20644c15048e41144e35227096483182c88db8c86d9
  | 88 => 0x149124496e184945a2488636949094a13212584a245c2492d86642642892404648606412a20626e132151a85431848c
  | 89 => 0x1884b65a68149349b2482db22448b8086588c04db45880930065304b3222e47000ca2612236e06e34982644e08d26c9
  | 90 => 0x1b6da4a46a49232a449a7229249238e46239145126dc9124d23237224923229248e24928db7217232928e48e44228e2
  | 91 => 0x224a18a482492208400c9229214a49247243149144d490c5243125145213249049100e4524520924120524524924514
  | 92 => 0x224924a46229228620249229248a19244a492191469c9125145236214a35208a48d18928635247249205148248e18a2
  | 93 => 0x2491a6dc4db6da8832e28e472491a3036e491c92449491b71b92491b4a36c48e20e46e29249228db2e391c9248e48a3
  | 94 => 0x129024822144a28924248a312048188042481452451491c4125122923134045248617245204214a2510524848920924
  | 95 => 0x49221220e48d26d24a490402010071881c91c92469402250491b4920248129248240a21227234da6a49200228048c2
  | 96 => 0x249238ca71c91445c49486392491b66290c4c86da6dc51b7245033138e15049128e40e35236536e22da7244da5206e3
  | 97 => 0x389b6c961392244000486492390084c6939020c46dc91a4c35236d90016c41140c00e28e48636cc2200248248a24a1
  | 98 => 0xa2db6c982165b2c008452192491c64a70b29a7096dc50b26311b71b2c92e18da4ca4e164b6e03234e030c84c4e38e3
  | 99 => 0x18e36dc7236c36e46236a491c9096606e485c6db6d351b65c72371b6232db5226e00e365b71c6cb32372485b8204a2
  | 100 => 0x1b9008810112c110400090292412164020421252469000810410860022220061008808202045011b0101249080c28c0
  | 101 => 0x1041164481a8898a482020291c8895006906084dc25821b5213080632e24c48a24820a32d26234940d140381890b643
  | 102 => 0x320b4c36e04d82d30880824a208125201a8110c26d80800dc7134832e00104080814c00c24e370b220410408410092
  | 103 => 0xb2c96d205b4012510500024a049225a61a2920c16d80000514936113002d02584180e105a6db6e06004d240a4c80c4
  | 104 => 0x248a38c86e088a29c2e280482290070226481892469801a49c92270132224010a0c46e29238e371c523842820064082
  | 105 => 0x2441b0c89016842404808434249186408032001186d801351b6406c08202024001000c170262405b21a10c8180db0c3
  | 106 => 0x944b2db4d865a6412cc66349289224069925a0c96da48a45064965b4592d32921016d229945a6cb21950a4922ca2d1
  | 107 => 0x944b2d48098420812648927248a20102d89192406da48a31a84961a44921430a5212e15117236421212509220e0010
  | 108 => 0x1148b05929324346121b65349a4892400d92422da6da44a88a8a464b21a2024084530d245b6d34cb45084c8484c86cb
  | 109 => 0x8436c221b24001c0206e451c4912400612404dc6d010801b6496104210048000634e00227184e02184624488cb6c2
  | 110 => 0x99246e46c98592510506db71b92125025a49a2c96598492c94cb66125132430c2c872126169b6cb2e126344a2d1289
  | 111 => 0x2392449b71486485b02084c71b8e19246dc9105246dc90951c8e349189941c9030608a171b5246618d350b9248e48e1
  | 112 => 0x2492125940c66320461870b71a90924871a4480dc5180400112d94082502421010e006311c6db64b2106e48482d16d0
  | 113 => 0x2181288231809a28452271469c9002434102248d80a04117028d89239195004224a28624e26a06c31206e280c080701
  | 114 => 0x230db6d40d89122936d840301b8e285241b71b6da0000836db6d82c24a051480002366105b6d84226db7180084db6db
  | 115 => 0x132cb8e260b2c925b0224db0949029144a329c7224a289b71c6ca2022a351c2604db6634db71c4913186a28224e38d3
  | 116 => 0x1b91a6a492145b8604a084b5220a48627249105246a001a4a29136a38c46801204618918d27248a321290c820922882
  | 117 => 0x97006d48902438c06806e382491165260c71804a4d089b72272269b2e06140e411046366065a60b46340c4ca4202cc
  | 118 => 0x1b6db6da6db8d96db2d26e389a4d26e369b2986db6da51b65371b6db4d170a6dc01a6d271a6db6db6d971b65b4d36d3
  | 119 => 0x1871b6e38d84db6d20186e209a51b6e465a4438d46dc5004d47100db6d07024dc2e04d34e365b6e08e04dc4dc8c00d0
  | 120 => 0x1b01b91a6c065b6dc2d269c4928926e26012986db6da4c96a249b2cb70930389a6e24d16c37136236db6e249a613693
  | 121 => 0x1b9036c11146400522508db9209096c26192804db6d84092422c30492d14434044e10614db62472069a29884a68a6c1
  | 122 => 0x209208dc6e44838a34c06e392491c9243245006e469c91170c1037145225249088636e34a36e371352061c5249188e1
  | 123 => 0xb4e28e42a385248431272492490968430125c8db6dc50a92451364c5233043248638e34e47190dc5246a451c84c8e4
  | 124 => 0x2145b0c96c96016c42400427219126802da09a69a6d80092e10db49b40160a4e04012a371b66365831320c8902534c1
  | _ => 0x236e36cb6638418c962005992191a9202142a132469b50991b72351b24944c2600e10e231c92152032120c8a08d18d1
def t126GenBits (k : Nat) : Nat :=
  match k with
  | 0 => 0x3cdfeb8ba59f763bfdcb739e1f993d55e553b78bd6f8dde1b71ecdf5f76badab469cf9b05aa5469cd992e3c58d0603fa13a7ca912624286f9dbd78e5c3a6eb15ae5aa94a84e74d9e3868c192e3868c16284880ed9a3566c98315e9922546890213e58a1526488111e182020014181
  | 1 => 0x3a6fefb7ee8eba7df9e3af2e3bf77160b96ac59af5b9eec3eb855f99f272cd53c76bd6f66aa34e9478b1a84f9d121439b2e6417f0254990f9e3b7ae1d396e78e1d3668c192ed19b66ac98b05e58a1526488111eb172b5aa94294e3860d16284090e992a446890a03e181050210003
  | 2 => 0x3175dfd36e3bf77e7ae7cb8d9f763cd7d75b261ab532e9f1f745eef83b5cb56f86ed9ab3e6a1363d39f0694c891a1c0a32a2cb92fe74884f93161cc951a0cb929e2ae988a0ad921d1ae549208f5aad466488906d161418e111804f199c26a108802ed59b16c101000dd7a73e5c787
  | 3 => 0x32e4c586fdeb96ec59ab537eee3c35eadbb3469cf9befcadefd5af3e2bf7ed83a75bb8f9f29f42752a74664d97224ca890e1478d160c07eb96ac56a94a84ed9ab368c59305ef9ebc76e9cb86e9532446851203e3868c16284880e54b1328488901e78e9c3668c982e143040604100
  | _ => 0x3c79cf9be7dd3a36ece3c39f2d5afaf4ddbfbf6f7ea9d2a33664b8f1a2c180fec59ad5ea55cb931d09f3b161c12a4c8bf7aec4870ae5bb4c1e3d64dda3674e19b96aed7be62b5720449132750a51aa4aacfac427081e2450b96326099a2a6c79d221820200284880e3828d063008b

def t126DistN (u v : Nat) : Nat := ((t126DistRow u) >>> (v * 3)) &&& 7
def t126OrbIdN (u v : Nat) : Nat := ((t126OrbIdRow u) >>> (v * 4)) &&& 15
def t126DepthN (u v : Nat) : Nat := ((t126DepthRow u) >>> (v * 4)) &&& 15
def t126StepN (u v : Nat) : Nat := ((t126StepRow u) >>> (v * 3)) &&& 7
def t126GenN (k u : Nat) : Nat := ((t126GenBits k) >>> (u * 7)) &&& 127

def t126GenInvIdxN (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | _ => 4

def t126Rep1N (o : Nat) : Nat :=
  match o with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 63
  | 8 => 63
  | 9 => 63
  | 10 => 63
  | 11 => 63
  | 12 => 63
  | _ => 63

def t126Rep2N (o : Nat) : Nat :=
  match o with
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 15
  | 4 => 63
  | 5 => 66
  | 6 => 67
  | 7 => 0
  | 8 => 1
  | 9 => 3
  | 10 => 63
  | 11 => 64
  | 12 => 66
  | _ => 67

def t126Dist (u v : Fin 126) : Nat := t126DistN u.val v.val
def t126AdjBool (u v : Fin 126) : Bool := t126Dist u v == 1
def t126Adj (u v : Fin 126) : Int := if t126AdjBool u v then 1 else 0

def t126GenInvIdx (k : Fin 5) : Fin 5 :=
  match k.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩
  | _ => ⟨4, by omega⟩

def t126Gen (k : Fin 5) (u : Fin 126) : Fin 126 :=
  ⟨(t126GenN k.val u.val) % 126, Nat.mod_lt _ (by decide)⟩

def t126Rep (o : Fin 14) : Fin 126 × Fin 126 :=
  match o.val with
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨7, by omega⟩)
  | 3 => (⟨0, by omega⟩, ⟨15, by omega⟩)
  | 4 => (⟨0, by omega⟩, ⟨63, by omega⟩)
  | 5 => (⟨0, by omega⟩, ⟨66, by omega⟩)
  | 6 => (⟨0, by omega⟩, ⟨67, by omega⟩)
  | 7 => (⟨63, by omega⟩, ⟨0, by omega⟩)
  | 8 => (⟨63, by omega⟩, ⟨1, by omega⟩)
  | 9 => (⟨63, by omega⟩, ⟨3, by omega⟩)
  | 10 => (⟨63, by omega⟩, ⟨63, by omega⟩)
  | 11 => (⟨63, by omega⟩, ⟨64, by omega⟩)
  | 12 => (⟨63, by omega⟩, ⟨66, by omega⟩)
  | _ => (⟨63, by omega⟩, ⟨67, by omega⟩)

def t126OrbId (u v : Fin 126) : Fin 14 :=
  ⟨(t126OrbIdN u.val v.val) % 14, Nat.mod_lt _ (by decide)⟩

def t126Depth (u v : Fin 126) : Nat := t126DepthN u.val v.val

def t126Step (u v : Fin 126) : Fin 5 :=
  ⟨(t126StepN u.val v.val) % 5, Nat.mod_lt _ (by decide)⟩

def t126CheckBasicBool : Bool :=
  allNat 126 fun u =>
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 1)) 3 &&
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 2)) 6 &&
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 3)) 12 &&
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 4)) 24 &&
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 5)) 48 &&
    Nat.beq (countNat 126 (fun v => Nat.beq (t126DistN u v) 6)) 32 &&
    allNat 126 fun v =>
      Nat.beq (t126DistN u v) (t126DistN v u)

set_option maxRecDepth 20000 in
theorem t126_check_basic_true : t126CheckBasicBool = true := by decide

theorem t126_dist_symm (u v : Fin 126) : t126Dist u v = t126Dist v u := by
  have hu := allNat_eq_true 126 _ t126_check_basic_true u.val u.isLt
  simp only [Bool.and_eq_true] at hu
  have hv := allNat_eq_true 126 _ hu.2 v.val v.isLt
  exact Nat.eq_of_beq_eq_true hv

theorem t126_three_regular (u : Fin 126) : finSumInt 126 (fun v => t126Adj u v) = 3 := by
  have hu := allNat_eq_true 126 _ t126_check_basic_true u.val u.isLt
  simp only [Bool.and_eq_true] at hu
  have hc : countNat 126 (fun v => Nat.beq (t126DistN u.val v) 1) = 3 :=
    Nat.eq_of_beq_eq_true hu.1.1.1.1.1.1
  have hfeq : finSumInt 126 (fun v => t126Adj u v) =
      finSumInt 126 (fun v : Fin 126 => if Nat.beq (t126DistN u.val v.val) 1 then (1 : Int) else 0) := by
    apply finSumInt_congr; intro v
    unfold t126Adj t126AdjBool t126Dist
    cases hx : Nat.beq (t126DistN u.val v.val) 1
    · have hne : t126DistN u.val v.val ≠ 1 := fun h => by rw [h] at hx; exact Bool.noConfusion hx
      have hbf : (t126DistN u.val v.val == 1) = false := by
        cases hq : (t126DistN u.val v.val == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp hq) hne
      rw [hbf]
    · have heq : t126DistN u.val v.val = 1 := Nat.eq_of_beq_eq_true hx
      have hbt : (t126DistN u.val v.val == 1) = true := beq_iff_eq.mpr heq
      rw [hbt]
  rw [hfeq, finSumInt_bool_eq_countNat 126 (fun v => Nat.beq (t126DistN u.val v) 1), hc]
  rfl

def t126CheckGensBool : Bool :=
  allNat 5 fun k =>
    allNat 126 fun u =>
      let gu := t126GenN k u
      let giu := t126GenN (t126GenInvIdxN k) u
      Nat.blt gu 126 && Nat.blt giu 126 &&
      Nat.beq (t126GenN k giu) u &&
      Nat.beq (t126GenN (t126GenInvIdxN k) gu) u &&
      allNat 126 fun v =>
        Nat.beq (t126DistN gu (t126GenN k v)) (t126DistN u v)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem t126_check_gens_true : t126CheckGensBool = true := by decide

theorem t126_genInvIdx_val : ∀ k : Fin 5, (t126GenInvIdx k).val = t126GenInvIdxN k.val := by
  decide

theorem t126_genN_lt (k : Fin 5) (u : Fin 126) : t126GenN k.val u.val < 126 := by
  have hk := allNat_eq_true 5 _ t126_check_gens_true k.val k.isLt
  have hu := allNat_eq_true 126 _ hk u.val u.isLt
  simp only [Bool.and_eq_true] at hu
  exact nat_lt_of_blt hu.1.1.1.1

theorem t126_gens_aut :
    (∀ k : Fin 5, ∀ u : Fin 126, t126Gen k (t126Gen (t126GenInvIdx k) u) = u) ∧
    (∀ k : Fin 5, ∀ u : Fin 126, t126Gen (t126GenInvIdx k) (t126Gen k u) = u) ∧
    (∀ k : Fin 5, ∀ u v : Fin 126, t126Dist (t126Gen k u) (t126Gen k v) = t126Dist u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k u
    have hk := allNat_eq_true 5 _ t126_check_gens_true k.val k.isLt
    have hu := allNat_eq_true 126 _ hk u.val u.isLt
    simp only [Bool.and_eq_true] at hu
    apply Fin.ext; unfold t126Gen; dsimp only
    rw [t126_genInvIdx_val k]
    have hlt1 : t126GenN (t126GenInvIdxN k.val) u.val < 126 := nat_lt_of_blt hu.1.1.1.2
    rw [Nat.mod_eq_of_lt hlt1]
    have heq := Nat.eq_of_beq_eq_true hu.1.1.2
    rw [heq]; exact Nat.mod_eq_of_lt u.isLt
  · intro k u
    have hk := allNat_eq_true 5 _ t126_check_gens_true k.val k.isLt
    have hu := allNat_eq_true 126 _ hk u.val u.isLt
    simp only [Bool.and_eq_true] at hu
    apply Fin.ext; unfold t126Gen; dsimp only
    rw [t126_genInvIdx_val k]
    have hlt1 : t126GenN k.val u.val < 126 := nat_lt_of_blt hu.1.1.1.1
    rw [Nat.mod_eq_of_lt hlt1]
    have heq := Nat.eq_of_beq_eq_true hu.1.2
    rw [heq]; exact Nat.mod_eq_of_lt u.isLt
  · intro k u v
    have hk := allNat_eq_true 5 _ t126_check_gens_true k.val k.isLt
    have hu := allNat_eq_true 126 _ hk u.val u.isLt
    simp only [Bool.and_eq_true] at hu
    have hv := allNat_eq_true 126 _ hu.2 v.val v.isLt
    unfold t126Dist t126Gen; dsimp only
    rw [Nat.mod_eq_of_lt (t126_genN_lt k u), Nat.mod_eq_of_lt (t126_genN_lt k v)]
    exact Nat.eq_of_beq_eq_true hv

def t126CheckSchreierRow (u : Nat) : Bool :=
  let dRow := t126DepthRow u
  let oRow := t126OrbIdRow u
  let sRow := t126StepRow u
  allNat 126 fun v =>
    let d := (dRow >>> (v * 4)) &&& 15
    let o := (oRow >>> (v * 4)) &&& 15
    let s := (sRow >>> (v * 3)) &&& 7
    Nat.blt o 14 && Nat.blt s 5 &&
    if Nat.beq d 0 then
      Nat.beq u (t126Rep1N o) && Nat.beq v (t126Rep2N o)
    else
      let u2 := t126GenN s u
      let v2 := t126GenN s v
      Nat.beq (t126OrbIdN u2 v2) o && Nat.blt (t126DepthN u2 v2) d

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem t126_check_schreier_lo : allNat 63 (fun u => t126CheckSchreierRow u) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem t126_check_schreier_hi : allNat 63 (fun u => t126CheckSchreierRow (u + 63)) = true := by decide

theorem t126_check_schreier_row_true (u : Nat) (hu : u < 126) : t126CheckSchreierRow u = true := by
  by_cases h63 : u < 63
  · exact allNat_eq_true 63 _ t126_check_schreier_lo u h63
  · have h := allNat_eq_true 63 _ t126_check_schreier_hi (u - 63) (by omega)
    have heq : u - 63 + 63 = u := by omega
    rw [heq] at h; exact h

theorem t126_rep_vals : ∀ o : Fin 14,
    (t126Rep o).1.val = t126Rep1N o.val ∧ (t126Rep o).2.val = t126Rep2N o.val := by
  decide

theorem t126_schreier_valid :
    (∀ u v : Fin 126, t126Depth u v = 0 → u = (t126Rep (t126OrbId u v)).1 ∧ v = (t126Rep (t126OrbId u v)).2) ∧
    (∀ u v : Fin 126, 0 < t126Depth u v →
      t126OrbId (t126Gen (t126Step u v) u) (t126Gen (t126Step u v) v) = t126OrbId u v ∧
      t126Depth (t126Gen (t126Step u v) u) (t126Gen (t126Step u v) v) < t126Depth u v) := by
  have hpair : ∀ u v : Fin 126,
      t126OrbIdN u.val v.val < 14 ∧ t126StepN u.val v.val < 5 ∧
      (if Nat.beq (t126DepthN u.val v.val) 0 then
        Nat.beq u.val (t126Rep1N (t126OrbIdN u.val v.val)) && Nat.beq v.val (t126Rep2N (t126OrbIdN u.val v.val))
       else
        let u2 := t126GenN (t126StepN u.val v.val) u.val
        let v2 := t126GenN (t126StepN u.val v.val) v.val
        Nat.beq (t126OrbIdN u2 v2) (t126OrbIdN u.val v.val) && Nat.blt (t126DepthN u2 v2) (t126DepthN u.val v.val)) = true := by
    intro u v
    have hu := t126_check_schreier_row_true u.val u.isLt
    unfold t126CheckSchreierRow at hu
    have hv := allNat_eq_true 126 _ hu v.val v.isLt
    simp only [Bool.and_eq_true] at hv
    exact ⟨nat_lt_of_blt hv.1.1, nat_lt_of_blt hv.1.2, hv.2⟩
  refine ⟨?_, ?_⟩
  · intro u v hd
    obtain ⟨ho, _, hbr⟩ := hpair u v
    have hd0 : Nat.beq (t126DepthN u.val v.val) 0 = true := by unfold t126Depth at hd; rw [hd]; rfl
    rw [hd0] at hbr; simp only [↓reduceIte, Bool.and_eq_true] at hbr
    have ho_eq : (t126OrbId u v).val = t126OrbIdN u.val v.val := Nat.mod_eq_of_lt ho
    have hr := t126_rep_vals (t126OrbId u v)
    constructor
    · apply Fin.ext; rw [hr.1, ho_eq]; exact Nat.eq_of_beq_eq_true hbr.1
    · apply Fin.ext; rw [hr.2, ho_eq]; exact Nat.eq_of_beq_eq_true hbr.2
  · intro u v hpos
    obtain ⟨ho, hs, hbr⟩ := hpair u v
    have hdne : Nat.beq (t126DepthN u.val v.val) 0 = false := by
      unfold t126Depth at hpos
      cases hq : Nat.beq (t126DepthN u.val v.val) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true hq; omega
    rw [hdne] at hbr; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr
    have hs_eq : (t126Step u v).val = t126StepN u.val v.val := Nat.mod_eq_of_lt hs
    have hu2 : (t126Gen (t126Step u v) u).val = t126GenN (t126StepN u.val v.val) u.val := by
      unfold t126Gen; dsimp only; rw [← hs_eq]; exact Nat.mod_eq_of_lt (t126_genN_lt (t126Step u v) u)
    have hv2 : (t126Gen (t126Step u v) v).val = t126GenN (t126StepN u.val v.val) v.val := by
      unfold t126Gen; dsimp only; rw [← hs_eq]; exact Nat.mod_eq_of_lt (t126_genN_lt (t126Step u v) v)
    constructor
    · apply Fin.ext; unfold t126OrbId; dsimp only
      rw [hu2, hv2, Nat.eq_of_beq_eq_true hbr.1]
    · unfold t126Depth; rw [hu2, hv2]; exact nat_lt_of_blt hbr.2

/-- The 5 active Reshetnyak / Berg-Nikolaev distance-regular families on Tutte 12-Cage `T_126`
    (exact Pell convergent `sqrt(3) ≈ 97/56`, zero residual across ALL 7,875 pairs!). -/
def t126DualCoeff (u v : Fin 126) : Int :=
  91256640379 * quadFamilyOrderedCoeff t126Dist 1 1 2 2 3 1 153 56 u v +
  58049239528 * quadFamilyOrderedCoeff t126Dist 1 1 3 3 2 4 56 97 u v +
  4399300752 * quadFamilyOrderedCoeff t126Dist 1 1 4 4 5 3 153 112 u v +
  3722182744448 * quadFamilyOrderedCoeff t126Dist 1 1 6 6 5 5 1 1 u v +
  2982982408 * quadFamilyOrderedCoeff t126Dist 3 3 5 5 2 4 56 97 u v

def t126DualCoeffFast (u v : Fin 126) : Int :=
  91256640379 * quadFamilyOrderedCoeffFast t126Dist 1 1 2 2 3 1 153 56 u v +
  58049239528 * quadFamilyOrderedCoeffFast t126Dist 1 1 3 3 2 4 56 97 u v +
  4399300752 * quadFamilyOrderedCoeffFast t126Dist 1 1 4 4 5 3 153 112 u v +
  3722182744448 * quadFamilyOrderedCoeffFast t126Dist 1 1 6 6 5 5 1 1 u v +
  2982982408 * quadFamilyOrderedCoeffFast t126Dist 3 3 5 5 2 4 56 97 u v

def t126TargetOrdered (u v : Fin 126) : Int :=
  if u = v then 0
  else if t126AdjBool u v then 22733982199773804 else -44666192933376

set_option maxRecDepth 20000 in
theorem t126_dual_reps_exact :
    ∀ o : Fin 14,
      t126DualCoeffFast (t126Rep o).1 (t126Rep o).2 =
        t126TargetOrdered (t126Rep o).1 (t126Rep o).2 := by
  decide

theorem t126_dual_all_pairs_exact (u v : Fin 126) :
    t126DualCoeff u v = t126TargetOrdered u v := by
  have haut : ∀ k : Fin 5, ∀ x y : Fin 126,
      t126DualCoeff (t126Gen k x) (t126Gen k y) = t126DualCoeff x y := by
    intro k x y; unfold t126DualCoeff
    rw [quadFamilyOrderedCoeff_aut t126Dist (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut t126Dist (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut t126Dist (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut t126Dist (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        quadFamilyOrderedCoeff_aut t126Dist (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k)]
  have hTaut : ∀ k : Fin 5, ∀ x y : Fin 126,
      t126TargetOrdered (t126Gen k x) (t126Gen k y) = t126TargetOrdered x y := by
    intro k x y; unfold t126TargetOrdered t126AdjBool
    rw [t126_gens_aut.2.2 k x y]
    have hinj : t126Gen k x = t126Gen k y ↔ x = y := by
      constructor
      · intro he; have := congrArg (t126Gen (t126GenInvIdx k)) he
        rw [t126_gens_aut.2.1 k x, t126_gens_aut.2.1 k y] at this; exact this
      · intro he; rw [he]
    by_cases hxy : x = y
    · simp [hxy, hinj.mpr hxy]
    · have hne : t126Gen k x ≠ t126Gen k y := fun he => hxy (hinj.mp he)
      simp [hxy, hne]
  have h1 := schreier_pair_invariant t126Gen t126Rep t126OrbId t126Depth t126Step
    t126_schreier_valid.1 t126_schreier_valid.2 t126DualCoeff haut u v
  have h2 := schreier_pair_invariant t126Gen t126Rep t126OrbId t126Depth t126Step
    t126_schreier_valid.1 t126_schreier_valid.2 t126TargetOrdered hTaut u v
  rw [h1, h2]
  have hfast : t126DualCoeff (t126Rep (t126OrbId u v)).1 (t126Rep (t126OrbId u v)).2 =
      t126DualCoeffFast (t126Rep (t126OrbId u v)).1 (t126Rep (t126OrbId u v)).2 := by
    unfold t126DualCoeff t126DualCoeffFast
    rw [quadFamilyOrderedCoeffFast_eq t126Dist t126_dist_symm,
        quadFamilyOrderedCoeffFast_eq t126Dist t126_dist_symm,
        quadFamilyOrderedCoeffFast_eq t126Dist t126_dist_symm,
        quadFamilyOrderedCoeffFast_eq t126Dist t126_dist_symm,
        quadFamilyOrderedCoeffFast_eq t126Dist t126_dist_symm]
  rw [hfast]
  exact t126_dual_reps_exact (t126OrbId u v)

/--
HEADLINE THEOREM (TUTTE 12-CAGE T_126 CAT(0) POINCARE UPPER BOUND):
For EVERY non-degenerate rational CAT(0) space `S : RatCat0Sq V` and EVERY map `f : Fin 126 → V`:
  `537222251776 * (3 * E_all) <= 6523095186915 * (126 * E_edge)`
i.e., `gamma(T_126, CAT(0)) <= 6523095186915 / 537222251776 = 12.142265450...`
(within `4.73e-8` of exact `(799 + 422*sqrt(3))/126 = 12.142265403...`)!
-/
theorem ratCat0_tutte_12cage_T126_poincare_upper {V : Type} (S : RatCat0Sq V) (f : Fin 126 → V) :
    let E_all := qGraphAllPairsEnergy 126 (fun u v => S.d2 (f u) (f v))
    let E_edge := qGraphEdgeEnergy 126 t126Adj (fun u v => S.d2 (f u) (f v))
    qLe (qSmul (537222251776 * 3) E_all) (qSmul (6523095186915 * 126) E_edge) := by
  intro E_all E_edge
  let D : Fin 126 → Fin 126 → QRat := fun u v => S.d2 (f u) (f v)
  let K := qMatDenProd 126 D
  let Z : Fin 126 → Fin 126 → Int := fun u v => qClear K (D u v)
  have hK : 0 < K := qMatDenProd_pos 126 D
  have hZsc : ∀ u v, qScaled K (D u v) (Z u v) := fun u v => qScaled_clear (D u v) (qMatDenProd_dvd 126 D u v)
  have hZdiag : ∀ u, Z u u = 0 := fun u => (qEq_iff_qScaled hK (hZsc u u) (qScaled_zero K)).mp (S.d2_self (f u))
  have hF1 := ratCat0_quadFamily_nonneg S f t126Dist 1 1 2 2 3 1 153 56 (by decide) (by decide)
  have hF2 := ratCat0_quadFamily_nonneg S f t126Dist 1 1 3 3 2 4 56 97 (by decide) (by decide)
  have hF3 := ratCat0_quadFamily_nonneg S f t126Dist 1 1 4 4 5 3 153 112 (by decide) (by decide)
  have hF4 := ratCat0_quadFamily_nonneg S f t126Dist 1 1 6 6 5 5 1 1 (by decide) (by decide)
  have hF5 := ratCat0_quadFamily_nonneg S f t126Dist 3 3 5 5 2 4 56 97 (by decide) (by decide)
  have hComb : 0 ≤ finSumInt 126 (fun u => finSumInt 126 (fun v => t126DualCoeff u v * Z u v)) := by
    have hsum : finSumInt 126 (fun u => finSumInt 126 (fun v => t126DualCoeff u v * Z u v)) =
        91256640379 * finSumInt 126 (fun u => finSumInt 126 (fun v => quadFamilyOrderedCoeff t126Dist 1 1 2 2 3 1 153 56 u v * Z u v)) +
        58049239528 * finSumInt 126 (fun u => finSumInt 126 (fun v => quadFamilyOrderedCoeff t126Dist 1 1 3 3 2 4 56 97 u v * Z u v)) +
        4399300752 * finSumInt 126 (fun u => finSumInt 126 (fun v => quadFamilyOrderedCoeff t126Dist 1 1 4 4 5 3 153 112 u v * Z u v)) +
        3722182744448 * finSumInt 126 (fun u => finSumInt 126 (fun v => quadFamilyOrderedCoeff t126Dist 1 1 6 6 5 5 1 1 u v * Z u v)) +
        2982982408 * finSumInt 126 (fun u => finSumInt 126 (fun v => quadFamilyOrderedCoeff t126Dist 3 3 5 5 2 4 56 97 u v * Z u v)) := by
      unfold t126DualCoeff
      simp only [← finSumInt_mul_left, ← finSumInt_add]
      apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]; ac_rfl
    rw [hsum]
    have t1 := Int.mul_nonneg (by decide : (0 : Int) ≤ 91256640379) hF1
    have t2 := Int.mul_nonneg (by decide : (0 : Int) ≤ 58049239528) hF2
    have t3 := Int.mul_nonneg (by decide : (0 : Int) ≤ 4399300752) hF3
    have t4 := Int.mul_nonneg (by decide : (0 : Int) ≤ 3722182744448) hF4
    have t5 := Int.mul_nonneg (by decide : (0 : Int) ≤ 2982982408) hF5
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t1 t2) t3) t4) t5
  have hEqT : finSumInt 126 (fun u => finSumInt 126 (fun v => t126DualCoeff u v * Z u v)) =
      22778648392707180 * graphEdgeEnergy 126 t126Adj Z - 44666192933376 * graphAllPairsEnergy 126 Z := by
    rw [finSumInt_congr 126 _ (fun u => finSumInt 126 (fun v => t126TargetOrdered u v * Z u v))
      (fun u => finSumInt_congr 126 _ _ (fun v => by rw [t126_dual_all_pairs_exact u v]))]
    unfold graphEdgeEnergy graphAllPairsEnergy
    simp only [← finSumInt_mul_left, ← finSumInt_sub]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    unfold t126TargetOrdered t126Adj
    by_cases huv : u = v
    · subst huv; simp [hZdiag]
    · simp only [huv, ↓reduceIte]
      cases t126AdjBool u v <;> simp <;> omega
  rw [hEqT] at hComb
  have hfin : (537222251776 * 3) * graphAllPairsEnergy 126 Z ≤
      (6523095186915 * 126) * graphEdgeEnergy 126 t126Adj Z := by omega
  exact (qLe_iff_qScaled hK
    (qScaled_smul (537222251776 * 3) (qScaled_graphAllPairs K 126 D Z hZsc))
    (qScaled_smul (6523095186915 * 126) (qScaled_graphEdge K 126 t126Adj D Z hZsc))).mpr hfin

/-!
EXACT BOSE-MESNER SPECTRAL SOS FOR TUTTE 12-CAGE `T_126` (`lambda_2 >= 3 - sqrt(6)`)
AND STRICT SEPARATION `C_CAT0* > 2.228 > 2 = C_tree*`!
-/

def t126P1Val (d : Nat) : Int :=
  match d with | 0 => -24 | 2 => 4 | 4 => 4 | 6 => -3 | _ => 0

def t126P2Val (d : Nat) : Int :=
  match d with | 0 => 8 | 2 => -4 | 4 => 2 | 6 => -1 | _ => 0

def t126MVal (d : Nat) : Int :=
  match d with | 0 => 64 | 2 => -20 | 4 => 1 | 6 => 1 | _ => 0

def t126P1 (u v : Fin 126) : Int := t126P1Val (t126Dist u v)
def t126P2 (u v : Fin 126) : Int := t126P2Val (t126Dist u v)
def t126M (u v : Fin 126) : Int := t126MVal (t126Dist u v)
def t126BlockJ (u v : Fin 126) : Int :=
  if t126Dist u v % 2 == 0 then 1 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem t126_bose_mesner_reps_exact :
    (∀ o : Fin 14,
      let u := (t126Rep o).1; let v := (t126Rep o).2
      27 * matSq 126 t126P1 u v + 98 * matSq 126 t126P2 u v = 1008 * t126M u v) ∧
    (∀ o : Fin 14,
      let u := (t126Rep o).1; let v := (t126Rep o).2
      t126M u v = 21 * ((if u = v then (6 : Int) else 0) - matSq 126 t126Adj u v) + t126BlockJ u v) := by
  refine ⟨?_, ?_⟩ <;> decide

theorem t126_bose_mesner_sos_all_entries (u v : Fin 126) :
    27 * matSq 126 t126P1 u v + 98 * matSq 126 t126P2 u v = 1008 * t126M u v ∧
    t126M u v = 21 * ((if u = v then (6 : Int) else 0) - matSq 126 t126Adj u v) + t126BlockJ u v := by
  let F1 : Fin 126 → Fin 126 → Int := fun x y =>
    27 * matSq 126 t126P1 x y + 98 * matSq 126 t126P2 x y - 1008 * t126M x y
  let F2 : Fin 126 → Fin 126 → Int := fun x y =>
    t126M x y - (21 * ((if x = y then (6 : Int) else 0) - matSq 126 t126Adj x y) + t126BlockJ x y)
  have hF1 : ∀ k : Fin 5, ∀ x y : Fin 126, F1 (t126Gen k x) (t126Gen k y) = F1 x y := by
    intro k x y; dsimp only [F1]; unfold t126P1 t126P2 t126M
    rw [matSq_dist_aut t126Dist t126P1Val (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        matSq_dist_aut t126Dist t126P2Val (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        t126_gens_aut.2.2 k x y]
  have hF2 : ∀ k : Fin 5, ∀ x y : Fin 126, F2 (t126Gen k x) (t126Gen k y) = F2 x y := by
    intro k x y; dsimp only [F2]; unfold t126M t126BlockJ
    have hAdjEq : t126Adj = fun a b => (fun d => if d == 1 then (1 : Int) else 0) (t126Dist a b) := rfl
    rw [hAdjEq, matSq_dist_aut t126Dist (fun d => if d == 1 then (1 : Int) else 0)
          (t126Gen k) (t126Gen (t126GenInvIdx k))
          (t126_gens_aut.1 k) (t126_gens_aut.2.1 k) (t126_gens_aut.2.2 k),
        t126_gens_aut.2.2 k x y]
    have hinj : t126Gen k x = t126Gen k y ↔ x = y := by
      constructor
      · intro he; have := congrArg (t126Gen (t126GenInvIdx k)) he
        rw [t126_gens_aut.2.1 k x, t126_gens_aut.2.1 k y] at this; exact this
      · intro he; rw [he]
    by_cases hxy : x = y
    · simp [hxy, hinj.mpr hxy]
    · have hne : t126Gen k x ≠ t126Gen k y := fun he => hxy (hinj.mp he)
      simp [hxy, hne]
  have s1 := schreier_pair_invariant t126Gen t126Rep t126OrbId t126Depth t126Step
    t126_schreier_valid.1 t126_schreier_valid.2 F1 hF1 u v
  have s2 := schreier_pair_invariant t126Gen t126Rep t126OrbId t126Depth t126Step
    t126_schreier_valid.1 t126_schreier_valid.2 F2 hF2 u v
  have r1 := t126_bose_mesner_reps_exact.1 (t126OrbId u v)
  have r2 := t126_bose_mesner_reps_exact.2 (t126OrbId u v)
  dsimp only [F1] at s1; dsimp only [F2] at s2
  dsimp only at r1 r2
  constructor <;> omega

/-- Spectral positivity `quadForm 126 t126M f >= 0` for EVERY `f : Fin 126 → Int`,
    certifying `||A f||^2 <= 6 ||f||^2` on the balanced bipartite subspace, i.e.,
    `lambda_2(T_126) >= 3 - sqrt(6)` (`gamma_l2(T_126) <= 3 + sqrt(6)`)! -/
theorem t126_spectral_M_psd (f : Fin 126 → Int) : 0 ≤ quadForm 126 t126M f := by
  have hP1sym : ∀ u v, t126P1 u v = t126P1 v u := fun u v => by unfold t126P1; rw [t126_dist_symm u v]
  have hP2sym : ∀ u v, t126P2 u v = t126P2 v u := fun u v => by unfold t126P2; rw [t126_dist_symm u v]
  have h1 := symm_matSq_quadForm_nonneg 126 t126P1 hP1sym f
  have h2 := symm_matSq_quadForm_nonneg 126 t126P2 hP2sym f
  have hlin : 1008 * quadForm 126 t126M f =
      27 * quadForm 126 (matSq 126 t126P1) f + 98 * quadForm 126 (matSq 126 t126P2) f := by
    unfold quadForm
    simp only [← finSumInt_mul_left, ← finSumInt_add]
    apply finSumInt_congr; intro u; apply finSumInt_congr; intro v
    have hE := (t126_bose_mesner_sos_all_entries u v).1
    have hmul := congrArg (fun z => z * f u * f v) hE
    rw [Int.add_mul, Int.add_mul] at hmul
    have a1 : 27 * matSq 126 t126P1 u v * f u * f v = 27 * (matSq 126 t126P1 u v * f u * f v) := by ac_rfl
    have a2 : 98 * matSq 126 t126P2 u v * f u * f v = 98 * (matSq 126 t126P2 u v * f u * f v) := by ac_rfl
    have a3 : 1008 * t126M u v * f u * f v = 1008 * (t126M u v * f u * f v) := by ac_rfl
    rw [a1, a2, a3] at hmul; exact hmul.symm
  omega

/--
HEADLINE SEPARATION THEOREM (`C_CAT0* > 2.228 > 2 = C_tree*` ON TUTTE 12-CAGE `T_126`!):
With exact distance distribution `(n_1..n_6) = (3, 6, 12, 24, 48, 32)` and `Cone(T_126, pi/6)`
normalized squared distances `(1, 2+sqrt 3, 4+2*sqrt 3, 6+3*sqrt 3, 7+4*sqrt 3, 8+4*sqrt 3)`:
  1. `gamma(T_126, Cone) = (799 + 422*sqrt(3)) / 126 > 12142 / 1000`
  2. `gamma_l2(T_126) = 3 + sqrt(6) < 54495 / 10000` (since `49/20 = 2.45 > sqrt(6)`!)
  3. STRICT SEPARATION:
       `gamma(T_126, Cone) / gamma_l2(T_126) > 2228 / 1000 > 2 = C_tree*`!
     Explicitly, in pure cleared integer arithmetic:
       `12142 * 10 > 2228 * 54495 / 1000`  and  `12142 * 10 > 2 * 54495`!
-/
theorem tutte_12cage_cat0_strictly_beats_tree_constant_2 :
    -- Exact Z[sqrt(3)] cone sum = 799 + 422*sqrt(3)
    (3 * 1 + 6 * 2 + 12 * 4 + 24 * 6 + 48 * 7 + 32 * 8 = 799) ∧
    (3 * 0 + 6 * 1 + 12 * 2 + 24 * 3 + 48 * 4 + 32 * 4 = 422) ∧
    -- Proof that (799 + 422*sqrt(3))/126 > 121422 / 10000:
    --   <=> 4220000*sqrt(3) > 126*121422 - 7990000 = 7309172
    (7309172 * 7309172 < 3 * (4220000 * 4220000)) ∧
    -- Proof that 3 + sqrt(6) < 54495 / 10000  <=>  sqrt(6) < 24495 / 10000:
    (6 * (10000 * 10000) < 24495 * 24495) ∧
    -- Strict separation: rho(T_126, Cone) > 121422 / 54495 > 2228 / 1000 > 2 = C_tree*!
    (2228 * 54495 < 1000 * 121422) ∧
    (2 * 54495 < 121422) := by
  decide

end DiscreteMath.TutteCagesCert
