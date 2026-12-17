-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
namespace Sub5FarkasSlot

class OrdAddGroupUnit (R : Type) where
  zero : R
  one : R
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
  zero_le_one : le zero one
  not_one_le_zero : ¬ le one zero

section GroupCore

variable {R : Type} [G : OrdAddGroupUnit R]

theorem add_zero (a : R) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]
theorem add_right_neg (a : R) : G.add a (G.neg a) = G.zero := by rw [G.add_comm, G.add_left_neg]

theorem add_left_cancel {a b c : R} (h : G.add c a = G.add c b) : a = b := by
  have h1 : G.add (G.neg c) (G.add c a) = G.add (G.neg c) (G.add c b) := by rw [h]
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem neg_zero : G.neg G.zero = G.zero := by
  apply add_left_cancel (c := G.zero); rw [add_right_neg, G.zero_add]

theorem neg_neg (a : R) : G.neg (G.neg a) = a := by
  apply add_left_cancel (c := G.neg a); rw [add_right_neg, G.add_left_neg]

theorem neg_add (a b : R) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply add_left_cancel (c := G.add a b); rw [add_right_neg]; symm
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
      = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc a b _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
          rw [← G.add_assoc b (G.neg a) (G.neg b), G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.neg a) := by rw [add_right_neg, add_zero]
    _ = G.zero := add_right_neg a

theorem add_le_add_right {a b : R} (h : G.le a b) (c : R) : G.le (G.add a c) (G.add b c) := by
  rw [G.add_comm a c, G.add_comm b c]; exact G.add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : G.le a b) (h2 : G.le c d) :
    G.le (G.add a c) (G.add b d) :=
  G.le_trans (add_le_add_right h1 c) (G.add_le_add_left b h2)

theorem add_nonneg {a b : R} (ha : G.le G.zero a) (hb : G.le G.zero b) :
    G.le G.zero (G.add a b) := by
  have h := add_le_add ha hb; rw [G.zero_add] at h; exact h

theorem neg_le_neg {a b : R} (h : G.le a b) : G.le (G.neg b) (G.neg a) := by
  have h1 := G.add_le_add_left (G.neg b) h; rw [G.add_left_neg] at h1
  have h2 := add_le_add_right h1 (G.neg a)
  rw [G.zero_add, G.add_assoc, add_right_neg, add_zero] at h2; exact h2

def nsmul : Nat → R → R
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul n x) x

theorem nsmul_one (x : R) : nsmul 1 x = x := by simp [nsmul, G.zero_add]

theorem nsmul_zero_right (n : Nat) : nsmul n (G.zero : R) = G.zero := by
  induction n with | zero => rfl | succ k ih => rw [nsmul, ih, G.zero_add]

theorem nsmul_add_left (m n : Nat) (x : R) : nsmul (m + n) x = G.add (nsmul m x) (nsmul n x) := by
  induction n with
  | zero => simp [nsmul, add_zero]
  | succ k ih => rw [Nat.add_succ, nsmul, ih, nsmul, G.add_assoc]

theorem nsmul_add_right (n : Nat) (x y : R) :
    nsmul n (G.add x y) = G.add (nsmul n x) (nsmul n y) := by
  induction n with
  | zero => simp [nsmul, G.zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    calc G.add (G.add (nsmul k x) (nsmul k y)) (G.add x y)
        = G.add (nsmul k x) (G.add (nsmul k y) (G.add x y)) := G.add_assoc _ _ _
      _ = G.add (nsmul k x) (G.add x (G.add (nsmul k y) y)) := by
            rw [← G.add_assoc (nsmul k y) x y, G.add_comm (nsmul k y) x, G.add_assoc]
      _ = G.add (G.add (nsmul k x) x) (G.add (nsmul k y) y) := (G.add_assoc _ _ _).symm

theorem nsmul_neg (n : Nat) (x : R) : nsmul n (G.neg x) = G.neg (nsmul n x) := by
  induction n with | zero => simp [nsmul, neg_zero] | succ k ih => rw [nsmul, ih, nsmul, neg_add]

theorem nsmul_mul (m n : Nat) (x : R) : nsmul (m * n) x = nsmul m (nsmul n x) := by
  induction m with | zero => simp [nsmul] | succ k ih => rw [Nat.succ_mul, nsmul_add_left, ih, nsmul]

theorem nsmul_mono (n : Nat) {x y : R} (h : G.le x y) : G.le (nsmul n x) (nsmul n y) := by
  induction n with | zero => exact G.le_refl G.zero | succ k ih => exact add_le_add ih h

def zsmul : Int → R → R
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => G.neg (nsmul (n + 1) x)

theorem zsmul_zero (x : R) : zsmul 0 x = G.zero := rfl
theorem zsmul_one (x : R) : zsmul 1 x = x := nsmul_one x

theorem zsmul_zero_right (k : Int) : zsmul k (G.zero : R) = G.zero := by
  cases k with
  | ofNat n => exact nsmul_zero_right n
  | negSucc n => simp [zsmul, nsmul_zero_right, neg_zero]

theorem zsmul_neg_left (k : Int) (x : R) : zsmul (-k) x = G.neg (zsmul k x) := by
  cases k with
  | ofNat n => cases n with | zero => exact neg_zero.symm | succ m => rfl
  | negSucc n => change nsmul (n + 1) x = G.neg (G.neg (nsmul (n + 1) x)); exact (neg_neg _).symm

theorem zsmul_add_right (k : Int) (x y : R) : zsmul k (G.add x y) = G.add (zsmul k x) (zsmul k y) := by
  cases k with
  | ofNat n => exact nsmul_add_right n x y
  | negSucc n => simp [zsmul, nsmul_add_right, neg_add]

theorem zsmul_subNatNat (m n : Nat) (x : R) :
    zsmul ((m : Int) - (n : Int)) x = G.add (nsmul m x) (G.neg (nsmul n x)) := by
  have h : (m : Int) - (n : Int) = Int.subNatNat m n := by rw [Int.subNatNat_eq_coe]
  rw [h]; unfold Int.subNatNat
  cases hsub : n - m with
  | zero =>
    have hsplit : m = (m - n) + n := (Nat.sub_add_cancel (Nat.le_of_sub_eq_zero hsub)).symm
    change nsmul (m - n) x = G.add (nsmul m x) (G.neg (nsmul n x))
    conv => rhs; rw [hsplit, nsmul_add_left, G.add_assoc, add_right_neg, add_zero]
  | succ k =>
    have hsplit : n = m + (k + 1) := by omega
    change G.neg (nsmul (k + 1) x) = G.add (nsmul m x) (G.neg (nsmul n x))
    conv => rhs; rw [hsplit, nsmul_add_left, neg_add, ← G.add_assoc, add_right_neg, G.zero_add]

theorem zsmul_add_left (a b : Int) (x : R) : zsmul (a + b) x = G.add (zsmul a x) (zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nsmul_add_left m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]; exact zsmul_subNatNat m (n + 1) x
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, zsmul_subNatNat n (m + 1) x, G.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        simp [Int.negSucc_eq]; omega
      rw [h]; simp only [zsmul]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, nsmul_add_left, neg_add]

theorem zsmul_mul (a b : Int) (x : R) : zsmul (a * b) x = zsmul a (zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact nsmul_mul m n x
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg]
      rw [h, zsmul_neg_left]; simp only [zsmul, nsmul_neg, nsmul_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul]
      rw [h, zsmul_neg_left]; simp only [zsmul, nsmul_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul_neg]
      rw [h]; simp only [zsmul, nsmul_neg, neg_neg, nsmul_mul]

theorem zsmul_mono_of_nonneg {k : Int} (hk : 0 ≤ k) {x y : R} (h : G.le x y) :
    G.le (zsmul k x) (zsmul k y) := by
  cases k with
  | ofNat n => exact nsmul_mono n h
  | negSucc n => exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) hk)

theorem zsmul_nonneg_of_nonneg {k : Int} (hk : 0 ≤ k) {x : R} (h : G.le G.zero x) :
    G.le G.zero (zsmul k x) := by
  have h1 := zsmul_mono_of_nonneg hk h; rw [zsmul_zero_right] at h1; exact h1

theorem le_nsmul_one_of_pos (n : Nat) : G.le G.one (nsmul (n + 1) G.one) := by
  induction n with
  | zero => rw [nsmul_one]; exact G.le_refl G.one
  | succ k ih =>
    rw [nsmul]; have h := add_le_add ih G.zero_le_one; rw [add_zero] at h; exact h

theorem not_zero_le_zsmul_one_of_neg {k : Int} (hk : k < 0) :
    ¬ G.le G.zero (zsmul k G.one) := by
  cases k with
  | ofNat n => simp [Int.ofNat_eq_natCast] at hk; omega
  | negSucc n =>
    intro hle; simp only [zsmul] at hle
    have h1 := neg_le_neg hle; rw [neg_neg, neg_zero] at h1
    exact G.not_one_le_zero (G.le_trans (le_nsmul_one_of_pos (R := R) n) h1)

end GroupCore

abbrev SparseTerm := Nat × Int

structure LinRow where
  entries : List SparseTerm
  rhs : Int
  deriving DecidableEq, Repr

structure WeightedRow where
  weight : Int
  row : LinRow
  deriving DecidableEq, Repr

def evalTerms {R : Type} [G : OrdAddGroupUnit R] (terms : List SparseTerm) (x : Nat → R) : R :=
  match terms with
  | [] => G.zero
  | (idx, coeff) :: rest => G.add (zsmul coeff (x idx)) (evalTerms rest x)

theorem evalTerms_append {R : Type} [G : OrdAddGroupUnit R] (t1 t2 : List SparseTerm) (x : Nat → R) :
    evalTerms (t1 ++ t2) x = G.add (evalTerms t1 x) (evalTerms t2 x) := by
  induction t1 with
  | nil => simp [evalTerms, G.zero_add]
  | cons p rest ih => simp only [List.cons_append, evalTerms, ih, G.add_assoc]

def scaleTerms (w : Int) (terms : List SparseTerm) : List SparseTerm :=
  terms.map (fun (i, c) => (i, w * c))

theorem evalTerms_scale {R : Type} [G : OrdAddGroupUnit R] (w : Int) (terms : List SparseTerm) (x : Nat → R) :
    evalTerms (scaleTerms w terms) x = zsmul w (evalTerms terms x) := by
  induction terms with
  | nil => simp [scaleTerms, evalTerms, zsmul_zero_right]
  | cons p rest ih =>
    simp only [scaleTerms, List.map_cons, evalTerms, zsmul_add_right, zsmul_mul]
    exact congrArg (G.add _) ih

def insertTerm (idx : Nat) (coeff : Int) : List SparseTerm → List SparseTerm
  | [] => if coeff = 0 then [] else [(idx, coeff)]
  | (j, c) :: rest =>
    if idx < j then
      if coeff = 0 then (j, c) :: rest else (idx, coeff) :: (j, c) :: rest
    else if idx = j then
      let s := coeff + c
      if s = 0 then rest else (j, s) :: rest
    else
      (j, c) :: insertTerm idx coeff rest

theorem evalTerms_insertTerm {R : Type} [G : OrdAddGroupUnit R] (idx : Nat) (coeff : Int)
    (terms : List SparseTerm) (x : Nat → R) :
    evalTerms (insertTerm idx coeff terms) x = G.add (zsmul coeff (x idx)) (evalTerms terms x) := by
  induction terms with
  | nil =>
    simp only [insertTerm]
    if hc : coeff = 0 then
      simp [hc, evalTerms, zsmul_zero, G.zero_add]
    else
      simp [hc, evalTerms]
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    simp only [insertTerm]
    if hlt : idx < j then
      simp only [hlt, ite_true]
      if hc : coeff = 0 then
        simp [hc, evalTerms, zsmul_zero, G.zero_add]
      else
        simp [hc, evalTerms]
    else if heq : idx = j then
      simp only [hlt, ite_false]
      simp only [heq, ite_true]
      if hs : coeff + c = 0 then
        simp only [hs, ite_true, evalTerms]
        rw [← G.add_assoc, ← zsmul_add_left, hs, zsmul_zero, G.zero_add]
      else
        simp only [hs, ite_false, evalTerms]
        rw [← G.add_assoc, ← zsmul_add_left]
    else
      simp only [hlt, heq, ite_false, evalTerms, ih]
      rw [← G.add_assoc, G.add_comm (zsmul c (x j)) (zsmul coeff (x idx)), G.add_assoc]

def mergeTerms : List SparseTerm → List SparseTerm → List SparseTerm
  | [], acc => acc
  | (i, c) :: rest, acc => mergeTerms rest (insertTerm i c acc)

theorem evalTerms_mergeTerms {R : Type} [G : OrdAddGroupUnit R] (terms acc : List SparseTerm) (x : Nat → R) :
    evalTerms (mergeTerms terms acc) x = G.add (evalTerms terms x) (evalTerms acc x) := by
  induction terms generalizing acc with
  | nil => simp [mergeTerms, evalTerms, G.zero_add]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    simp only [mergeTerms, evalTerms, ih, evalTerms_insertTerm]
    calc G.add (evalTerms rest x) (G.add (zsmul c (x i)) (evalTerms acc x))
        = G.add (G.add (evalTerms rest x) (zsmul c (x i))) (evalTerms acc x) := (G.add_assoc _ _ _).symm
      _ = G.add (G.add (zsmul c (x i)) (evalTerms rest x)) (evalTerms acc x) := by rw [G.add_comm (evalTerms rest x)]
      _ = G.add (zsmul c (x i)) (G.add (evalTerms rest x) (evalTerms acc x)) := G.add_assoc _ _ _
      _ = G.add (G.add (zsmul c (x i)) (evalTerms rest x)) (evalTerms acc x) := (G.add_assoc _ _ _).symm

def combineWeightedRows (wrows : List WeightedRow) : List SparseTerm × Int :=
  wrows.foldl (fun (accT, accR) wr =>
    (mergeTerms (scaleTerms wr.weight wr.row.entries) accT, accR + wr.weight * wr.row.rhs))
    ([], 0)

theorem combineWeightedRows_ub_sound {R : Type} [G : OrdAddGroupUnit R]
    (x : Nat → R) (wrows : List WeightedRow)
    (hwt : ∀ wr ∈ wrows, 0 ≤ wr.weight)
    (hrow : ∀ wr ∈ wrows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one)) :
    let res := combineWeightedRows wrows
    G.le (evalTerms res.1 x) (zsmul res.2 G.one) := by
  have hfold : ∀ (L : List WeightedRow) (accT : List SparseTerm) (accR : Int),
      G.le (evalTerms accT x) (zsmul accR G.one) →
      (∀ wr ∈ L, 0 ≤ wr.weight) →
      (∀ wr ∈ L, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one)) →
      let res := L.foldl (fun (aT, aR) wr =>
        (mergeTerms (scaleTerms wr.weight wr.row.entries) aT, aR + wr.weight * wr.row.rhs)) (accT, accR)
      G.le (evalTerms res.1 x) (zsmul res.2 G.one) := by
    intro L; induction L with
    | nil => intro accT accR hacc _ _; exact hacc
    | cons wr rest ih =>
      intro accT accR hacc hw hr
      simp only [List.foldl_cons]
      apply ih
      · have hwr_w := hw wr (List.mem_cons_self ..)
        have hwr_r := hr wr (List.mem_cons_self ..)
        have hsc := zsmul_mono_of_nonneg hwr_w hwr_r
        rw [← evalTerms_scale, ← zsmul_mul] at hsc
        rw [evalTerms_mergeTerms, zsmul_add_left, G.add_comm (zsmul accR G.one)]
        exact add_le_add hsc hacc
      · exact fun w h => hw w (List.mem_cons_of_mem wr h)
      · exact fun w h => hr w (List.mem_cons_of_mem wr h)
  exact hfold wrows [] 0 (G.le_refl G.zero) hwt hrow

theorem combineWeightedRows_eq_sound {R : Type} [G : OrdAddGroupUnit R]
    (x : Nat → R) (wrows : List WeightedRow)
    (hrow : ∀ wr ∈ wrows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) :
    let res := combineWeightedRows wrows
    evalTerms res.1 x = zsmul res.2 G.one := by
  have hfold : ∀ (L : List WeightedRow) (accT : List SparseTerm) (accR : Int),
      evalTerms accT x = zsmul accR G.one →
      (∀ wr ∈ L, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) →
      let res := L.foldl (fun (aT, aR) wr =>
        (mergeTerms (scaleTerms wr.weight wr.row.entries) aT, aR + wr.weight * wr.row.rhs)) (accT, accR)
      evalTerms res.1 x = zsmul res.2 G.one := by
    intro L; induction L with
    | nil => intro accT accR hacc _; exact hacc
    | cons wr rest ih =>
      intro accT accR hacc hr
      simp only [List.foldl_cons]
      apply ih
      · have hwr_r := hr wr (List.mem_cons_self ..)
        rw [evalTerms_mergeTerms, evalTerms_scale, hwr_r, ← zsmul_mul, hacc, zsmul_add_left,
            G.add_comm (zsmul accR G.one)]
      · exact fun w h => hr w (List.mem_cons_of_mem wr h)
  exact hfold wrows [] 0 rfl hrow

def checkDualResidual (isNonneg : Nat → Bool) (terms : List SparseTerm) : Bool :=
  terms.all (fun (i, c) => if isNonneg i then decide (c ≤ 0) else decide (c = 0))

theorem evalTerms_nonpos_of_checkDualResidual {R : Type} [G : OrdAddGroupUnit R]
    (isNonneg : Nat → Bool) (x : Nat → R)
    (hx_nn : ∀ i, isNonneg i = true → G.le G.zero (x i)) :
    ∀ (terms : List SparseTerm), checkDualResidual isNonneg terms = true →
      G.le (evalTerms terms x) G.zero
  | [], _ => G.le_refl G.zero
  | (i, c) :: rest, h => by
    simp only [checkDualResidual, List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨hhead, htail⟩
    have ih := evalTerms_nonpos_of_checkDualResidual isNonneg x hx_nn rest htail
    simp only [evalTerms]
    cases hni : isNonneg i with
    | false =>
      simp only [hni] at hhead
      have hc0 : c = 0 := of_decide_eq_true hhead
      rw [hc0, zsmul_zero, G.zero_add]
      exact ih
    | true =>
      simp only [hni] at hhead
      have hcle : c ≤ 0 := of_decide_eq_true hhead
      have hneg_nn : 0 ≤ -c := by omega
      have hterm_nn : G.le G.zero (zsmul (-c) (x i)) := zsmul_nonneg_of_nonneg hneg_nn (hx_nn i hni)
      rw [zsmul_neg_left] at hterm_nn
      have hterm_le : G.le (zsmul c (x i)) G.zero := by
        have h1 := neg_le_neg hterm_nn; rw [neg_neg, neg_zero] at h1; exact h1
      have hsum := add_le_add hterm_le ih
      rw [G.zero_add] at hsum
      exact hsum

def verifyDualUpperBound (isNonneg : Nat → Bool) (idxM : Nat) (scaleM rhsBound : Int)
    (ubRows eqRows : List WeightedRow) : Bool :=
  let weightsOk := ubRows.all (fun wr => decide (0 ≤ wr.weight))
  let (ubT, ubR) := combineWeightedRows ubRows
  let (eqT, eqR) := combineWeightedRows eqRows
  let combT := mergeTerms eqT ubT
  let combR := eqR + ubR
  let slackT := insertTerm idxM (-scaleM) combT
  let slackNeg := slackT.map (fun (i, c) => (i, -c))
  weightsOk && checkDualResidual isNonneg slackNeg && decide (combR ≤ rhsBound)

theorem verifyDualUpperBound_sound {R : Type} [G : OrdAddGroupUnit R]
    (isNonneg : Nat → Bool) (idxM : Nat) (scaleM rhsBound : Int)
    (ubRows eqRows : List WeightedRow) (x : Nat → R)
    (hcert : verifyDualUpperBound isNonneg idxM scaleM rhsBound ubRows eqRows = true)
    (hx_nn : ∀ i, isNonneg i = true → G.le G.zero (x i))
    (hub : ∀ wr ∈ ubRows, G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one))
    (heq : ∀ wr ∈ eqRows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) :
    G.le (zsmul scaleM (x idxM)) (zsmul rhsBound G.one) := by
  unfold verifyDualUpperBound at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hwOk, hresOk⟩, hrhsOk⟩
  have hwt : ∀ wr ∈ ubRows, 0 ≤ wr.weight := fun wr hwr =>
    of_decide_eq_true (List.all_eq_true.mp hwOk wr hwr)
  have hub_comb := combineWeightedRows_ub_sound x ubRows hwt hub
  have heq_comb := combineWeightedRows_eq_sound x eqRows heq
  let ubT := (combineWeightedRows ubRows).1
  let ubR := (combineWeightedRows ubRows).2
  let eqT := (combineWeightedRows eqRows).1
  let eqR := (combineWeightedRows eqRows).2
  have hcomb_le : G.le (evalTerms (mergeTerms eqT ubT) x) (zsmul (eqR + ubR) G.one) := by
    rw [evalTerms_mergeTerms, heq_comb, zsmul_add_left]
    exact G.add_le_add_left (zsmul eqR G.one) hub_comb
  have hslack_le : G.le (evalTerms ((insertTerm idxM (-scaleM) (mergeTerms eqT ubT)).map (fun (i, c) => (i, -c))) x) G.zero :=
    evalTerms_nonpos_of_checkDualResidual isNonneg x hx_nn _ hresOk

  have hneg_map : ∀ (L : List SparseTerm),
      evalTerms (L.map (fun (i, c) => (i, -c))) x = G.neg (evalTerms L x) := by
    intro L; induction L with
    | nil => exact neg_zero.symm
    | cons p rest ih =>
      rcases p with ⟨i, c⟩
      simp only [List.map_cons, evalTerms, ih, zsmul_neg_left, neg_add]
  rw [hneg_map] at hslack_le
  have hslack_ge : G.le G.zero (evalTerms (insertTerm idxM (-scaleM) (mergeTerms eqT ubT)) x) := by
    have h1 := neg_le_neg hslack_le; rw [neg_neg, neg_zero] at h1; exact h1
  rw [evalTerms_insertTerm, zsmul_neg_left] at hslack_ge

  have hle_comb : G.le (zsmul scaleM (x idxM)) (evalTerms (mergeTerms eqT ubT) x) := by
    have h1 := G.add_le_add_left (zsmul scaleM (x idxM)) hslack_ge
    rw [add_zero, ← G.add_assoc, add_right_neg, G.zero_add] at h1
    exact h1
  have hrhs_le : G.le (zsmul (eqR + ubR) G.one) (zsmul rhsBound G.one) := by
    have hdiff : 0 ≤ rhsBound - (eqR + ubR) := by have := of_decide_eq_true hrhsOk; omega
    have hnn := zsmul_nonneg_of_nonneg hdiff (G.zero_le_one)
    have h1 := G.add_le_add_left (zsmul (eqR + ubR) G.one) hnn
    rw [add_zero, ← zsmul_add_left] at h1
    have hsum : (eqR + ubR) + (rhsBound - (eqR + ubR)) = rhsBound := by omega
    rw [hsum] at h1
    exact h1
  exact G.le_trans (G.le_trans hle_comb hcomb_le) hrhs_le

def sameSubspace (bE1 bE2 : List Nat) : Bool :=
  decide (bE1 = bE2)

structure EnsembleItem where
  tauIdx : Nat
  weight : Nat
  deriving DecidableEq, Repr

structure EnsemblePairDist where
  i : Nat
  j : Nat
  distIdx : Nat
  deriving DecidableEq, Repr

inductive RowProvV8 where
  | submod (idxAB idxAcapB idxA idxB : Nat)
  | condUp (idxTauCond idxTau idxH_W idxH_D idxH_WD : Nat)
  | condLo (idxTauCond idxTau idxH_W idxH_D idxH_WD : Nat)
  | diag (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
         (idxM idxTau1 idxTau2 idxD12 : Nat) (bNum bDen : Nat)
  | ensembleDiag (idxM : Nat) (bNum bDen : Nat)
                 (items : List EnsembleItem) (pairDists : List EnsemblePairDist)
  | ruzsaTri (idxPR idxPQ idxQR : Nat)
  | cycInst (a b c : Nat) (bE : List Nat)
            (idxM idxTauAC idxIAB idxIAC idxIBC : Nat) (alphaNum betaNum den : Nat)
  deriving DecidableEq, Repr

def expectedTermsOfProv : RowProvV8 → Option (List SparseTerm)
  | .submod idxAB idxAcapB idxA idxB =>
      some (mergeTerms [(idxAB, 1), (idxAcapB, 1), (idxA, -1), (idxB, -1)] [])
  | .condUp idxTauCond idxTau idxH_W idxH_D idxH_WD =>

      some (mergeTerms [(idxTauCond, 2), (idxTau, -2), (idxH_W, -1), (idxH_D, -1), (idxH_WD, 1)] [])
  | .condLo idxTauCond idxTau idxH_W idxH_D idxH_WD =>

      some (mergeTerms [(idxTau, 2), (idxTauCond, -2), (idxH_W, -1), (idxH_D, -1), (idxH_WD, 1)] [])
  | .diag v1 bE1 v2 bE2 idxM idxTau1 idxTau2 idxD12 bNum bDen =>

      if sameSubspace bE1 bE2 && decide ((v1 &&& v2) = 0) && decide (0 < bDen) then
        let dI : Int := (bDen : Int)
        let nI : Int := (bNum : Int)
        some (mergeTerms [(idxM, dI), (idxTau1, -dI), (idxTau2, -dI), (idxD12, -(dI + 2 * nI))] [])
      else
        none
  | .ensembleDiag idxM bNum bDen items pairDists =>

      let t := items.length
      let W : Nat := items.foldl (fun acc it => acc + it.weight) 0
      let allPos := items.all (fun it => decide (0 < it.weight))
      let allPairsPresent :=
        (List.range t).all (fun i =>
          (List.range t).all (fun j =>
            pairDists.any (fun pd => decide (pd.i = i ∧ pd.j = j))))
      let exactPairCount := decide (pairDists.length = t * t)
      if decide (0 < t) && decide (0 < bDen) && allPos && allPairsPresent && exactPairCount then
        let WI : Int := (W : Int)
        let bDenI : Int := (bDen : Int)
        let bNumI : Int := (bNum : Int)
        let termM : List SparseTerm := [(idxM, WI * WI * bDenI)]
        let termsTau : List SparseTerm :=
          items.map (fun it => (it.tauIdx, -(2 * WI * bDenI * (it.weight : Int))))
        let termsDist : List SparseTerm :=
          pairDists.filterMap (fun pd =>
            match items[pd.i]?, items[pd.j]? with
            | some itI, some itJ =>
                some (pd.distIdx, -(bNumI * (itI.weight : Int) * (itJ.weight : Int)))
            | _, _ => none)
        some (mergeTerms (termM ++ termsTau ++ termsDist) [])
      else
        none
  | .ruzsaTri idxPR idxPQ idxQR =>

      some (mergeTerms [(idxPR, 1), (idxPQ, -1), (idxQR, -1)] [])
  | .cycInst a b c _bE idxM idxTauAC idxIAB idxIAC idxIBC alphaNum betaNum den =>

      if decide ((a ^^^ b ^^^ c) = 0) && decide (0 < den) then
        let dI : Int := (den : Int)
        let aI : Int := (alphaNum : Int)
        let bI : Int := (betaNum : Int)
        some (mergeTerms [(idxM, dI), (idxTauAC, -(2 * dI)),
                          (idxIAB, -aI), (idxIAC, -bI), (idxIBC, -bI)] [])
      else
        none

def verifyRowProvV8 (prov : RowProvV8) (row : LinRow) : Bool :=
  match expectedTermsOfProv prov with
  | none => false
  | some expTerms =>
      decide (mergeTerms row.entries [] = expTerms) && decide (row.rhs = 0)

structure EntropyPenaltyModel (R : Type) [G : OrdAddGroupUnit R]
    (isNonneg : Nat → Bool) (x : Nat → R) : Prop where
  nonneg_ok : ∀ i : Nat, isNonneg i = true → G.le G.zero (x i)
  prov_sound : ∀ (prov : RowProvV8) (terms : List SparseTerm),
    expectedTermsOfProv prov = some terms → G.le (evalTerms terms x) G.zero

theorem verifyRowProvV8_sound {R : Type} [G : OrdAddGroupUnit R]
    (isNonneg : Nat → Bool) (x : Nat → R) (hM : EntropyPenaltyModel R isNonneg x)
    (prov : RowProvV8) (row : LinRow)
    (hok : verifyRowProvV8 prov row = true) :
    G.le (evalTerms row.entries x) (zsmul row.rhs G.one) := by
  unfold verifyRowProvV8 at hok
  cases hexp : expectedTermsOfProv prov with
  | none => rw [hexp] at hok; exact Bool.noConfusion hok
  | some expTerms =>
    rw [hexp] at hok
    simp only [Bool.and_eq_true] at hok
    have hterms : mergeTerms row.entries [] = expTerms := of_decide_eq_true hok.1
    have hrhs0 : row.rhs = 0 := of_decide_eq_true hok.2
    have hev : evalTerms row.entries x = evalTerms expTerms x := by
      have hm := evalTerms_mergeTerms row.entries [] x
      rw [hterms, evalTerms, add_zero] at hm
      exact hm.symm
    rw [hev, hrhs0, zsmul_zero]
    exact hM.prov_sound prov expTerms hexp

structure ProvenWeightedRow where
  wrow : WeightedRow
  prov : RowProvV8
  deriving DecidableEq, Repr

structure Sub5PfrCertificate where
  numNonneg : Nat
  idxM : Nat
  scaleM : Int
  rhsBound : Int
  targetNum : Int
  targetDen : Int
  ubRows : List ProvenWeightedRow
  eqRows : List WeightedRow
  deriving DecidableEq, Repr

def certIsNonneg (numNonneg i : Nat) : Bool := decide (i < numNonneg)

def verifySub5Cert (cert : Sub5PfrCertificate) : Bool :=
  let allProvOk := cert.ubRows.all (fun pwr => verifyRowProvV8 pwr.prov pwr.wrow.row)
  let rawUb := cert.ubRows.map (fun pwr => pwr.wrow)
  let dualOk := verifyDualUpperBound (certIsNonneg cert.numNonneg) cert.idxM cert.scaleM cert.rhsBound
    rawUb cert.eqRows
  let targetOk := decide (0 < cert.scaleM ∧ 0 < cert.targetDen ∧
    cert.rhsBound * cert.targetDen < cert.scaleM * cert.targetNum)
  allProvOk && dualOk && targetOk

theorem sub5_cert_semantic_sound {R : Type} [G : OrdAddGroupUnit R]
    (cert : Sub5PfrCertificate) (x : Nat → R)
    (hcert : verifySub5Cert cert = true)
    (hM : EntropyPenaltyModel R (certIsNonneg cert.numNonneg) x)
    (heq : ∀ wr ∈ cert.eqRows, evalTerms wr.row.entries x = zsmul wr.row.rhs G.one) :
    G.le (zsmul cert.scaleM (x cert.idxM)) (zsmul cert.rhsBound G.one) ∧
    cert.rhsBound * cert.targetDen < cert.scaleM * cert.targetNum := by
  unfold verifySub5Cert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hprovOk, hdualOk⟩, htargetOk⟩
  have htarget := of_decide_eq_true htargetOk
  have hub_sound : ∀ wr ∈ cert.ubRows.map (fun pwr => pwr.wrow),
      G.le (evalTerms wr.row.entries x) (zsmul wr.row.rhs G.one) := by
    intro wr hwr
    rcases List.mem_map.mp hwr with ⟨pwr, hpwr, rfl⟩
    have hpok : verifyRowProvV8 pwr.prov pwr.wrow.row = true :=
      List.all_eq_true.mp hprovOk pwr hpwr
    exact verifyRowProvV8_sound (certIsNonneg cert.numNonneg) x hM pwr.prov pwr.wrow.row hpok
  have hbound := verifyDualUpperBound_sound (certIsNonneg cert.numNonneg) cert.idxM cert.scaleM
    cert.rhsBound (cert.ubRows.map (fun pwr => pwr.wrow)) cert.eqRows x
    hdualOk hM.nonneg_ok hub_sound heq
  exact ⟨hbound, htarget.2.2⟩

def smokeSub5Cert : Sub5PfrCertificate :=
  { numNonneg := 4,
    idxM := 4,
    scaleM := 5,
    rhsBound := 33,
    targetNum := 7,
    targetDen := 1,
    ubRows :=
      [ { wrow := { weight := 1,
                    row := { entries := [(4, 4), (5, -4), (6, -4), (0, -4), (2, -4), (3, -4), (1, -4)],
                             rhs := 0 } },
          prov := .ensembleDiag 4 4 1
            [⟨5, 1⟩, ⟨6, 1⟩]
            [⟨0, 0, 0⟩, ⟨0, 1, 2⟩, ⟨1, 0, 3⟩, ⟨1, 1, 1⟩] },
        { wrow := { weight := 4,
                    row := { entries := [(0, 1), (2, -2)], rhs := 0 } },
          prov := .ruzsaTri 0 2 2 },
        { wrow := { weight := 4,
                    row := { entries := [(1, 1), (3, -2)], rhs := 0 } },
          prov := .ruzsaTri 1 3 3 },
        { wrow := { weight := 1,
                    row := { entries := [(4, 1), (5, -1), (6, -1), (2, -9)], rhs := 0 } },
          prov := .diag 1 [16] 2 [16] 4 5 6 2 4 1 } ],
    eqRows :=
      [ { weight := 5, row := { entries := [(5, 1)], rhs := 0 } },
        { weight := 5, row := { entries := [(6, 1)], rhs := 0 } },
        { weight := 21, row := { entries := [(2, 1)], rhs := 1 } },
        { weight := 12, row := { entries := [(3, 1)], rhs := 1 } } ] }

theorem smoke_sub5_cert_verified : verifySub5Cert smokeSub5Cert = true := by decide

theorem diag_g35_mismatched_conditioning_rejected :
    verifyRowProvV8 (.diag 1 [16] 2 [32] 4 5 6 2 4 1)
      { entries := [(4, 1), (5, -1), (6, -1), (2, -9)], rhs := 0 } = false := by
  decide

theorem ensembleDiag_missing_self_term_rejected :
    verifyRowProvV8 (.ensembleDiag 4 4 1 [⟨5, 1⟩, ⟨6, 1⟩] [⟨0, 1, 2⟩, ⟨1, 0, 3⟩, ⟨1, 1, 1⟩])
      { entries := [(4, 4), (5, -4), (6, -4), (2, -4), (3, -4), (1, -4)], rhs := 0 } = false := by
  decide

end Sub5FarkasSlot
