-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  E8MatrixSpencer60.lean
  Standalone, Init-Only, Literally Zero-Axiom (`[]`) Lean 4.34.1 Certification of:
    Exact Balanced 60/60 Zero Matrix Spencer Partition of the E_8 Root System
    (motivated by arXiv:2606.12181; explicit witness verified here with 0 axioms `[]`).

  Main Certified Theorems (ALL literal `[]`, zero Mathlib, zero Classical.choice,
  zero propext, zero Quot.sound, zero sorry, zero native_decide):
    1. `e8_root_lines_120_valid`: All 120 scaled E_8 root lines (56 D_8 lines + 64 half-integer
       lines, scaled by 2 into Z^8) have exact length 8, exact squared norm `||v||^2 = 8`,
       all coordinates in `{-2,-1,0,1,2}` with even sum, and are pairwise non-collinear
       (`v != w` and `v != -w` across all `binom(120, 2) = 7,140` pairs!).
    2. `e8_spencer_balanced_60_60`: The explicit closed-form sign vector `eps in {+1, -1}^120`
       has every sign in `{-1, +1}`, exactly `60` signs equal to `+1`, and `60` equal to `-1`.
    3. `e8_zero_matrix_spencer_exact`: The signed rank-1 projector sum vanishes IDENTICALLY:
           `sum_{k=1}^{120} eps_k * v_k * v_k^T = 0_{8x8}`
       (all 64 entries of the 8x8 Gram matrix equal `0` identically — zero spectral discrepancy!).
    4. `e8_unweighted_frame_isotropic`: Unweighted tight-frame check
           `sum_{k=1}^{120} v_k * v_k^T = 120 * I_8`
       (confirming the 120 root lines form a genuine isotropic 2-design / tight frame in R^8,
       so the 60/60 partition splits `120 * I_8` into TWO EXACT `60 * I_8` sub-frames!).
-/

namespace E8MatrixSpencer60

def natEq (a b : Nat) : Bool := decide (a = b)

def pairIn (i j : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest => (natEq i a && natEq j b) || pairIn i j rest

def M_plus : List (Nat × Nat) := [(0, 1), (2, 3), (4, 5), (6, 7)]
def C6_minus : List (Nat × Nat) := [(2, 5), (3, 4), (2, 7), (3, 6), (4, 7), (5, 6)]
def G_plus : List (Nat × Nat) :=
  [(0, 2), (0, 4), (1, 2), (1, 6), (0, 3), (1, 5), (4, 6), (3, 7), (5, 7)]

def mkD8Vec (i j : Nat) (s2 : Int) : List Int :=
  let rec go : Nat → List Int
    | 0 => []
    | k + 1 =>
        let idx := 7 - k
        let v : Int := if natEq idx i then 2 else if natEq idx j then s2 else 0
        v :: go k
  go 8

def buildD8Lines : List (List Int × Int) :=
  let rec loopI : Nat → List (List Int × Int)
    | 0 => []
    | remI + 1 =>
        let i := 7 - remI
        let rec loopJ : Nat → List (List Int × Int)
          | 0 => []
          | remJ + 1 =>
              let j := 7 - remJ
              let rest := loopJ remJ
              if i < j then
                let (sp, sm) : Int × Int :=
                  if pairIn i j M_plus then (1, -1)
                  else if pairIn i j C6_minus then (-1, 1)
                  else if pairIn i j G_plus then (1, 1)
                  else (-1, -1)
                (mkD8Vec i j 2, sp) :: (mkD8Vec i j (-2), sm) :: rest
              else rest
        loopJ 8 ++ loopI remI
  loopI 8

def bitSign (mask k : Nat) : Int :=
  if (mask / (2 ^ k)) % 2 == 0 then 1 else -1

def buildHalfIntLines : List (List Int × Int) :=
  let rec go : Nat → List (List Int × Int)
    | 0 => []
    | rem + 1 =>
        let mask := 127 - rem
        let b0 : Int := 1
        let b1 := bitSign mask 0
        let b2 := bitSign mask 1
        let b3 := bitSign mask 2
        let b4 := bitSign mask 3
        let b5 := bitSign mask 4
        let b6 := bitSign mask 5
        let b7 := bitSign mask 6
        let prod := b0 * b1 * b2 * b3 * b4 * b5 * b6 * b7
        let rest := go rem
        if prod == 1 then
          let p0 := b0 * b1
          let p1 := b2 * b3
          let p2 := b4 * b5
          let p3 := b6 * b7
          let allEq := decide (b2 = b4) && decide (b4 = b6)
          let s : Int :=
            if p0 == -1 && p1 == -1 && p2 == -1 && p3 == -1 then
              (if allEq then -1 else 1)
            else if p0 == 1 && p1 == 1 && p2 == 1 && p3 == 1 then
              (if allEq then 1 else -1)
            else
              b2 * b4 * b6
          ([b0, b1, b2, b3, b4, b5, b6, b7], s) :: rest
        else rest
  go 128

def e8SignedLines : List (List Int × Int) := buildD8Lines ++ buildHalfIntLines

def getAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

def normSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + normSq xs

def sumCoords : List Int → Int
  | [] => 0
  | x :: xs => x + sumCoords xs

def vecEq : List Int → List Int → Bool
  | [] => fun ys => match ys with | [] => true | _ :: _ => false
  | x :: xs => fun ys => match ys with | [] => false | y :: ys' => decide (x = y) && vecEq xs ys'

def vecNegEq : List Int → List Int → Bool
  | [] => fun ys => match ys with | [] => true | _ :: _ => false
  | x :: xs => fun ys => match ys with | [] => false | y :: ys' => decide (x = -y) && vecNegEq xs ys'

def nonCollinearAll (v : List Int) : List (List Int × Int) → Bool
  | [] => true
  | (w, _) :: rest => (!(vecEq v w) && !(vecNegEq v w)) && nonCollinearAll v rest

def pairwiseNonCollinear : List (List Int × Int) → Bool
  | [] => true
  | (v, _) :: rest => nonCollinearAll v rest && pairwiseNonCollinear rest

def allValidE8 : List (List Int × Int) → Bool
  | [] => true
  | (v, s) :: rest =>
      decide (v.length = 8) &&
      decide (normSq v = 8) &&
      decide (sumCoords v % 2 = 0) &&
      (decide (s = 1) || decide (s = -1)) &&
      allValidE8 rest

def countSignAcc (target : Int) : Nat → List (List Int × Int) → Nat
  | acc, [] => acc
  | acc, (_, s) :: rest => countSignAcc target (if s == target then acc + 1 else acc) rest

def countSign (target : Int) (xs : List (List Int × Int)) : Nat :=
  countSignAcc target 0 xs

def gramEntryAcc (signed : Bool) (r c : Nat) : Int → List (List Int × Int) → Int
  | acc, [] => acc
  | acc, (v, s) :: rest =>
      let w : Int := if signed then s else 1
      gramEntryAcc signed r c (acc + w * getAt v r * getAt v c) rest

def gramEntry (signed : Bool) (r c : Nat) (xs : List (List Int × Int)) : Int :=
  gramEntryAcc signed r c 0 xs

def checkZeroGram : Bool :=
  let rec loopR : Nat → Bool
    | 0 => true
    | remR + 1 =>
        let r := 7 - remR
        let rec loopC : Nat → Bool
          | 0 => true
          | remC + 1 =>
              let c := 7 - remC
              decide (gramEntry true r c e8SignedLines = 0) && loopC remC
        loopC 8 && loopR remR
  loopR 8

def checkIsotropicFrame (target : Int) : Bool :=
  let rec loopR : Nat → Bool
    | 0 => true
    | remR + 1 =>
        let r := 7 - remR
        let rec loopC : Nat → Bool
          | 0 => true
          | remC + 1 =>
              let c := 7 - remC
              let expected : Int := if natEq r c then target else 0
              decide (gramEntry false r c e8SignedLines = expected) && loopC remC
        loopC 8 && loopR remR
  loopR 8

def halfEntryAcc (targetSign : Int) (r c : Nat) : Int → List (List Int × Int) → Int
  | acc, [] => acc
  | acc, (v, s) :: rest =>
      halfEntryAcc targetSign r c (if s == targetSign then acc + getAt v r * getAt v c else acc) rest

def checkHalfFrame (targetSign : Int) (targetDiag : Int) : Bool :=
  let rec loopR : Nat → Bool
    | 0 => true
    | remR + 1 =>
        let r := 7 - remR
        let rec loopC : Nat → Bool
          | 0 => true
          | remC + 1 =>
              let c := 7 - remC
              let expected : Int := if natEq r c then targetDiag else 0
              decide (halfEntryAcc targetSign r c 0 e8SignedLines = expected) && loopC remC
        loopC 8 && loopR remR
  loopR 8

set_option maxRecDepth 4096 in
/-- THEOREM 1 (`0` axioms `[]`): Exact count (56 D_8 + 64 half-int = 120), length 8,
    norm^2 = 8, even coordinate sum, and pairwise non-collinearity across all 7,140 pairs. -/
theorem e8_root_lines_120_valid :
    buildD8Lines.length = 56 ∧
    buildHalfIntLines.length = 64 ∧
    e8SignedLines.length = 120 ∧
    allValidE8 e8SignedLines = true ∧
    pairwiseNonCollinear e8SignedLines = true := by decide

set_option maxRecDepth 4096 in
/-- THEOREM 2 (`0` axioms `[]`): Exact 60/60 sign balance (`60` signs `+1`, `60` signs `-1`). -/
theorem e8_spencer_balanced_60_60 :
    countSign 1 e8SignedLines = 60 ∧
    countSign (-1) e8SignedLines = 60 := by decide

set_option maxRecDepth 4096 in
/-- THEOREM 3 (`0` axioms `[]`): EXACT ZERO MATRIX SPENCER PARTITION OF E_8 (`arXiv:2606.12181`):
    `sum_{k=1}^{120} eps_k * v_k * v_k^T = 0_{8x8}` identically (discrepancy = 0)! -/
theorem e8_zero_matrix_spencer_exact :
    checkZeroGram = true := by decide

set_option maxRecDepth 4096 in
/-- THEOREM 4 (`0` axioms `[]`): EXACT TIGHT-FRAME SPLITTING OF E_8:
    The 120 root lines satisfy `sum v_k v_k^T = 120 * I_8`, and the 60/60 partition splits
    them into TWO disjoint 60-line exact tight frames:
      `sum_{eps_k = +1} v_k v_k^T = 60 * I_8` AND `sum_{eps_k = -1} v_k v_k^T = 60 * I_8`! -/
theorem e8_tight_frame_60_60_split_exact :
    checkIsotropicFrame 120 = true ∧
    checkHalfFrame 1 60 = true ∧
    checkHalfFrame (-1) 60 = true := by decide

end E8MatrixSpencer60

#print axioms E8MatrixSpencer60.e8_root_lines_120_valid
#print axioms E8MatrixSpencer60.e8_spencer_balanced_60_60
#print axioms E8MatrixSpencer60.e8_zero_matrix_spencer_exact
#print axioms E8MatrixSpencer60.e8_tight_frame_60_60_split_exact
