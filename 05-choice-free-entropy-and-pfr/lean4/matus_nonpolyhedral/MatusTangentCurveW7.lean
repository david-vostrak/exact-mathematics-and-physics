-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.

set_option exponentiation.threshold 4096

namespace MatusTangentCurveW7

def evalRow : List (Nat × Int) → (Nat → Int) → Int
  | [], _ => 0
  | (i, k) :: rest, v => k * v i + evalRow rest v

def nING : List (Nat × Int) := [(1, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1), (9, -1), (10, 1), (12, -1), (13, 1)]
def nIBC : List (Nat × Int) := [(4, 1), (5, -1), (6, -1), (7, 1)]
def nX : List (Nat × Int) := [(1, 1), (2, 1), (3, -2), (5, -1), (6, -1), (7, 2)]

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def famV (s : Nat) (v : Nat → Int) : Int :=
  (s : Int) * evalRow nING v + evalRow nIBC v + (tri s : Int) * evalRow nX v

def cells : List (List Nat) := [[0, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1]]

def xcell : List Nat := [0, 1, 0, 1]

def agreeOn (S : Nat) (x y : List Nat) : Bool :=
  (List.range 4).all (fun i => (S >>> i) % 2 == 0 || x.getD i 0 == y.getD i 0)

def isNew (S : Nat) : Bool := !(cells.any (fun y => agreeOn S xcell y))

def pairCount (S : Nat) : Nat :=
  (if agreeOn S [0, 0, 0, 0] [1, 1, 0, 0] then 1 else 0) +
  (if agreeOn S [0, 0, 0, 0] [0, 0, 1, 1] then 1 else 0) +
  (if agreeOn S [1, 1, 0, 0] [0, 0, 1, 1] then 1 else 0)

def lList : List Int := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1]
def uList : List Int := [0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
def wList : List Int := [0, -2, -2, -2, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0]

def lv (i : Nat) : Int := lList.getD i 0
def uv (i : Nat) : Int := uList.getD i 0
def wv (i : Nat) : Int := wList.getD i 0

theorem l_is_new_pattern :
    (List.range 16).all (fun S => lv S == (if isNew S then 1 else 0)) = true := by decide

theorem p0_classes :
    (List.range 15).all (fun j => pairCount (j + 1) ≤ 1 && wv (j + 1) == -2 * (pairCount (j + 1) : Int)
      && uv (j + 1) == 3) = true := by decide

theorem base_values : uv 0 = 0 ∧ wv 0 = 0 ∧ lv 0 = 0 := by decide

theorem row_values :
    evalRow nING uv = 0 ∧ evalRow nIBC uv = 0 ∧ evalRow nX uv = 0 ∧
    evalRow nING wv = 0 ∧ evalRow nIBC wv = -2 ∧ evalRow nX wv = 0 ∧
    evalRow nING lv = 1 ∧ evalRow nIBC lv = 1 ∧ evalRow nX lv = 0 := by decide

theorem evalRow_comb (r : List (Nat × Int)) (a b c : Int) (u w l : Nat → Int) :
    evalRow r (fun i => a * u i + b * w i + c * l i) =
      a * evalRow r u + b * evalRow r w + c * evalRow r l := by
  induction r with
  | nil => simp [evalRow]
  | cons t rest ih =>
    obtain ⟨i, k⟩ := t
    simp only [evalRow]
    rw [ih]
    simp only [Int.mul_add, Int.mul_left_comm k]
    ac_rfl

theorem famV_on_span (s : Nat) (a b c : Int) :
    famV s (fun i => a * uv i + b * wv i + c * lv i) = (s : Int) * c + (c - 2 * b) := by
  unfold famV
  rw [evalRow_comb, evalRow_comb, evalRow_comb]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := row_values
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
  omega

theorem famV_on_span_violated (s : Nat) (b c : Int) (hs : 2 * b < ((s : Int) + 1) * c) (a : Int) :
    0 < famV s (fun i => a * uv i + b * wv i + c * lv i) := by
  rw [famV_on_span]
  rw [Int.add_mul, Int.one_mul] at hs
  omega

def bitOf (i : Nat) : Nat := 1 <<< i

def condRows : List (List (Nat × Int)) :=
  (List.range 4).flatMap (fun i => (List.range 4).flatMap (fun j =>
    if i < j then
      (List.range 16).filterMap (fun K =>
        if K &&& (bitOf i ||| bitOf j) == 0 then
          some [(bitOf i ||| K, 1), (bitOf j ||| K, 1), (bitOf i ||| bitOf j ||| K, -1), (K, -1)]
        else none)
    else []))

def topRows : List (List (Nat × Int)) :=
  (List.range 4).map (fun i => [(15, 1), (15 ^^^ bitOf i, -1)])

def elemRows : List (List (Nat × Int)) := topRows ++ condRows

theorem elem_count : elemRows.length = 28 := by decide

def posPart (z : Int) : Nat := z.toNat
def negPart (z : Int) : Nat := (-z).toNat

def logNonneg (x y : Int) : Bool :=
  Nat.ble (3 ^ negPart x * 2 ^ negPart y) (3 ^ posPart x * 2 ^ posPart y)

def endpointsOk (r : List (Nat × Int)) : Bool :=
  let au := evalRow r uv
  let aw := evalRow r wv
  let al := evalRow r lv
  logNonneg au aw && logNonneg (au + 3 * al) (aw - 4 * al)

theorem ray_in_shannon_cone : elemRows.all endpointsOk = true := by decide

theorem shannon_endpoint_exact : (27 : Nat) > 16 := by decide

theorem shannon_endpoint_is_active :
    elemRows.any (fun r => evalRow r uv == 3 && evalRow r wv == -4 && evalRow r lv == -1) = true := by decide

theorem threshold_fails_two : 4 * 16 ^ 2 > 27 ^ 2 := by decide

theorem threshold_holds (j : Nat) : 4 * 16 ^ (j + 3) ≤ 27 ^ (j + 3) := by
  induction j with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

def ingletonViolated (m : Nat) : Bool :=
  Nat.blt (m ^ (3 * m) * (2 * m + 1) ^ (4 * m + 2)) ((2 * m) ^ (4 * m) * (m + 1) ^ (3 * m + 3))

theorem ingleton_violated_small : (List.range 40).all (fun j => ingletonViolated (j + 1)) = true := by decide

theorem uniform_four_atom : 1 ^ 3 * 3 ^ 6 < 2 ^ 4 * 2 ^ 6 := by decide

end MatusTangentCurveW7
