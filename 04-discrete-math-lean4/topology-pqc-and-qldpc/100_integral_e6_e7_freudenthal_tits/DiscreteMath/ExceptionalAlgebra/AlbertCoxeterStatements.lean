-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertDefs

namespace DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs

def coxEmbed {R : Type} [Ops R] (k : Oct R) : Oct R :=
  ⟨⟨(k.fst.w + k.fst.w + k.fst.z + k.snd.x + k.snd.y),
    (k.fst.x + k.fst.x + k.fst.z + k.snd.y + k.snd.z),
    (k.fst.y + k.fst.y + k.fst.z + k.snd.x + k.snd.z),
    (k.fst.z)⟩,
   ⟨(k.snd.w + k.snd.w + k.snd.x + k.snd.y + k.snd.z),
    (k.snd.x),
    (k.snd.y),
    (k.snd.z)⟩⟩

def coxMul {R : Type} [Ops R] (k l : Oct R) : Oct R :=
  ⟨⟨(k.fst.w * l.fst.w + k.fst.y * l.fst.x + k.snd.w * l.fst.x + k.snd.w * l.fst.y
     + k.snd.w * l.fst.z + k.snd.x * l.fst.x + k.snd.z * l.fst.x - k.fst.x * l.fst.x
     - k.fst.x * l.fst.y - k.fst.x * l.fst.z - k.fst.x * l.snd.w - k.fst.x * l.snd.x
     - k.fst.x * l.snd.y - k.fst.x * l.snd.z - k.fst.x * l.snd.z - k.fst.y * l.fst.y
     - k.fst.y * l.snd.w - k.fst.y * l.snd.x - k.fst.z * l.fst.y - k.fst.z * l.fst.z
     - k.fst.z * l.snd.w - k.fst.z * l.snd.x - k.fst.z * l.snd.y - k.fst.z * l.snd.z
     - k.snd.w * l.snd.w - k.snd.x * l.snd.w - k.snd.x * l.snd.x - k.snd.y * l.snd.w
     - k.snd.y * l.snd.x - k.snd.y * l.snd.y - k.snd.y * l.snd.z - k.snd.z * l.fst.y
     - k.snd.z * l.snd.w - k.snd.z * l.snd.x - k.snd.z * l.snd.z),
    (k.fst.w * l.fst.x + k.fst.x * l.fst.w + k.fst.x * l.snd.y + k.fst.y * l.fst.x
     + k.fst.y * l.fst.z + k.fst.z * l.fst.x + k.snd.w * l.fst.y + k.snd.w * l.fst.z
     + k.snd.w * l.snd.x + k.snd.x * l.fst.x + k.snd.x * l.fst.y + k.snd.x * l.fst.z
     + k.snd.z * l.fst.x + k.snd.z * l.fst.z + k.snd.z * l.snd.y - k.fst.x * l.fst.y
     - k.fst.x * l.snd.z - k.fst.y * l.snd.w - k.fst.y * l.snd.x - k.fst.z * l.fst.y
     - k.fst.z * l.snd.w - k.fst.z * l.snd.x - k.fst.z * l.snd.z - k.snd.x * l.snd.w
     - k.snd.y * l.snd.z),
    (k.fst.w * l.fst.y + k.fst.y * l.fst.w + k.fst.y * l.fst.x + k.fst.y * l.fst.z
     + k.fst.y * l.snd.y + k.fst.y * l.snd.z + k.fst.z * l.fst.x + k.snd.w * l.fst.x
     + k.snd.w * l.fst.z + k.snd.w * l.snd.y + k.snd.x * l.fst.x + k.snd.x * l.fst.y
     + k.snd.x * l.fst.z + k.snd.x * l.snd.y + k.snd.x * l.snd.z + k.snd.z * l.fst.x
     + k.snd.z * l.snd.y - k.fst.x * l.fst.y - k.fst.x * l.fst.z - k.fst.x * l.snd.w
     - k.fst.x * l.snd.x - k.fst.x * l.snd.z - k.fst.z * l.snd.w - k.fst.z * l.snd.x
     - k.snd.y * l.snd.w - k.snd.y * l.snd.x - k.snd.y * l.snd.z - k.snd.z * l.fst.y
     - k.snd.z * l.snd.x),
    (k.fst.w * l.fst.z + k.fst.x * l.fst.y + k.fst.x * l.fst.y + k.fst.x * l.fst.z
     + k.fst.x * l.snd.x + k.fst.x * l.snd.z + k.fst.z * l.fst.w + k.fst.z * l.fst.y
     + k.fst.z * l.fst.z + k.fst.z * l.snd.x + k.snd.w * l.snd.z + k.snd.y * l.fst.y
     + k.snd.y * l.fst.z + k.snd.y * l.snd.x + k.snd.y * l.snd.z + k.snd.z * l.fst.y
     - k.fst.y * l.fst.x - k.fst.y * l.fst.x - k.fst.y * l.fst.z - k.fst.y * l.snd.y
     - k.fst.y * l.snd.z - k.fst.z * l.fst.x - k.snd.x * l.fst.x - k.snd.x * l.snd.y
     - k.snd.z * l.fst.x - k.snd.z * l.snd.w - k.snd.z * l.snd.y)⟩,
   ⟨(k.fst.w * l.snd.w + k.snd.w * l.fst.w + k.snd.w * l.fst.x + k.snd.w * l.fst.y
     + k.snd.w * l.fst.z + k.snd.w * l.fst.z + k.snd.w * l.snd.x + k.snd.w * l.snd.y
     + k.snd.w * l.snd.z + k.snd.x * l.fst.x + k.snd.x * l.fst.y + k.snd.x * l.fst.z
     + k.snd.x * l.snd.z + k.snd.y * l.fst.y + k.snd.y * l.fst.z + k.snd.z * l.fst.x
     + k.snd.z * l.fst.z - k.fst.x * l.snd.w - k.fst.x * l.snd.x - k.fst.x * l.snd.z
     - k.fst.y * l.snd.w - k.fst.y * l.snd.x - k.fst.y * l.snd.y - k.fst.z * l.snd.w
     - k.fst.z * l.snd.x - k.fst.z * l.snd.y - k.fst.z * l.snd.z - k.snd.z * l.snd.w
     - k.snd.z * l.snd.x),
    (k.fst.w * l.snd.x + k.fst.x * l.snd.w + k.fst.x * l.snd.w + k.fst.x * l.snd.x
     + k.fst.x * l.snd.y + k.fst.x * l.snd.z + k.fst.z * l.snd.w + k.fst.z * l.snd.x
     + k.fst.z * l.snd.y + k.snd.x * l.fst.w + k.snd.x * l.snd.x + k.snd.y * l.snd.w
     + k.snd.y * l.snd.x + k.snd.z * l.fst.y + k.snd.z * l.snd.w + k.snd.z * l.snd.x
     - k.fst.y * l.snd.z - k.snd.w * l.fst.x - k.snd.w * l.fst.x - k.snd.w * l.fst.z
     - k.snd.w * l.snd.y - k.snd.w * l.snd.z - k.snd.x * l.fst.x - k.snd.x * l.snd.z
     - k.snd.y * l.fst.x - k.snd.y * l.fst.z - k.snd.z * l.fst.x),
    (k.fst.w * l.snd.y + k.fst.x * l.snd.z + k.fst.y * l.snd.w + k.fst.y * l.snd.w
     + k.fst.y * l.snd.x + k.fst.y * l.snd.y + k.fst.y * l.snd.z + k.fst.z * l.snd.w
     + k.fst.z * l.snd.y + k.fst.z * l.snd.z + k.snd.x * l.snd.w + k.snd.x * l.snd.y
     + k.snd.y * l.fst.w + k.snd.y * l.snd.y + k.snd.z * l.snd.w - k.snd.w * l.fst.y
     - k.snd.w * l.fst.y - k.snd.w * l.fst.z - k.snd.w * l.snd.x - k.snd.w * l.snd.z
     - k.snd.x * l.fst.y - k.snd.y * l.fst.y - k.snd.z * l.fst.x - k.snd.z * l.fst.y
     - k.snd.z * l.fst.z),
    (k.fst.w * l.snd.z + k.fst.y * l.snd.x + k.fst.z * l.snd.w + k.fst.z * l.snd.x
     + k.fst.z * l.snd.z + k.snd.y * l.fst.x + k.snd.y * l.snd.z + k.snd.z * l.fst.w
     + k.snd.z * l.snd.x - k.fst.x * l.snd.y - k.snd.w * l.fst.z - k.snd.x * l.fst.y
     - k.snd.x * l.fst.z)⟩⟩

def coxGram {R : Type} [Ops R] (k l : Oct R) : R :=
  k.fst.w * l.fst.w + k.fst.w * l.fst.w + k.fst.w * l.fst.z + k.fst.w * l.snd.x
    + k.fst.w * l.snd.y + k.fst.x * l.fst.x + k.fst.x * l.fst.x + k.fst.x * l.fst.z
    + k.fst.x * l.snd.y + k.fst.x * l.snd.z + k.fst.y * l.fst.y + k.fst.y * l.fst.y
    + k.fst.y * l.fst.z + k.fst.y * l.snd.x + k.fst.y * l.snd.z + k.fst.z * l.fst.w
    + k.fst.z * l.fst.x + k.fst.z * l.fst.y + k.fst.z * l.fst.z + k.fst.z * l.fst.z
    + k.fst.z * l.snd.x + k.fst.z * l.snd.y + k.fst.z * l.snd.z + k.snd.w * l.snd.w
    + k.snd.w * l.snd.w + k.snd.w * l.snd.x + k.snd.w * l.snd.y + k.snd.w * l.snd.z
    + k.snd.x * l.fst.w + k.snd.x * l.fst.y + k.snd.x * l.fst.z + k.snd.x * l.snd.w
    + k.snd.x * l.snd.x + k.snd.x * l.snd.x + k.snd.x * l.snd.y + k.snd.x * l.snd.z
    + k.snd.y * l.fst.w + k.snd.y * l.fst.x + k.snd.y * l.fst.z + k.snd.y * l.snd.w
    + k.snd.y * l.snd.x + k.snd.y * l.snd.y + k.snd.y * l.snd.y + k.snd.y * l.snd.z
    + k.snd.z * l.fst.x + k.snd.z * l.fst.y + k.snd.z * l.fst.z + k.snd.z * l.snd.w
    + k.snd.z * l.snd.x + k.snd.z * l.snd.y + k.snd.z * l.snd.z + k.snd.z * l.snd.z

def coxQ {R : Type} [Ops R] (k : Oct R) : R :=
  k.fst.w * k.fst.w + k.fst.w * k.fst.z + k.fst.w * k.snd.x + k.fst.w * k.snd.y
    + k.fst.x * k.fst.x + k.fst.x * k.fst.z + k.fst.x * k.snd.y + k.fst.x * k.snd.z
    + k.fst.y * k.fst.y + k.fst.y * k.fst.z + k.fst.y * k.snd.x + k.fst.y * k.snd.z
    + k.fst.z * k.fst.z + k.fst.z * k.snd.x + k.fst.z * k.snd.y + k.fst.z * k.snd.z
    + k.snd.w * k.snd.w + k.snd.w * k.snd.x + k.snd.w * k.snd.y + k.snd.w * k.snd.z
    + k.snd.x * k.snd.x + k.snd.x * k.snd.y + k.snd.x * k.snd.z + k.snd.y * k.snd.y
    + k.snd.y * k.snd.z + k.snd.z * k.snd.z

def gramMat : List (List Int) :=
  [[2, 0, 0, 1, 0, 1, 1, 0],
   [0, 2, 0, 1, 0, 0, 1, 1],
   [0, 0, 2, 1, 0, 1, 0, 1],
   [1, 1, 1, 2, 0, 1, 1, 1],
   [0, 0, 0, 0, 2, 1, 1, 1],
   [1, 0, 1, 1, 1, 2, 1, 1],
   [1, 1, 0, 1, 1, 1, 2, 1],
   [0, 1, 1, 1, 1, 1, 1, 2]]

def gramInv : List (List Int) :=
  [[2, 1, 1, -1, 1, -1, -1, 0],
   [1, 2, 1, -1, 1, 0, -1, -1],
   [1, 1, 2, -1, 1, -1, 0, -1],
   [-1, -1, -1, 2, 0, 0, 0, 0],
   [1, 1, 1, 0, 2, -1, -1, -1],
   [-1, 0, -1, 0, -1, 2, 0, 0],
   [-1, -1, 0, 0, -1, 0, 2, 0],
   [0, -1, -1, 0, -1, 0, 0, 2]]

def octBasis (i : Nat) : Oct Int :=
  ⟨⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0, if i = 3 then 1 else 0⟩,
   ⟨if i = 4 then 1 else 0, if i = 5 then 1 else 0, if i = 6 then 1 else 0, if i = 7 then 1 else 0⟩⟩

def gravesCoeff : Nat → Oct Int
  | 3 => ⟨⟨-1, -1, -1, 2⟩, ⟨0, 0, 0, 0⟩⟩
  | 5 => ⟨⟨-1, 0, -1, 0⟩, ⟨-1, 2, 0, 0⟩⟩
  | 6 => ⟨⟨-1, -1, 0, 0⟩, ⟨-1, 0, 2, 0⟩⟩
  | 7 => ⟨⟨0, -1, -1, 0⟩, ⟨-1, 0, 0, 2⟩⟩
  | i => octBasis i

def rowDot (r c : List Int) : Int := (List.zipWith (· * ·) r c).foldr (· + ·) 0

def colOf (B : List (List Int)) (j : Nat) : List Int := B.map (fun r => r.getD j 0)

def listMatMul (A B : List (List Int)) : List (List Int) :=
  A.map (fun r => (List.range 8).map (fun j => rowDot r (colOf B j)))

def id8 : List (List Int) :=
  (List.range 8).map (fun i => (List.range 8).map (fun j => if i = j then 1 else 0))

def CoxeterOrderStatement : Prop :=
  (∀ k l : Oct Int, coxEmbed (coxMul k l) + coxEmbed (coxMul k l) = coxEmbed k * coxEmbed l)
  ∧ coxEmbed (octBasis 0) = Oct.scalar 2
  ∧ (∀ i, i < 8 → ∃ k : Oct Int, coxEmbed k = Oct.smul 2 (octBasis i))
  ∧ (∀ k l : Oct Int, Oct.dot (coxEmbed k) (coxEmbed l) = 2 * coxGram k l)
  ∧ (∀ k : Oct Int, coxGram k k = 2 * coxQ k)
  ∧ (∀ k : Oct Int, Oct.nrm (coxEmbed k) = 4 * coxQ k)
  ∧ (∀ i, i < 8 → ∀ j, j < 8 → coxGram (octBasis i) (octBasis j) = (gramMat.getD i []).getD j 0)
  ∧ listMatMul gramMat gramInv = id8

end DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
