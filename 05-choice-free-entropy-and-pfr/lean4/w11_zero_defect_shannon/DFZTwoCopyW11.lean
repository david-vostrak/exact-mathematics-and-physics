-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11

namespace DFZTwoCopyW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11

def dfz2Target : LinRow :=
  [⟨1, 5⟩, ⟨2, 5⟩, ⟨3, -8⟩, ⟨4, 1⟩, ⟨5, -6⟩, ⟨6, -6⟩, ⟨7, 9⟩, ⟨9, -2⟩, ⟨10, -2⟩, ⟨11, 2⟩, ⟨12, 2⟩]

def dfz2Elems : List (Nat × ElemRow) :=
  [(1, .submod 25 26),
   (1, .submod 41 42),
   (1, .submod 15 30),
   (1, .submod 19 50),
   (1, .submod 21 52),
   (1, .submod 15 46),
   (1, .submod 51 53),
   (1, .submod 14 28),
   (1, .submod 39 53),
   (1, .submod 14 44),
   (1, .submod 20 24),
   (1, .submod 36 40),
   (1, .submod 5 17),
   (3, .submod 6 18),
   (1, .submod 36 48),
   (1, .submod 37 49),
   (1, .submod 15 27),
   (1, .submod 39 51),
   (1, .submod 15 43),
   (1, .submod 9 17),
   (1, .submod 10 18),
   (3, .submod 15 23),
   (3, .submod 47 55),
   (1, .submod 9 33),
   (1, .submod 10 34),
   (1, .submod 15 39),
   (1, .submod 19 35)]

def dfz2CopyRow0 : LinRow := [⟨4, 1⟩, ⟨16, -1⟩]

def dfz2CopyRow1 : LinRow := [⟨5, -1⟩, ⟨17, 1⟩]

def dfz2CopyRow2 : LinRow := [⟨6, -1⟩, ⟨18, 1⟩]

def dfz2CopyRow3 : LinRow := [⟨7, 1⟩, ⟨19, -1⟩]

def dfz2CopyRow4 : LinRow := [⟨3, -1⟩, ⟨15, 1⟩, ⟨19, 1⟩, ⟨31, -1⟩]

def dfz2CopyRow5 : LinRow := [⟨1, 1⟩, ⟨32, -1⟩]

def dfz2CopyRow6 : LinRow := [⟨3, -1⟩, ⟨34, 1⟩]

def dfz2CopyRow7 : LinRow := [⟨5, -1⟩, ⟨36, 1⟩]

def dfz2CopyRow8 : LinRow := [⟨17, -1⟩, ⟨48, 1⟩]

def dfz2CopyRow9 : LinRow := [⟨19, -1⟩, ⟨50, 1⟩]

def dfz2CopyRow10 : LinRow := [⟨23, 1⟩, ⟨54, -1⟩]

def dfz2CopyRow11 : LinRow := [⟨22, -1⟩, ⟨31, 1⟩, ⟨54, 1⟩, ⟨63, -1⟩]

def dfz2CopyRows : List SlackedUbRow :=
  [⟨1, 0, dfz2CopyRow0⟩,
   ⟨3, 0, dfz2CopyRow1⟩,
   ⟨3, 0, dfz2CopyRow2⟩,
   ⟨5, 0, dfz2CopyRow3⟩,
   ⟨8, 0, dfz2CopyRow4⟩,
   ⟨2, 0, dfz2CopyRow5⟩,
   ⟨1, 0, dfz2CopyRow6⟩,
   ⟨2, 0, dfz2CopyRow7⟩,
   ⟨1, 0, dfz2CopyRow8⟩,
   ⟨1, 0, dfz2CopyRow9⟩,
   ⟨3, 0, dfz2CopyRow10⟩,
   ⟨3, 0, dfz2CopyRow11⟩]

def dfz2Rows : List SlackedUbRow := dfz2Elems.map (fun p => ⟨(p.1 : Int), 2, p.2.row⟩) ++ dfz2CopyRows

theorem dfz2_cert : verifySlackedFarkas dfz2Target dfz2Rows [] = true := by decide +kernel

theorem dfz2_zero_defect_of_two_copies {α : Type} (L : Law α) (X : Nat → α → Nat)
    (hcopy : ∀ r, r ∈ dfz2CopyRows → LimNonpos (fun M => evalRow r.row (entVec L X 6 M)) L.pts.length) :
    LimNonpos (fun M => evalRow dfz2Target (entVec L X 6 M)) L.pts.length := by
  apply farkas_limit_compiler dfz2Target dfz2Rows [] (fun M => entVec L X 6 M) L.pts.length dfz2_cert
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, _, rfl⟩
      exact limNonpos_of_band _ 2 L.pts.length (fun M hM => elem_band p.2 L X 6 M hM)
    · exact hcopy r h2
  · intro r hr
    cases hr

end DFZTwoCopyW11
