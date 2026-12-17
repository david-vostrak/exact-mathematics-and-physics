-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import FarkasLimitW11
import ShannonCompilerW11

namespace ZhangYeungW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 FarkasLimitW11 ShannonCompilerW11

def zyTarget : LinRow :=
  [⟨1, 2⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 1⟩, ⟨5, -3⟩, ⟨6, -3⟩, ⟨7, 4⟩, ⟨9, -1⟩, ⟨10, -1⟩, ⟨11, 1⟩, ⟨12, 1⟩]

def zyElems : List ElemRow :=
  [.submod 21 22, .submod 25 26, .submod 15 30, .submod 14 28, .submod 20 24, .submod 5 17,
   .submod 6 18, .submod 15 27, .submod 9 17, .submod 10 18, .submod 15 23]

def copyRowA : LinRow := [⟨17, 1⟩, ⟨5, -1⟩]
def copyRowB : LinRow := [⟨18, 1⟩, ⟨6, -1⟩]
def copyRowNil : LinRow := [⟨4, 1⟩, ⟨16, -1⟩]
def copyRowAB : LinRow := [⟨7, 1⟩, ⟨19, -1⟩]
def ciRow : LinRow := [⟨19, 1⟩, ⟨15, 1⟩, ⟨31, -1⟩, ⟨3, -1⟩]

def copyRows : List SlackedUbRow :=
  [⟨2, 0, copyRowA⟩, ⟨2, 0, copyRowB⟩, ⟨1, 0, copyRowNil⟩, ⟨3, 0, copyRowAB⟩, ⟨3, 0, ciRow⟩]

def zyRows : List SlackedUbRow := zyElems.map (fun e => ⟨1, 2, e.row⟩) ++ copyRows

theorem zy_cert : verifySlackedFarkas zyTarget zyRows [] = true := by decide

def zyShannonOnly : List SlackedUbRow := zyElems.map (fun e => ⟨1, 2, e.row⟩)

theorem zy_shannon_rows_alone_fail_this_target : verifySlackedFarkas zyTarget zyShannonOnly [] = false := by decide

theorem zhang_yeung_zero_defect_of_copy {α : Type} (L : Law α) (X : Nat → α → Nat)
    (hA : LimNonpos (fun M => evalRow copyRowA (entVec L X 5 M)) L.pts.length)
    (hB : LimNonpos (fun M => evalRow copyRowB (entVec L X 5 M)) L.pts.length)
    (hN : LimNonpos (fun M => evalRow copyRowNil (entVec L X 5 M)) L.pts.length)
    (hAB : LimNonpos (fun M => evalRow copyRowAB (entVec L X 5 M)) L.pts.length)
    (hCI : LimNonpos (fun M => evalRow ciRow (entVec L X 5 M)) L.pts.length) :
    LimNonpos (fun M => evalRow zyTarget (entVec L X 5 M)) L.pts.length := by
  apply farkas_limit_compiler zyTarget zyRows [] (fun M => entVec L X 5 M) L.pts.length zy_cert
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨e, _, rfl⟩
      exact limNonpos_of_band _ 2 L.pts.length (fun M hM => elem_band e L X 5 M hM)
    · simp only [copyRows, List.mem_cons, List.mem_nil_iff, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hN
      · exact hAB
      · exact hCI
  · intro r hr
    cases hr

end ZhangYeungW11
