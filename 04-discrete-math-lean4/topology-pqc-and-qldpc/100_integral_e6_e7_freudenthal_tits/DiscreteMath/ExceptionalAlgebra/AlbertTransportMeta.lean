-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lean

namespace DiscreteMath.ExceptionalAlgebra.AlbertTransportMeta

open Lean Elab Command

def octPaths : CommandElabM (List (List Name)) :=
  pure
    [[`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.fst, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.w],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.fst, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.x],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.fst, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.y],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.fst, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.z],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.snd, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.w],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.snd, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.x],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.snd, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.y],
     [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Oct.snd, `DiscreteMath.ExceptionalAlgebra.AlbertDefs.Quat.z]]

def albPaths : CommandElabM (List (List Name)) := do
  let op ← octPaths
  return [[`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.e1],
          [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.e2],
          [`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.e3]]
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.x1 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.x2 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Alb.x3 :: ·)

def matPaths : CommandElabM (List (List Name)) := do
  let op ← octPaths
  return op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a11 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a12 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a13 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a21 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a22 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a23 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a31 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a32 :: ·)
    ++ op.map (`DiscreteMath.ExceptionalAlgebra.AlbertDefs.Mat3.a33 :: ·)

def projTerm (t : Term) : List Name → CommandElabM Term
  | [] => pure t
  | f :: fs => do projTerm (← `($(mkIdent f) $t)) fs

syntax (name := albPolyIdentity) "alb_poly_identity " ident " : " term:max " = " term:max : command

@[command_elab albPolyIdentity] def elabAlbPolyIdentity : CommandElab := fun stx => do
  let n : Ident := ⟨stx[1]⟩
  let l : Term := ⟨stx[3]⟩
  let r : Term := ⟨stx[5]⟩
  let mut names : Array Ident := #[]
  let mut i := 0
  for path in (← albPaths) do
    let ni := mkIdent (n.getId.appendIndexAfter i)
    let lp ← projTerm l path
    let rp ← projTerm r path
    elabCommand (← `(theorem $ni : $lp = $rp := by decide +kernel))
    names := names.push ni
    i := i + 1
  let extId := mkIdent `DiscreteMath.ExceptionalAlgebra.AlbertTransport.alb_ext
  elabCommand (← `(theorem $n : $l = $r := $extId $names*))

syntax (name := octPolyIdentity) "oct_poly_identity " ident " : " term:max " = " term:max : command

@[command_elab octPolyIdentity] def elabOctPolyIdentity : CommandElab := fun stx => do
  let n : Ident := ⟨stx[1]⟩
  let l : Term := ⟨stx[3]⟩
  let r : Term := ⟨stx[5]⟩
  let mut names : Array Ident := #[]
  let mut i := 0
  for path in (← octPaths) do
    let ni := mkIdent (n.getId.appendIndexAfter i)
    let lp ← projTerm l path
    let rp ← projTerm r path
    elabCommand (← `(theorem $ni : $lp = $rp := by decide +kernel))
    names := names.push ni
    i := i + 1
  let extId := mkIdent `DiscreteMath.ExceptionalAlgebra.AlbertTransport.oct_ext
  elabCommand (← `(theorem $n : $l = $r := $extId $names*))

syntax (name := matPolyIdentity) "mat_poly_identity " ident " : " term:max " = " term:max : command

@[command_elab matPolyIdentity] def elabMatPolyIdentity : CommandElab := fun stx => do
  let n : Ident := ⟨stx[1]⟩
  let l : Term := ⟨stx[3]⟩
  let r : Term := ⟨stx[5]⟩
  let mut names : Array Ident := #[]
  let mut i := 0
  for path in (← matPaths) do
    let ni := mkIdent (n.getId.appendIndexAfter i)
    let lp ← projTerm l path
    let rp ← projTerm r path
    elabCommand (← `(theorem $ni : $lp = $rp := by decide +kernel))
    names := names.push ni
    i := i + 1
  let extId := mkIdent `DiscreteMath.ExceptionalAlgebra.AlbertTransport.mat_ext72
  elabCommand (← `(theorem $n : $l = $r := $extId $names*))

end DiscreteMath.ExceptionalAlgebra.AlbertTransportMeta
