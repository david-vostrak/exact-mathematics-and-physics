-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import Sub5FarkasSlot

namespace F2SpaceV8

open Sub5FarkasSlot

theorem nat_contraction_zero {num den lam : Nat} (hlt : num < den)
    (hle : den * lam ≤ num * lam) : lam = 0 := by
  cases lam with
  | zero => rfl
  | succ k =>
    have hmul : num * (k + 1) < den * (k + 1) := Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos k)
    omega

theorem rat_strict_contraction_contra {num den p : Nat} (hlt : num < den) (hpos : 0 < p)
    (hle : den * p ≤ num * p) : False := by
  have hz := nat_contraction_zero hlt hle
  omega

def natGcdList : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl Nat.gcd x

def msbIdx6 (v : Nat) : Nat :=
  if (v >>> 5) &&& 1 == 1 then 5
  else if (v >>> 4) &&& 1 == 1 then 4
  else if (v >>> 3) &&& 1 == 1 then 3
  else if (v >>> 2) &&& 1 == 1 then 2
  else if (v >>> 1) &&& 1 == 1 then 1
  else 0

def rrefReduceVec (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun acc b =>
    if (acc >>> msbIdx6 b) &&& 1 == 1 then acc ^^^ b else acc) v

def insertDesc (v : Nat) : List Nat → List Nat
  | [] => [v]
  | b :: rest => if v ≥ b then v :: b :: rest else b :: insertDesc v rest

def rrefInsert (basis : List Nat) (v : Nat) : List Nat :=
  let v' := rrefReduceVec basis v
  if v' == 0 then basis
  else
    let p := msbIdx6 v'
    let reduced := basis.map (fun b => if (b >>> p) &&& 1 == 1 then b ^^^ v' else b)
    insertDesc v' reduced

def rrefFromVecs (vecs : List Nat) : List Nat :=
  vecs.foldl rrefInsert []

def inSpan (basis : List Nat) (v : Nat) : Bool :=
  rrefReduceVec basis v == 0

def isValidRref (maxElt : Nat) (basis : List Nat) : Bool :=
  basis.all (fun b => 0 < b && b < maxElt) && (rrefFromVecs basis == basis)

def subspaceSubset (b1 b2 : List Nat) : Bool :=
  b1.all (inSpan b2)

def basisSupp (basis : List Nat) : Nat :=
  basis.foldl (· ||| ·) 0

def listGetD (xs : List Nat) (idx : Nat) : Nat :=
  match xs, idx with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, n + 1 => listGetD rest n

inductive SpaceKind where
  | diag6
  | ci4
  | twolaw4
  deriving Repr, BEq

def SpaceKind.maxElt : SpaceKind → Nat
  | .diag6 => 64
  | .ci4 => 32
  | .twolaw4 => 16

def SpaceKind.baseE : SpaceKind → List Nat
  | .diag6 => []
  | .ci4 => [16]
  | .twolaw4 => []

structure SymWitness where
  perm : List Nat
  flip : Bool
  deriving Repr, BEq

def isPerm6 (p : List Nat) : Bool :=
  p.length == 6 && [0, 1, 2, 3, 4, 5].all (fun i => p.contains i)

def isPerm4 (p : List Nat) : Bool :=
  p.length == 4 && [0, 1, 2, 3].all (fun i => p.contains i)

def isPermTwolaw4Full (p : List Nat) : Bool :=
  isPerm4 p &&
  (listGetD p 0 / 2 == listGetD p 1 / 2) &&
  (listGetD p 2 / 2 == listGetD p 3 / 2)

def isPermTwolaw4Diag (p : List Nat) : Bool :=
  isPerm4 p &&
  (listGetD p 0 < 2) && (listGetD p 1 < 2) &&
  (2 ≤ listGetD p 2) && (2 ≤ listGetD p 3)

def applyPerm6Vec (p : List Nat) (v : Nat) : Nat :=
  let step (i : Nat) (acc : Nat) : Nat :=
    if (v >>> i) &&& 1 == 1 then acc ||| (1 <<< listGetD p i) else acc
  step 5 (step 4 (step 3 (step 2 (step 1 (step 0 0)))))

def applyPerm4Vec (p : List Nat) (v : Nat) : Nat :=
  let step (i : Nat) (acc : Nat) : Nat :=
    if (v >>> i) &&& 1 == 1 then acc ||| (1 <<< listGetD p i) else acc
  step 3 (step 2 (step 1 (step 0 0)))

def popParity4 (v : Nat) : Bool :=
  let b0 := v &&& 1
  let b1 := (v >>> 1) &&& 1
  let b2 := (v >>> 2) &&& 1
  let b3 := (v >>> 3) &&& 1
  ((b0 ^^^ b1 ^^^ b2 ^^^ b3) == 1)

def applySymCi4Vec (sw : SymWitness) (v : Nat) : Nat :=
  let low := applyPerm4Vec sw.perm (v &&& 15)
  let cBit := v &&& 16
  let res := low ||| cBit
  if sw.flip && popParity4 low then res ^^^ 16 else res

def isValidSym (sp : SpaceKind) (sw : SymWitness) : Bool :=
  match sp with
  | .diag6 => (!sw.flip) && isPerm6 sw.perm
  | .ci4 => isPerm4 sw.perm
  | .twolaw4 => (!sw.flip) && isPermTwolaw4Full sw.perm

def isValidDiagSym (sp : SpaceKind) (sw : SymWitness) : Bool :=
  match sp with
  | .diag6 => (!sw.flip) && isPerm6 sw.perm
  | .ci4 => (!sw.flip) && isPerm4 sw.perm
  | .twolaw4 => (!sw.flip) && isPermTwolaw4Diag sw.perm

def applySymVec (sp : SpaceKind) (sw : SymWitness) (v : Nat) : Nat :=
  match sp with
  | .diag6 => applyPerm6Vec sw.perm v
  | .ci4 => applySymCi4Vec sw v
  | .twolaw4 => applyPerm4Vec sw.perm v

def applySymBasis (sp : SpaceKind) (sw : SymWitness) (b : List Nat) : List Nat :=
  rrefFromVecs (b.map (applySymVec sp sw))

def canonEntries (ts : List SparseTerm) : List SparseTerm :=
  mergeTerms ts []

def mkCanonRow (ts : List SparseTerm) (rhs : Int) : LinRow :=
  { entries := canonEntries ts, rhs := rhs }

def rowMatches (expected actual : LinRow) : Bool :=
  expected.rhs == actual.rhs && (canonEntries expected.entries == canonEntries actual.entries)

inductive BitTrie (α : Type) where
  | empty : BitTrie α
  | node : Option α → BitTrie α → BitTrie α → BitTrie α
  deriving Repr

def BitTrie.lookup {α : Type} : BitTrie α → Nat → Option α
  | .empty, _ => none
  | .node v l r, n =>
    if n == 0 then v
    else if (n &&& 1) == 0 then l.lookup (n >>> 1)
    else r.lookup (n >>> 1)

structure OrbRef where
  oid : Nat
  sw : SymWitness
  deriving Repr, BEq

structure CosetRef where
  tid : Nat
  sw : SymWitness
  deriving Repr, BEq

def checkOrbRef (sp : SpaceKind) (orbTbl : BitTrie (List Nat))
    (basis : List Nat) (ref : OrbRef) : Bool :=
  isValidRref sp.maxElt basis &&
  isValidSym sp ref.sw &&
  match orbTbl.lookup ref.oid with
  | none => false
  | some rep => applySymBasis sp ref.sw basis == rep

def checkCosetRef (sp : SpaceKind) (cosTbl : BitTrie (Nat × List Nat))
    (v : Nat) (bE : List Nat) (ref : CosetRef) : Bool :=
  0 < v && v < sp.maxElt &&
  isValidRref sp.maxElt bE &&
  !inSpan bE v &&
  isValidSym sp ref.sw &&
  match cosTbl.lookup ref.tid with
  | none => false
  | some (cRep, bERep) =>
    let bE' := applySymBasis sp ref.sw bE
    let v' := rrefReduceVec bE' (applySymVec sp ref.sw v)
    bE' == bERep && v' == cRep

def blocksDisjoint (sp : SpaceKind) (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat) : Bool :=
  match sp with
  | .ci4 =>
    let s1 := (v1 ||| basisSupp bE1) &&& 15
    let s2 := (v2 ||| basisSupp bE2) &&& 15
    inSpan bE1 16 && inSpan bE2 16 && ((s1 &&& s2) == 0)
  | .diag6 | .twolaw4 =>
    let s1 := v1 ||| basisSupp bE1
    let s2 := v2 ||| basisSupp bE2
    (s1 &&& s2) == 0

def fixesBasisPointwise (sp : SpaceKind) (baseE : List Nat) (sw : SymWitness) : Bool :=
  baseE.all (fun b => applySymVec sp sw b == b)

def fixesBaseEPointwise (sp : SpaceKind) (sw : SymWitness) : Bool :=
  fixesBasisPointwise sp sp.baseE sw

def checkIidCopySymWithBase (sp : SpaceKind) (baseE : List Nat)
    (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
    (swCopy : SymWitness) : Bool :=
  isValidDiagSym sp swCopy &&
  fixesBasisPointwise sp baseE swCopy &&
  (applySymBasis sp swCopy bE1 == bE2) &&
  (rrefReduceVec bE2 (applySymVec sp swCopy v1) == rrefReduceVec bE2 v2)

def checkIidCopySym (sp : SpaceKind) (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
    (swCopy : SymWitness) : Bool :=
  checkIidCopySymWithBase sp sp.baseE v1 bE1 v2 bE2 swCopy

def rowScale : Int := 200
def halfScale : Int := 100

structure CycParam200 where
  a200 : Int
  b200 : Int
  deriving Repr, BEq

def lookupCycParam (ps : List CycParam200) (idx : Nat) : Option CycParam200 :=
  match ps, idx with
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: rest, n + 1 => lookupCycParam rest n

inductive RowProvF2 where
  | hZero (r0 : OrbRef)
  | indepDiag6 (rAll rSingle : OrbRef)
  | indepCi4 (rAll rAC rC : OrbRef)
  | indepTwolaw4 (rAll rX rY : OrbRef)
  | tauGauge (v : Nat) (bE : List Nat) (rt : CosetRef)
  | normDiag6 (rX12 rX : OrbRef)
  | normCi4 (cycIdx : Nat) (rA rB rC rAB : OrbRef)
  | normTwolaw4 (rXY rX rY : OrbRef)
  | mono (bM bA : List Nat) (rM rA : OrbRef)
  | submod (bM bA bB bAB : List Nat) (rM rA rB rAB : OrbRef)
  | condUp (c : Nat) (bE bEp : List Nat) (rTp rTe : CosetRef) (rE rEp rEv rEpv : OrbRef)
  | condLo (c : Nat) (bE bEp : List Nat) (rTp rTe : CosetRef) (rE rEp rEv rEpv : OrbRef)
  | convUp (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
           (rT12 rTp : CosetRef) (r12 rE12 r1 rE1 : OrbRef)
  | convLo (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
           (rT12 rTp : CosetRef) (r12 rE12 r1 rE1 : OrbRef)
  | diag (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat) (swCopy : SymWitness)
         (rT1 rT2 : CosetRef) (r12 rE12 r1 rE1 : OrbRef)
  | posteriorEnsembleDiag (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat) (swCopy : SymWitness)
         (rT1 rT2 : CosetRef) (r12 rE12 r1 rE1 : OrbRef)
  | twolaw (v1 : Nat) (bE1 : List Nat) (v2 : Nat) (bE2 : List Nat)
           (rT1 rT2 : CosetRef) (r12 rE12 r1 rE1 r2 rE2 : OrbRef)
  | cycInst (cycIdx : Nat) (a b c : Nat) (bE : List Nat)
            (rTac : CosetRef) (rE rEa rEb rEc rEab : OrbRef)
  deriving Repr

def verifyRowProvF2 (sp : SpaceKind) (allowO23 : Bool) (offT idxM : Nat)
    (c200 c2law200 c2lawHalf : Int) (cycParams : List CycParam200)
    (orbTbl : BitTrie (List Nat)) (cosTbl : BitTrie (Nat × List Nat))
    (prov : RowProvF2) (actual : LinRow) : Bool :=
  let chkO := checkOrbRef sp orbTbl
  let chkT := checkCosetRef sp cosTbl
  match prov with
  | .hZero r0 =>
    chkO [] r0 &&
    rowMatches (mkCanonRow [(r0.oid, rowScale)] 0) actual
  | .indepDiag6 rAll rSingle =>
    (sp == .diag6) &&
    chkO [32, 16, 8, 4, 2, 1] rAll &&
    chkO [1] rSingle &&
    rowMatches (mkCanonRow [(rAll.oid, rowScale), (rSingle.oid, -6 * rowScale)] 0) actual
  | .indepCi4 rAll rAC rC =>
    (sp == .ci4) &&
    chkO [16, 8, 4, 2, 1] rAll &&
    chkO [16, 1] rAC &&
    chkO [16] rC &&
    rowMatches (mkCanonRow [(rAll.oid, rowScale), (rAC.oid, -4 * rowScale), (rC.oid, 3 * rowScale)] 0) actual
  | .indepTwolaw4 rAll rX rY =>
    (sp == .twolaw4) &&
    chkO [8, 4, 2, 1] rAll &&
    chkO [1] rX &&
    chkO [4] rY &&
    rowMatches (mkCanonRow [(rAll.oid, rowScale), (rX.oid, -2 * rowScale), (rY.oid, -2 * rowScale)] 0) actual
  | .tauGauge v bE rt =>
    let expectedOk := (v == 1) && (bE == sp.baseE)
    expectedOk && chkT v bE rt &&
    rowMatches (mkCanonRow [(offT + rt.tid, rowScale)] 0) actual
  | .normDiag6 rX12 rX =>
    (sp == .diag6) &&
    chkO [3] rX12 &&
    chkO [1] rX &&
    rowMatches (mkCanonRow [(rX12.oid, rowScale), (rX.oid, -rowScale)] rowScale) actual
  | .normCi4 ci rA rB rC rAB =>
    (sp == .ci4) &&
    match lookupCycParam cycParams ci with
    | none => false
    | some p =>
      chkO [1] rA && chkO [17] rB && chkO [16] rC && chkO [16, 1] rAB &&
      let ab := p.a200 + p.b200
      let a2b := p.a200 + 2 * p.b200
      rowMatches (mkCanonRow [(rA.oid, ab), (rB.oid, ab), (rC.oid, 2 * p.b200), (rAB.oid, -a2b)] rowScale) actual
  | .normTwolaw4 rXY rX rY =>
    (sp == .twolaw4) &&
    chkO [5] rXY &&
    chkO [1] rX &&
    chkO [4] rY &&
    rowMatches (mkCanonRow [(rXY.oid, rowScale), (rX.oid, -halfScale), (rY.oid, -halfScale)] rowScale) actual
  | .mono bM bA rM rA =>
    subspaceSubset bM bA && bA.length == bM.length + 1 &&
    chkO bM rM && chkO bA rA &&
    rowMatches (mkCanonRow [(rM.oid, rowScale), (rA.oid, -rowScale)] 0) actual
  | .submod bM bA bB bAB rM rA rB rAB =>
    subspaceSubset bM bA && subspaceSubset bM bB &&
    bA.length == bM.length + 1 && bB.length == bM.length + 1 &&
    bAB == rrefFromVecs (bA ++ bB) && bAB.length == bM.length + 2 &&
    chkO bM rM && chkO bA rA && chkO bB rB && chkO bAB rAB &&
    rowMatches (mkCanonRow [(rM.oid, rowScale), (rAB.oid, rowScale), (rA.oid, -rowScale), (rB.oid, -rowScale)] 0) actual
  | .condUp c bE bEp rTp rTe rE rEp rEv rEpv =>
    subspaceSubset bE bEp && bEp.length == bE.length + 1 &&
    chkT c bEp rTp && chkT c bE rTe &&
    chkO bE rE && chkO bEp rEp &&
    chkO (rrefInsert bE c) rEv && chkO (rrefInsert bEp c) rEpv &&
    rowMatches (mkCanonRow [
      (offT + rTp.tid, rowScale), (offT + rTe.tid, -rowScale),
      (rEv.oid, -halfScale), (rE.oid, halfScale),
      (rEpv.oid, halfScale), (rEp.oid, -halfScale)
    ] 0) actual
  | .condLo c bE bEp rTp rTe rE rEp rEv rEpv =>
    subspaceSubset bE bEp && bEp.length == bE.length + 1 &&
    chkT c bEp rTp && chkT c bE rTe &&
    chkO bE rE && chkO bEp rEp &&
    chkO (rrefInsert bE c) rEv && chkO (rrefInsert bEp c) rEpv &&
    rowMatches (mkCanonRow [
      (offT + rTe.tid, rowScale), (offT + rTp.tid, -rowScale),
      (rEv.oid, -halfScale), (rE.oid, halfScale),
      (rEpv.oid, halfScale), (rEp.oid, -halfScale)
    ] 0) actual
  | .convUp v1 bE1 v2 bE2 rT12 rTp r12 rE12 r1 rE1 =>
    let bE12 := rrefFromVecs (bE1 ++ bE2)
    let v12 := v1 ^^^ v2
    blocksDisjoint sp v1 bE1 v2 bE2 &&
    chkT v12 bE12 rT12 && chkT v1 bE1 rTp &&
    chkO (rrefInsert bE12 v12) r12 && chkO bE12 rE12 &&
    chkO (rrefInsert bE1 v1) r1 && chkO bE1 rE1 &&
    rowMatches (mkCanonRow [
      (offT + rT12.tid, rowScale), (offT + rTp.tid, -rowScale),
      (r12.oid, -halfScale), (rE12.oid, halfScale),
      (r1.oid, halfScale), (rE1.oid, -halfScale)
    ] 0) actual
  | .convLo v1 bE1 v2 bE2 rT12 rTp r12 rE12 r1 rE1 =>
    let bE12 := rrefFromVecs (bE1 ++ bE2)
    let v12 := v1 ^^^ v2
    blocksDisjoint sp v1 bE1 v2 bE2 &&
    chkT v12 bE12 rT12 && chkT v1 bE1 rTp &&
    chkO (rrefInsert bE12 v12) r12 && chkO bE12 rE12 &&
    chkO (rrefInsert bE1 v1) r1 && chkO bE1 rE1 &&
    rowMatches (mkCanonRow [
      (offT + rTp.tid, rowScale), (offT + rT12.tid, -rowScale),
      (r12.oid, -halfScale), (rE12.oid, halfScale),
      (r1.oid, halfScale), (rE1.oid, -halfScale)
    ] 0) actual
  | .diag v1 bE1 v2 bE2 swCopy rT1 rT2 r12 rE12 r1 rE1 =>

    let bE12 := rrefFromVecs (bE1 ++ bE2)
    let v12 := v1 ^^^ v2
    (bE1 == sp.baseE) && (bE2 == sp.baseE) &&
    blocksDisjoint sp v1 bE1 v2 bE2 &&
    checkIidCopySym sp v1 bE1 v2 bE2 swCopy &&
    chkT v1 bE1 rT1 && chkT v2 bE2 rT2 && (rT1.tid == rT2.tid) &&
    chkO (rrefInsert bE12 v12) r12 && chkO bE12 rE12 &&
    chkO (rrefInsert bE1 v1) r1 && chkO bE1 rE1 &&
    rowMatches (mkCanonRow [
      (idxM, rowScale), (offT + rT1.tid, -2 * rowScale),
      (r12.oid, -c200), (rE12.oid, c200),
      (r1.oid, c200), (rE1.oid, -c200)
    ] 0) actual
  | .posteriorEnsembleDiag v1 bE1 v2 bE2 swCopy rT1 rT2 r12 rE12 r1 rE1 =>

    let bE12 := rrefFromVecs (bE1 ++ bE2)
    let v12 := v1 ^^^ v2
    allowO23 &&
    blocksDisjoint sp v1 bE1 v2 bE2 &&
    checkIidCopySym sp v1 bE1 v2 bE2 swCopy &&
    chkT v1 bE1 rT1 && chkT v2 bE2 rT2 && (rT1.tid == rT2.tid) &&
    chkO (rrefInsert bE12 v12) r12 && chkO bE12 rE12 &&
    chkO (rrefInsert bE1 v1) r1 && chkO bE1 rE1 &&
    rowMatches (mkCanonRow [
      (idxM, rowScale), (offT + rT1.tid, -2 * rowScale),
      (r12.oid, -c200), (rE12.oid, c200),
      (r1.oid, c200), (rE1.oid, -c200)
    ] 0) actual
  | .twolaw v1 bE1 v2 bE2 rT1 rT2 r12 rE12 r1 rE1 r2 rE2 =>
    let bE12 := rrefFromVecs (bE1 ++ bE2)
    let v12 := v1 ^^^ v2
    decide (0 < c2law200 ∧ 2 * c2lawHalf == c2law200) &&
    blocksDisjoint sp v1 bE1 v2 bE2 &&
    chkT v1 bE1 rT1 && chkT v2 bE2 rT2 &&
    chkO (rrefInsert bE12 v12) r12 && chkO bE12 rE12 &&
    chkO (rrefInsert bE1 v1) r1 && chkO bE1 rE1 &&
    chkO (rrefInsert bE2 v2) r2 && chkO bE2 rE2 &&
    rowMatches (mkCanonRow [
      (idxM, rowScale), (offT + rT1.tid, -rowScale), (offT + rT2.tid, -rowScale),
      (r12.oid, -c2law200), (rE12.oid, c2law200),
      (r1.oid, c2lawHalf), (rE1.oid, -c2lawHalf),
      (r2.oid, c2lawHalf), (rE2.oid, -c2lawHalf)
    ] 0) actual
  | .cycInst ci a b c bE rTac rE rEa rEb rEc rEab =>
    match lookupCycParam cycParams ci with
    | none => false
    | some p =>
      let bEa := rrefInsert bE a
      let bEb := rrefInsert bE b
      let bEc := rrefInsert bE c
      let bEab := rrefInsert bEa b
      0 < a && a < sp.maxElt && 0 < b && b < sp.maxElt && 0 < c && c < sp.maxElt &&
      inSpan bE (a ^^^ b ^^^ c) &&
      !inSpan bE a && !inSpan bE b && !inSpan bE c &&
      chkT a bEc rTac &&
      chkO bE rE && chkO bEa rEa && chkO bEb rEb && chkO bEc rEc && chkO bEab rEab &&
      let ab := p.a200 + p.b200
      let a2b := p.a200 + 2 * p.b200
      rowMatches (mkCanonRow [
        (idxM, rowScale), (offT + rTac.tid, -2 * rowScale),
        (rEa.oid, -ab), (rEb.oid, -ab), (rEc.oid, -2 * p.b200),
        (rE.oid, a2b), (rEab.oid, a2b)
      ] 0) actual

def verifyRowListF2 (sp : SpaceKind) (allowO23 : Bool) (offT idxM : Nat)
    (c200 c2law200 c2lawHalf : Int) (cycParams : List CycParam200)
    (orbTbl : BitTrie (List Nat)) (cosTbl : BitTrie (Nat × List Nat))
    (provs : List RowProvF2) (rows : List WeightedRow) : Bool :=
  match provs, rows with
  | [], [] => true
  | p :: ps, r :: rs =>
    verifyRowProvF2 sp allowO23 offT idxM c200 c2law200 c2lawHalf cycParams orbTbl cosTbl p r.row &&
    verifyRowListF2 sp allowO23 offT idxM c200 c2law200 c2lawHalf cycParams orbTbl cosTbl ps rs
  | _, _ => false

theorem bundleC_universal_symbolic_c_plus_1 {R : Type} [G : OrdAddGroupUnit R]
    (cNum cDen : Int) (hcNum : 0 ≤ cNum) (hcDen : 0 < cDen)
    (M tauX tauY tauS tauXS d1 d2 dXY : R)
    (hdiag : G.le (zsmul cDen M) (G.add (zsmul (2 * cDen) tauS) (zsmul cNum d1)))
    (ho23 : G.le (zsmul cDen M) (G.add (zsmul (2 * cDen) tauXS) (zsmul cNum d2)))
    (hsubmod : G.le (G.add d1 d2) (zsmul 2 dXY))
    (hconv : G.le (zsmul 2 tauS) (G.add (G.add tauX tauY) dXY))
    (hcond : G.le (zsmul 2 tauXS) (G.add (G.add tauX tauY) dXY)) :
    G.le (zsmul (2 * cDen) M)
      (G.add (zsmul (2 * cDen) (G.add tauX tauY)) (zsmul (2 * (cNum + cDen)) dXY)) := by

  have h12 := add_le_add hdiag ho23
  rw [← zsmul_add_left] at h12
  have h2d : cDen + cDen = 2 * cDen := by omega
  rw [h2d] at h12

  have hrearr :
      G.add (G.add (zsmul (2 * cDen) tauS) (zsmul cNum d1))
            (G.add (zsmul (2 * cDen) tauXS) (zsmul cNum d2)) =
      G.add (G.add (zsmul (2 * cDen) tauS) (zsmul (2 * cDen) tauXS))
            (G.add (zsmul cNum d1) (zsmul cNum d2)) := by
    calc G.add (G.add (zsmul (2 * cDen) tauS) (zsmul cNum d1))
               (G.add (zsmul (2 * cDen) tauXS) (zsmul cNum d2))
        = G.add (zsmul (2 * cDen) tauS)
                (G.add (zsmul cNum d1) (G.add (zsmul (2 * cDen) tauXS) (zsmul cNum d2))) :=
            G.add_assoc _ _ _
      _ = G.add (zsmul (2 * cDen) tauS)
                (G.add (G.add (zsmul cNum d1) (zsmul (2 * cDen) tauXS)) (zsmul cNum d2)) := by
            rw [G.add_assoc]
      _ = G.add (zsmul (2 * cDen) tauS)
                (G.add (G.add (zsmul (2 * cDen) tauXS) (zsmul cNum d1)) (zsmul cNum d2)) := by
            rw [G.add_comm (zsmul cNum d1) (zsmul (2 * cDen) tauXS)]
      _ = G.add (zsmul (2 * cDen) tauS)
                (G.add (zsmul (2 * cDen) tauXS) (G.add (zsmul cNum d1) (zsmul cNum d2))) := by
            rw [G.add_assoc]
      _ = G.add (G.add (zsmul (2 * cDen) tauS) (zsmul (2 * cDen) tauXS))
                (G.add (zsmul cNum d1) (zsmul cNum d2)) := (G.add_assoc _ _ _).symm
  rw [hrearr, ← zsmul_add_right cNum d1 d2] at h12

  let sXY := G.add tauX tauY
  have htau_sum : G.le (G.add (zsmul 2 tauS) (zsmul 2 tauXS))
                       (G.add (zsmul 2 sXY) (zsmul 2 dXY)) := by
    have hcc := add_le_add hconv hcond
    have hr : G.add (G.add sXY dXY) (G.add sXY dXY) =
              G.add (zsmul 2 sXY) (zsmul 2 dXY) := by
      have h2x : zsmul 2 sXY = G.add sXY sXY := by simp [zsmul, nsmul, G.zero_add]
      have h2d' : zsmul 2 dXY = G.add dXY dXY := by simp [zsmul, nsmul, G.zero_add]
      rw [h2x, h2d']
      calc G.add (G.add sXY dXY) (G.add sXY dXY)
          = G.add sXY (G.add dXY (G.add sXY dXY)) := G.add_assoc _ _ _
        _ = G.add sXY (G.add (G.add dXY sXY) dXY) := by rw [← G.add_assoc dXY sXY dXY]
        _ = G.add sXY (G.add (G.add sXY dXY) dXY) := by rw [G.add_comm dXY sXY]
        _ = G.add sXY (G.add sXY (G.add dXY dXY)) := by rw [G.add_assoc sXY dXY dXY]
        _ = G.add (G.add sXY sXY) (G.add dXY dXY) := (G.add_assoc _ _ _).symm
    change G.le (G.add (zsmul 2 tauS) (zsmul 2 tauXS)) (G.add (G.add sXY dXY) (G.add sXY dXY)) at hcc
    rw [hr] at hcc
    exact hcc
  have htau_scaled := zsmul_mono_of_nonneg (by omega : 0 ≤ cDen) htau_sum
  rw [zsmul_add_right, zsmul_add_right, ← zsmul_mul, ← zsmul_mul, ← zsmul_mul, ← zsmul_mul] at htau_scaled
  have hc2 : cDen * 2 = 2 * cDen := by omega
  rw [hc2] at htau_scaled

  have hd_scaled := zsmul_mono_of_nonneg hcNum hsubmod
  rw [← zsmul_mul] at hd_scaled

  have hcomb := G.le_trans h12 (add_le_add htau_scaled hd_scaled)
  rw [G.add_assoc, ← zsmul_add_left] at hcomb
  have hcoef : 2 * cDen + cNum * 2 = 2 * (cNum + cDen) := by omega
  rw [hcoef] at hcomb
  exact hcomb

structure AffineWeightedRow where
  wC : Int
  w0 : Int
  row0 : LinRow
  rowC : LinRow
  deriving Repr, DecidableEq

def combineAffineRows (rows : List AffineWeightedRow) :
    Bool × List SparseTerm × Int × List SparseTerm × Int :=
  rows.foldl (fun (ok, t1, r1, t0, r0) ar =>
    let noQuad := (ar.wC == (0 : Int)) || (ar.rowC.entries.isEmpty && (ar.rowC.rhs == (0 : Int)))
    let t1' := mergeTerms (scaleTerms ar.wC ar.row0.entries) (mergeTerms (scaleTerms ar.w0 ar.rowC.entries) t1)
    let r1' := r1 + ar.wC * ar.row0.rhs + ar.w0 * ar.rowC.rhs
    let t0' := mergeTerms (scaleTerms ar.w0 ar.row0.entries) t0
    let r0' := r0 + ar.w0 * ar.row0.rhs
    (ok && noQuad, t1', r1', t0', r0')) (true, [], (0 : Int), [], (0 : Int))

def verifySymbolicAffineDual (idxM : Nat) (scaleM rhsC rhs0 : Int)
    (ubRows eqRows : List AffineWeightedRow) : Bool :=
  let ubPos := ubRows.all (fun ar => decide (0 ≤ ar.wC ∧ 0 ≤ ar.w0))
  let (ok, t1, r1, t0, r0) := combineAffineRows (ubRows ++ eqRows)
  ubPos && ok &&
  (t1 == []) && (r1 == rhsC) &&
  (t0 == [(idxM, scaleM)]) && (r0 == rhs0)

end F2SpaceV8
