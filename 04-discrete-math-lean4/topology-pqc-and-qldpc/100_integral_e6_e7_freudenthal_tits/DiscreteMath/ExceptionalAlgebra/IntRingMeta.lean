-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Lean

namespace DiscreteMath.ExceptionalAlgebra.IntRingMeta

open Lean Meta Elab Tactic

def isIntType (e : Expr) : MetaM Bool := do
  let e ← whnfR e
  return e.isConstOf ``Int

def natLitOf? (e : Expr) : MetaM (Option Nat) :=
  match e.rawNatLit? with
  | some v => pure (some v)
  | none => pure e.nat?

def intLit? (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return (← natLitOf? n).isSome
  | _ => return false

def reifyAtom (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Expr := do
  let arr ← atoms.get
  for i in [0:arr.size] do
    if ← isDefEq arr[i]! e then
      return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.atom) (mkNatLit i)
  atoms.set (arr.push e)
  return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.atom) (mkNatLit arr.size)

def castOf (n : Expr) : MetaM Expr :=
  pure (mkApp3 (mkConst ``Nat.cast [Level.zero]) (mkConst ``Int) (mkConst ``instNatCastInt) n)

def reifyNat (atoms : IO.Ref (Array Expr)) : Nat → Expr → MetaM Expr
  | 0, n => do reifyAtom atoms (← castOf n)
  | k + 1, n => do
    match (← natLitOf? n) with
    | some _ => return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.lit) (← castOf n)
    | none =>
      match n.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
        return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.add) (← reifyNat atoms k a) (← reifyNat atoms k b)
      | (``HMul.hMul, #[_, _, _, _, a, b]) =>
        return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.mul) (← reifyNat atoms k a) (← reifyNat atoms k b)
      | (``OfNat.ofNat, #[_, m, _]) =>
        match (← natLitOf? m) with
        | some _ => return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.lit) (← castOf n)
        | none => reifyAtom atoms (← castOf n)
      | _ => reifyAtom atoms (← castOf n)

def reify (atoms : IO.Ref (Array Expr)) : Nat → Expr → MetaM Expr
  | 0, e => reifyAtom atoms e
  | n + 1, e => do
    if ← intLit? e then
      return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.lit) e
    match e.getAppFnArgs with
    | (``Nat.cast, #[_, _, m]) => reifyNat atoms n m
    | (``Int.ofNat, #[m]) => reifyNat atoms n m
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.add) (← reify atoms n a) (← reify atoms n b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.mul) (← reify atoms n a) (← reify atoms n b)
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.sub) (← reify atoms n a) (← reify atoms n b)
    | (``Neg.neg, #[_, _, a]) =>
      return mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.neg) (← reify atoms n a)
    | (``HPow.hPow, #[_, ty, _, _, a, k]) =>
      if (← whnfR ty).isConstOf ``Nat then
        match (← natLitOf? k) with
        | some _ => return mkApp2 (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.pow) (← reify atoms n a) k
        | none => reifyAtom atoms e
      else reifyAtom atoms e
    | _ => reifyAtom atoms e

def ringIntCore (g : MVarId) : MetaM Unit := do
  let t ← instantiateMVars (← whnfR (← g.getType))
  match t.getAppFnArgs with
  | (``Eq, #[ty, lhs, rhs]) =>
    unless ← isIntType ty do throwError "int_ring: not an Int equation"
    let atoms ← IO.mkRef (#[] : Array Expr)
    let e1 ← reify atoms 100000 (← instantiateMVars lhs)
    let e2 ← reify atoms 100000 (← instantiateMVars rhs)
    let arr ← atoms.get
    let ρ ← mkListLit (mkConst ``Int) arr.toList
    let h ← mkEqRefl (mkConst ``Bool.true)
    let pf := mkAppN (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.ring_sound) #[ρ, e1, e2, h]
    let pt ← inferType pf
    unless ← isDefEq pt t do throwError "int_ring: reflection failed"
    let c1 := mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.canon)
      (mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.toPoly) e1)
    let c2 := mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.canon)
      (mkApp (mkConst `DiscreteMath.ExceptionalAlgebra.IntRingNormalizer.RE.toPoly) e2)
    let v1 ← withTransparency .all <| whnf (← mkDecide (← mkEq c1 c2))
    unless v1.isConstOf ``Bool.true do throwError "int_ring: polynomials differ"
    g.assign pf
  | _ => throwError "int_ring: goal is not an equation"

elab "int_ring" : tactic => do
  if (← getGoals).isEmpty then return
  try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
  if (← getGoals).isEmpty then return
  try evalTactic (← `(tactic| simp only [Int.pow_succ, Int.pow_zero])) catch _ => pure ()
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  g.withContext (ringIntCore g)
  replaceMainGoal []

end DiscreteMath.ExceptionalAlgebra.IntRingMeta
