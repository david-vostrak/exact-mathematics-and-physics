-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertDefs
import DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
import DiscreteMath.ExceptionalAlgebra.AlbertStatements
import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements

namespace DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCubicNormDefs
open DiscreteMath.ExceptionalAlgebra.AlbertStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements

structure CubicModuleLaws {V : Type} (S : CubicNormData V) : Prop where
  add_comm : ∀ x y, S.add x y = S.add y x
  add_assoc : ∀ x y z, S.add (S.add x y) z = S.add x (S.add y z)
  smul_one : ∀ x, S.smul 1 x = x
  smul_mul : ∀ s t x, S.smul (s * t) x = S.smul s (S.smul t x)
  smul_add : ∀ t x y, S.smul t (S.add x y) = S.add (S.smul t x) (S.smul t y)
  add_smul : ∀ s t x, S.smul (s + t) x = S.add (S.smul s x) (S.smul t x)
  smul_zero_add : ∀ x y, S.add (S.smul 0 x) y = y

structure IsCubicDualPair {V : Type} (S : CubicNormData V) (g gDual : V → V) : Prop where
  g_add : ∀ x y, g (S.add x y) = S.add (g x) (g y)
  g_smul : ∀ t x, g (S.smul t x) = S.smul t (g x)
  gd_add : ∀ x y, gDual (S.add x y) = S.add (gDual x) (gDual y)
  gd_smul : ∀ t x, gDual (S.smul t x) = S.smul t (gDual x)
  N_g : ∀ x, S.N (g x) = S.N x
  N_gd : ∀ x, S.N (gDual x) = S.N x
  T_dual : ∀ x y, S.T (g x) (gDual y) = S.T x y
  sharp_g : ∀ x, S.sharp (g x) = gDual (S.sharp x)
  sharp_gd : ∀ x, S.sharp (gDual x) = g (S.sharp x)

def Mat3.conjT {R : Type} [Ops R] (P : Mat3 R) : Mat3 R :=
  ⟨Oct.conj P.a11, Oct.conj P.a21, Oct.conj P.a31,
   Oct.conj P.a12, Oct.conj P.a22, Oct.conj P.a32,
   Oct.conj P.a13, Oct.conj P.a23, Oct.conj P.a33⟩

def elemMat01R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, u, Ops.zero,
   Ops.zero, Oct.scalar oneR, Ops.zero,
   Ops.zero, Ops.zero, Oct.scalar oneR⟩

def elemMat10R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, Ops.zero, Ops.zero,
   u, Oct.scalar oneR, Ops.zero,
   Ops.zero, Ops.zero, Oct.scalar oneR⟩

def elemMat12R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, Ops.zero, Ops.zero,
   Ops.zero, Oct.scalar oneR, u,
   Ops.zero, Ops.zero, Oct.scalar oneR⟩

def elemMat21R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, Ops.zero, Ops.zero,
   Ops.zero, Oct.scalar oneR, Ops.zero,
   Ops.zero, u, Oct.scalar oneR⟩

def elemMat20R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, Ops.zero, Ops.zero,
   Ops.zero, Oct.scalar oneR, Ops.zero,
   u, Ops.zero, Oct.scalar oneR⟩

def elemMat02R {R : Type} [Ops R] (oneR : R) (u : Oct R) : Mat3 R :=
  ⟨Oct.scalar oneR, Ops.zero, u,
   Ops.zero, Oct.scalar oneR, Ops.zero,
   Ops.zero, Ops.zero, Oct.scalar oneR⟩

abbrev elemMat01 (u : Oct Int) : Mat3 Int := elemMat01R 1 u
abbrev elemMat10 (u : Oct Int) : Mat3 Int := elemMat10R 1 u
abbrev elemMat12 (u : Oct Int) : Mat3 Int := elemMat12R 1 u
abbrev elemMat21 (u : Oct Int) : Mat3 Int := elemMat21R 1 u
abbrev elemMat20 (u : Oct Int) : Mat3 Int := elemMat20R 1 u
abbrev elemMat02 (u : Oct Int) : Mat3 Int := elemMat02R 1 u

def albZero : Alb Int := ⟨0, 0, 0, Ops.zero, Ops.zero, Ops.zero⟩

def albPerm12 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e2, X.e1, X.e3, Oct.conj X.x2, Oct.conj X.x1, Oct.conj X.x3⟩

def albPerm23 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e1, X.e3, X.e2, Oct.conj X.x1, Oct.conj X.x3, Oct.conj X.x2⟩

def albPerm123 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e2, X.e3, X.e1, X.x2, X.x3, X.x1⟩

def albPerm132 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e3, X.e1, X.e2, X.x3, X.x1, X.x2⟩

def albDiagSign12 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2, X.e3, -X.x1, -X.x2, X.x3⟩

def albDiagSign23 {R : Type} [Ops R] (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2, X.e3, X.x1, -X.x2, -X.x3⟩

def albSpin8 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2, X.e3, (u * X.x1) * u, Oct.conj u * X.x2, X.x3 * Oct.conj u⟩

def albTrialitySim {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, Oct.nrm u * X.e2, Oct.nrm u * X.e3,
   (u * X.x1) * u, Oct.conj u * X.x2, X.x3 * Oct.conj u⟩

def albShear01 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1 + (Oct.dot u X.x3 + Oct.dot u X.x3) + X.e2 * Oct.nrm u, X.e2, X.e3,
   X.x1, X.x2 + Oct.conj (u * X.x1), X.x3 + Oct.smul X.e2 u⟩

def albShear10 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2 + (Oct.dot u (Oct.conj X.x3) + Oct.dot u (Oct.conj X.x3)) + X.e1 * Oct.nrm u, X.e3,
   X.x1 + u * Oct.conj X.x2, X.x2, X.x3 + Oct.smul X.e1 (Oct.conj u)⟩

def albShear12 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2 + (Oct.dot u X.x1 + Oct.dot u X.x1) + X.e3 * Oct.nrm u, X.e3,
   X.x1 + Oct.smul X.e3 u, X.x2, X.x3 + Oct.conj (u * X.x2)⟩

def albShear21 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2, X.e3 + (Oct.dot u (Oct.conj X.x1) + Oct.dot u (Oct.conj X.x1)) + X.e2 * Oct.nrm u,
   X.x1 + Oct.smul X.e2 (Oct.conj u), X.x2 + u * Oct.conj X.x3, X.x3⟩

def albShear20 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1, X.e2, X.e3 + (Oct.dot u X.x2 + Oct.dot u X.x2) + X.e1 * Oct.nrm u,
   X.x1 + Oct.conj (u * X.x3), X.x2 + Oct.smul X.e1 u, X.x3⟩

def albShear02 {R : Type} [Ops R] (u : Oct R) (X : Alb R) : Alb R :=
  ⟨X.e1 + (Oct.dot u (Oct.conj X.x2) + Oct.dot u (Oct.conj X.x2)) + X.e3 * Oct.nrm u, X.e2, X.e3,
   X.x1, X.x2 + Oct.smul X.e3 (Oct.conj u), X.x3 + u * Oct.conj X.x1⟩

inductive E6Gen where
  | perm12
  | perm23
  | perm123
  | perm132
  | diagSign12
  | diagSign23
  | shear01 (u : Oct Int)
  | shear10 (u : Oct Int)
  | shear12 (u : Oct Int)
  | shear21 (u : Oct Int)
  | shear20 (u : Oct Int)
  | shear02 (u : Oct Int)
  deriving DecidableEq, Repr

def evalE6Gen : E6Gen → Alb Int → Alb Int
  | .perm12 => albPerm12
  | .perm23 => albPerm23
  | .perm123 => albPerm123
  | .perm132 => albPerm132
  | .diagSign12 => albDiagSign12
  | .diagSign23 => albDiagSign23
  | .shear01 u => albShear01 u
  | .shear10 u => albShear10 u
  | .shear12 u => albShear12 u
  | .shear21 u => albShear21 u
  | .shear20 u => albShear20 u
  | .shear02 u => albShear02 u

def evalE6GenDual : E6Gen → Alb Int → Alb Int
  | .perm12 => albPerm12
  | .perm23 => albPerm23
  | .perm123 => albPerm123
  | .perm132 => albPerm132
  | .diagSign12 => albDiagSign12
  | .diagSign23 => albDiagSign23
  | .shear01 u => albShear10 (-(Oct.conj u))
  | .shear10 u => albShear01 (-(Oct.conj u))
  | .shear12 u => albShear21 (-(Oct.conj u))
  | .shear21 u => albShear12 (-(Oct.conj u))
  | .shear20 u => albShear02 (-(Oct.conj u))
  | .shear02 u => albShear20 (-(Oct.conj u))

def invE6Gen : E6Gen → E6Gen
  | .perm12 => .perm12
  | .perm23 => .perm23
  | .perm123 => .perm132
  | .perm132 => .perm123
  | .diagSign12 => .diagSign12
  | .diagSign23 => .diagSign23
  | .shear01 u => .shear01 (-u)
  | .shear10 u => .shear10 (-u)
  | .shear12 u => .shear12 (-u)
  | .shear21 u => .shear21 (-u)
  | .shear20 u => .shear20 (-u)
  | .shear02 u => .shear02 (-u)

def evalE6Word : List E6Gen → Alb Int → Alb Int
  | [], X => X
  | g :: gs, X => evalE6Gen g (evalE6Word gs X)

def evalE6WordDual : List E6Gen → Alb Int → Alb Int
  | [], X => X
  | g :: gs, X => evalE6GenDual g (evalE6WordDual gs X)

def invertE6Word (ws : List E6Gen) : List E6Gen :=
  (ws.map invE6Gen).reverse

def ftsAdd {V : Type} (S : CubicNormData V) (v w : FTS V) : FTS V :=
  ⟨v.a + w.a, S.add v.A w.A, S.add v.B w.B, v.b + w.b⟩

def ftsSmul {V : Type} (S : CubicNormData V) (t : Int) (v : FTS V) : FTS V :=
  ⟨t * v.a, S.smul t v.A, S.smul t v.B, t * v.b⟩

def ftsNeg {V : Type} (S : CubicNormData V) (v : FTS V) : FTS V :=
  ftsSmul S (-1) v

def ftsSub {V : Type} (S : CubicNormData V) (v w : FTS V) : FTS V :=
  ftsAdd S v (ftsNeg S w)

def ftsWeylInv {V : Type} (S : CubicNormData V) (v : FTS V) : FTS V :=
  ⟨v.b, S.smul (-1) v.B, v.A, -v.a⟩

def ftsLevi {V : Type} (g gDual : V → V) (v : FTS V) : FTS V :=
  ⟨v.a, g v.A, gDual v.B, v.b⟩

def ftsAdjointK {V : Type} (S : CubicNormData V) (v : FTS V) : FTS V :=
  let d := v.a * v.b - S.T v.A v.B
  ⟨d * v.a + 2 * S.N v.A,
   S.add (S.add (S.smul d v.A) (S.smul (-(2 * v.a)) (S.sharp v.B)))
     (S.smul 2 (S.cross v.B (S.sharp v.A))),
   S.add (S.add (S.smul (-d) v.B) (S.smul (2 * v.b) (S.sharp v.A)))
     (S.smul (-2) (S.cross v.A (S.sharp v.B))),
   -d * v.b - 2 * S.N v.B⟩

inductive E7Gen where
  | weyl
  | weylInv
  | levi (g : E6Gen)
  | phi (C : Alb Int)
  | psi (C : Alb Int)
  deriving DecidableEq, Repr

def evalE7Gen : E7Gen → FTS (Alb Int) → FTS (Alb Int)
  | .weyl => FTS.weyl albertCubicNormData
  | .weylInv => ftsWeylInv albertCubicNormData
  | .levi g => ftsLevi (evalE6Gen g) (evalE6GenDual g)
  | .phi C => FTS.phi albertCubicNormData C
  | .psi C => FTS.psi albertCubicNormData C

def invE7Gen : E7Gen → E7Gen
  | .weyl => .weylInv
  | .weylInv => .weyl
  | .levi g => .levi (invE6Gen g)
  | .phi C => .phi (Alb.smul (-1) C)
  | .psi C => .psi (Alb.smul (-1) C)

def evalE7Word : List E7Gen → FTS (Alb Int) → FTS (Alb Int)
  | [], v => v
  | g :: gs, v => evalE7Gen g (evalE7Word gs v)

def invertE7Word (ws : List E7Gen) : List E7Gen :=
  (ws.map invE7Gen).reverse

def coxCross (C D : Alb Int) : Alb Int :=
  Alb.sub (coxSharp (Alb.add C D)) (Alb.add (coxSharp C) (coxSharp D))

def coxeterCubicNormData : CubicNormData (Alb Int) :=
  ⟨Alb.add, Alb.smul, coxT, coxN, coxSharp, coxCross⟩

def octUnitE0 : Oct Int := ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
def octUnitE1 : Oct Int := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
def octUnitE4 : Oct Int := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

def albBasisE1 : Alb Int := ⟨1, 0, 0, Ops.zero, Ops.zero, Ops.zero⟩
def albBasisE2 : Alb Int := ⟨0, 1, 0, Ops.zero, Ops.zero, Ops.zero⟩
def albBasisE3 : Alb Int := ⟨0, 0, 1, Ops.zero, Ops.zero, Ops.zero⟩
def albDiagUnit : Alb Int := ⟨1, 1, 1, Ops.zero, Ops.zero, Ops.zero⟩

def ftsBasisTop : FTS (Alb Int) := ⟨1, albZero, albZero, 0⟩
def ftsBasisBot : FTS (Alb Int) := ⟨0, albZero, albZero, 1⟩

def CubicDualPairTheoryStatement : Prop :=
  CubicModuleLaws albertCubicNormData ∧
  (∀ (V : Type) (S : CubicNormData V), CubicNormLaws S → CubicModuleLaws S →
    IsCubicDualPair S (fun x => x) (fun x => x) ∧
    (∀ g gDual : V → V, IsCubicDualPair S g gDual → IsCubicDualPair S gDual g) ∧
    (∀ g1 gd1 g2 gd2 : V → V,
      IsCubicDualPair S g1 gd1 → IsCubicDualPair S g2 gd2 →
      IsCubicDualPair S (fun x => g1 (g2 x)) (fun x => gd1 (gd2 x))) ∧
    (∀ g gDual : V → V, IsCubicDualPair S g gDual → ∀ x y : V,
      S.cross (g x) (g y) = gDual (S.cross x y) ∧
      S.cross (gDual x) (gDual y) = g (S.cross x y)))

def E6ZGeneratorsAndRelationsStatement : Prop :=
  IsCubicDualPair albertCubicNormData albPerm12 albPerm12 ∧
  IsCubicDualPair albertCubicNormData albPerm23 albPerm23 ∧
  IsCubicDualPair albertCubicNormData albPerm123 albPerm123 ∧
  IsCubicDualPair albertCubicNormData albPerm132 albPerm132 ∧
  IsCubicDualPair albertCubicNormData albDiagSign12 albDiagSign12 ∧
  IsCubicDualPair albertCubicNormData albDiagSign23 albDiagSign23 ∧
  (∀ u : Oct Int,
    IsCubicDualPair albertCubicNormData (albShear01 u) (albShear10 (-(Oct.conj u))) ∧
    IsCubicDualPair albertCubicNormData (albShear10 u) (albShear01 (-(Oct.conj u))) ∧
    IsCubicDualPair albertCubicNormData (albShear12 u) (albShear21 (-(Oct.conj u))) ∧
    IsCubicDualPair albertCubicNormData (albShear21 u) (albShear12 (-(Oct.conj u))) ∧
    IsCubicDualPair albertCubicNormData (albShear20 u) (albShear02 (-(Oct.conj u))) ∧
    IsCubicDualPair albertCubicNormData (albShear02 u) (albShear20 (-(Oct.conj u)))) ∧
  (∀ u : Oct Int, ∀ X : Alb Int,
    Alb.N (albTrialitySim u X) = (Oct.nrm u * Oct.nrm u) * Alb.N X) ∧
  (∀ u : Oct Int, Oct.nrm u = 1 →
    IsCubicDualPair albertCubicNormData (albSpin8 u) (albSpin8 u) ∧
    (∀ X : Alb Int,
      albSpin8 (Oct.conj u) (albSpin8 u X) = X ∧
      albSpin8 u (albSpin8 (Oct.conj u) X) = X)) ∧
  (∀ u : Oct Int, ∀ X : Alb Int,
    (elemMat01 u * Alb.toMat X) * Mat3.conjT (elemMat01 u) = Alb.toMat (albShear01 u X) ∧
    elemMat01 u * (Alb.toMat X * Mat3.conjT (elemMat01 u)) = Alb.toMat (albShear01 u X) ∧
    (elemMat10 u * Alb.toMat X) * Mat3.conjT (elemMat10 u) = Alb.toMat (albShear10 u X) ∧
    elemMat10 u * (Alb.toMat X * Mat3.conjT (elemMat10 u)) = Alb.toMat (albShear10 u X) ∧
    (elemMat12 u * Alb.toMat X) * Mat3.conjT (elemMat12 u) = Alb.toMat (albShear12 u X) ∧
    elemMat12 u * (Alb.toMat X * Mat3.conjT (elemMat12 u)) = Alb.toMat (albShear12 u X) ∧
    (elemMat21 u * Alb.toMat X) * Mat3.conjT (elemMat21 u) = Alb.toMat (albShear21 u X) ∧
    elemMat21 u * (Alb.toMat X * Mat3.conjT (elemMat21 u)) = Alb.toMat (albShear21 u X) ∧
    (elemMat20 u * Alb.toMat X) * Mat3.conjT (elemMat20 u) = Alb.toMat (albShear20 u X) ∧
    elemMat20 u * (Alb.toMat X * Mat3.conjT (elemMat20 u)) = Alb.toMat (albShear20 u X) ∧
    (elemMat02 u * Alb.toMat X) * Mat3.conjT (elemMat02 u) = Alb.toMat (albShear02 u X) ∧
    elemMat02 u * (Alb.toMat X * Mat3.conjT (elemMat02 u)) = Alb.toMat (albShear02 u X)) ∧
  (∀ u v : Oct Int, ∀ X : Alb Int,
    albShear01 u (albShear01 v X) = albShear01 (u + v) X ∧
    albShear10 u (albShear10 v X) = albShear10 (u + v) X ∧
    albShear12 u (albShear12 v X) = albShear12 (u + v) X ∧
    albShear21 u (albShear21 v X) = albShear21 (u + v) X ∧
    albShear20 u (albShear20 v X) = albShear20 (u + v) X ∧
    albShear02 u (albShear02 v X) = albShear02 (u + v) X ∧
    albShear01 u (albShear12 v (albShear01 (-u) (albShear12 (-v) X))) = albShear02 (u * v) X ∧
    albShear12 u (albShear20 v (albShear12 (-u) (albShear20 (-v) X))) = albShear10 (u * v) X ∧
    albShear20 u (albShear01 v (albShear20 (-u) (albShear01 (-v) X))) = albShear21 (u * v) X)

def E7ZUniversalGeneratorsAndRelationsStatement : Prop :=
  ∀ (V : Type) (S : CubicNormData V), CubicNormLaws S → CubicModuleLaws S →
    (∀ v w : FTS V,
      FTS.q S (FTS.weyl S v) = FTS.q S v ∧
      FTS.omega S (FTS.weyl S v) (FTS.weyl S w) = FTS.omega S v w ∧
      FTS.q S (ftsWeylInv S v) = FTS.q S v ∧
      FTS.omega S (ftsWeylInv S v) (ftsWeylInv S w) = FTS.omega S v w ∧
      FTS.q S (ftsNeg S v) = FTS.q S v ∧
      FTS.omega S (ftsNeg S v) (ftsNeg S w) = FTS.omega S v w ∧
      FTS.weyl S (FTS.weyl S v) = ftsNeg S v ∧
      FTS.weyl S (ftsWeylInv S v) = v ∧
      ftsWeylInv S (FTS.weyl S v) = v) ∧
    (∀ C D : V, ∀ v w : FTS V,
      FTS.q S (FTS.phi S C v) = FTS.q S v ∧
      FTS.omega S (FTS.phi S C v) (FTS.phi S C w) = FTS.omega S v w ∧
      FTS.q S (FTS.psi S C v) = FTS.q S v ∧
      FTS.omega S (FTS.psi S C v) (FTS.psi S C w) = FTS.omega S v w ∧
      FTS.phi S (S.add C D) v = FTS.phi S C (FTS.phi S D v) ∧
      FTS.psi S (S.add C D) v = FTS.psi S C (FTS.psi S D v) ∧
      FTS.phi S (S.smul (-1) C) (FTS.phi S C v) = v ∧
      FTS.psi S (S.smul (-1) C) (FTS.psi S C v) = v ∧
      FTS.weyl S (FTS.phi S C (ftsWeylInv S v)) = FTS.psi S (S.smul (-1) C) v ∧
      FTS.weyl S (FTS.psi S C (ftsWeylInv S v)) = FTS.phi S (S.smul (-1) C) v) ∧
    (∀ g gDual : V → V, IsCubicDualPair S g gDual → ∀ v w : FTS V,
      FTS.q S (ftsLevi g gDual v) = FTS.q S v ∧
      FTS.omega S (ftsLevi g gDual v) (ftsLevi g gDual w) = FTS.omega S v w ∧
      ftsLevi g gDual (FTS.weyl S v) = FTS.weyl S (ftsLevi gDual g v)) ∧
    (∀ g gDual gInv gdInv : V → V,
      IsCubicDualPair S g gDual →
      (∀ x : V, g (gInv x) = x) → (∀ x : V, gDual (gdInv x) = x) →
      ∀ C : V, ∀ v : FTS V,
        ftsLevi g gDual (ftsLevi gInv gdInv v) = v ∧
        ftsLevi g gDual (FTS.phi S C (ftsLevi gInv gdInv v)) = FTS.phi S (gDual C) v ∧
        ftsLevi g gDual (FTS.psi S C (ftsLevi gInv gdInv v)) = FTS.psi S (g C) v)

def FreudenthalQuarticPolarizationStatement : Prop :=
  ∀ (V : Type) (S : CubicNormData V), CubicNormLaws S → CubicModuleLaws S →
    (∀ v : FTS V, FTS.omega S (ftsAdjointK S v) v = 2 * FTS.q S v) ∧
    (∀ v w : FTS V,
      FTS.q S (ftsAdd S v w) - FTS.q S (ftsSub S v w) =
        4 * (FTS.omega S (ftsAdjointK S v) w + FTS.omega S (ftsAdjointK S w) v)) ∧
    (∀ v : FTS V, ftsAdjointK S (FTS.weyl S v) = FTS.weyl S (ftsAdjointK S v)) ∧
    (∀ g gDual : V → V, IsCubicDualPair S g gDual → ∀ v : FTS V,
      ftsAdjointK S (ftsLevi g gDual v) = ftsLevi g gDual (ftsAdjointK S v))

def CoxeterIntegralAlbertE7ZStatement : Prop :=
  CubicNormLaws coxeterCubicNormData ∧
  CubicModuleLaws coxeterCubicNormData ∧
  (∀ C D : Alb Int, Alb.cross (coxAlb C) (coxAlb D) = Alb.smul 2 (coxAlb (coxCross C D))) ∧
  (∀ C : Alb Int, ∀ v w : FTS (Alb Int),
    FTS.q coxeterCubicNormData (FTS.phi coxeterCubicNormData C v) =
      FTS.q coxeterCubicNormData v ∧
    FTS.q coxeterCubicNormData (FTS.psi coxeterCubicNormData C v) =
      FTS.q coxeterCubicNormData v ∧
    FTS.q coxeterCubicNormData (FTS.weyl coxeterCubicNormData v) =
      FTS.q coxeterCubicNormData v ∧
    FTS.omega coxeterCubicNormData (FTS.phi coxeterCubicNormData C v)
        (FTS.phi coxeterCubicNormData C w) =
      FTS.omega coxeterCubicNormData v w ∧
    FTS.omega coxeterCubicNormData (FTS.psi coxeterCubicNormData C v)
        (FTS.psi coxeterCubicNormData C w) =
      FTS.omega coxeterCubicNormData v w ∧
    FTS.omega coxeterCubicNormData (FTS.weyl coxeterCubicNormData v)
        (FTS.weyl coxeterCubicNormData w) =
      FTS.omega coxeterCubicNormData v w)

def ExceptionalGroupWordClosureAndWitnessesStatement : Prop :=
  (∀ ws : List E6Gen,
    IsCubicDualPair albertCubicNormData (evalE6Word ws) (evalE6WordDual ws) ∧
    (∀ X : Alb Int,
      evalE6Word (invertE6Word ws) (evalE6Word ws X) = X ∧
      evalE6Word ws (evalE6Word (invertE6Word ws) X) = X ∧
      evalE6WordDual (invertE6Word ws) (evalE6WordDual ws X) = X ∧
      evalE6WordDual ws (evalE6WordDual (invertE6Word ws) X) = X)) ∧
  (∀ ws : List E7Gen, ∀ v w : FTS (Alb Int),
    FTS.q albertCubicNormData (evalE7Word ws v) = FTS.q albertCubicNormData v ∧
    FTS.omega albertCubicNormData (evalE7Word ws v) (evalE7Word ws w) =
      FTS.omega albertCubicNormData v w ∧
    evalE7Word (invertE7Word ws) (evalE7Word ws v) = v ∧
    evalE7Word ws (evalE7Word (invertE7Word ws) v) = v) ∧
  albPerm12 albBasisE1 = albBasisE2 ∧
  albBasisE1 ≠ albBasisE2 ∧
  albPerm23 albBasisE2 = albBasisE3 ∧
  albBasisE2 ≠ albBasisE3 ∧
  albShear01 octUnitE1 albBasisE2 ≠ albBasisE2 ∧
  albShear10 octUnitE4 albBasisE1 ≠ albBasisE1 ∧
  Oct.nrm octUnitE4 = 1 ∧
  albSpin8 octUnitE4 ⟨0, 0, 0, Ops.zero, octUnitE1, Ops.zero⟩ ≠
    ⟨0, 0, 0, Ops.zero, octUnitE1, Ops.zero⟩ ∧
  FTS.weyl albertCubicNormData ftsBasisTop = ftsBasisBot ∧
  ftsBasisTop ≠ ftsBasisBot ∧
  FTS.phi albertCubicNormData albDiagUnit ftsBasisBot ≠ ftsBasisBot ∧
  FTS.psi albertCubicNormData albDiagUnit ftsBasisTop ≠ ftsBasisTop ∧
  albShear01 octUnitE0 (albShear12 octUnitE0 albBasisE3) ≠
    albShear12 octUnitE0 (albShear01 octUnitE0 albBasisE3) ∧
  FTS.phi albertCubicNormData albDiagUnit (FTS.psi albertCubicNormData albDiagUnit ftsBasisTop) ≠
    FTS.psi albertCubicNormData albDiagUnit (FTS.phi albertCubicNormData albDiagUnit ftsBasisTop)

def ExceptionalCubicAndQuarticZMasterStatement : Prop :=
  CubicDualPairTheoryStatement ∧
  E6ZGeneratorsAndRelationsStatement ∧
  E7ZUniversalGeneratorsAndRelationsStatement ∧
  FreudenthalQuarticPolarizationStatement ∧
  CoxeterIntegralAlbertE7ZStatement ∧
  ExceptionalGroupWordClosureAndWitnessesStatement

end DiscreteMath.ExceptionalAlgebra.ExceptionalCubicAndQuarticZStatements
