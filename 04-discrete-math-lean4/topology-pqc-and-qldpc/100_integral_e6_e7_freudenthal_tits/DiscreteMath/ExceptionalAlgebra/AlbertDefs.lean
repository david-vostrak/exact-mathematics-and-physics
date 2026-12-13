-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertPolyRing

namespace DiscreteMath.ExceptionalAlgebra.AlbertDefs

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing

structure Quat (R : Type) where
  w : R
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

namespace Quat

variable {R : Type} [Ops R]

def add (p q : Quat R) : Quat R := ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩

def sub (p q : Quat R) : Quat R := ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩

def neg (p : Quat R) : Quat R := ⟨-p.w, -p.x, -p.y, -p.z⟩

def mul (p q : Quat R) : Quat R :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

def zero : Quat R := ⟨Ops.zero, Ops.zero, Ops.zero, Ops.zero⟩

instance : Ops (Quat R) where
  add := add
  sub := sub
  mul := mul
  neg := neg
  zero := zero

def conj (p : Quat R) : Quat R := ⟨p.w, -p.x, -p.y, -p.z⟩

def dot (p q : Quat R) : R := p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def smul (r : R) (p : Quat R) : Quat R := ⟨r * p.w, r * p.x, r * p.y, r * p.z⟩

def scalar (r : R) : Quat R := ⟨r, Ops.zero, Ops.zero, Ops.zero⟩

def map {S : Type} (f : R → S) (p : Quat R) : Quat S := ⟨f p.w, f p.x, f p.y, f p.z⟩

end Quat

structure Oct (R : Type) where
  fst : Quat R
  snd : Quat R
  deriving DecidableEq, Repr

namespace Oct

variable {R : Type} [Ops R]

def add (p q : Oct R) : Oct R := ⟨p.fst + q.fst, p.snd + q.snd⟩

def sub (p q : Oct R) : Oct R := ⟨p.fst - q.fst, p.snd - q.snd⟩

def neg (p : Oct R) : Oct R := ⟨-p.fst, -p.snd⟩

def mul (p q : Oct R) : Oct R :=
  ⟨p.fst * q.fst - Quat.conj q.snd * p.snd, q.snd * p.fst + p.snd * Quat.conj q.fst⟩

def zero : Oct R := ⟨Ops.zero, Ops.zero⟩

instance : Ops (Oct R) where
  add := add
  sub := sub
  mul := mul
  neg := neg
  zero := zero

def conj (p : Oct R) : Oct R := ⟨Quat.conj p.fst, -p.snd⟩

def dot (p q : Oct R) : R := Quat.dot p.fst q.fst + Quat.dot p.snd q.snd

def nrm (p : Oct R) : R := dot p p

def re (p : Oct R) : R := p.fst.w

def smul (r : R) (p : Oct R) : Oct R := ⟨Quat.smul r p.fst, Quat.smul r p.snd⟩

def scalar (r : R) : Oct R := ⟨Quat.scalar r, Ops.zero⟩

def map {S : Type} (f : R → S) (p : Oct R) : Oct S := ⟨Quat.map f p.fst, Quat.map f p.snd⟩

end Oct

structure Alb (R : Type) where
  e1 : R
  e2 : R
  e3 : R
  x1 : Oct R
  x2 : Oct R
  x3 : Oct R
  deriving DecidableEq, Repr

namespace Alb

variable {R : Type} [Ops R]

def add (X Y : Alb R) : Alb R :=
  ⟨X.e1 + Y.e1, X.e2 + Y.e2, X.e3 + Y.e3, X.x1 + Y.x1, X.x2 + Y.x2, X.x3 + Y.x3⟩

def sub (X Y : Alb R) : Alb R :=
  ⟨X.e1 - Y.e1, X.e2 - Y.e2, X.e3 - Y.e3, X.x1 - Y.x1, X.x2 - Y.x2, X.x3 - Y.x3⟩

def smul (r : R) (X : Alb R) : Alb R :=
  ⟨r * X.e1, r * X.e2, r * X.e3, Oct.smul r X.x1, Oct.smul r X.x2, Oct.smul r X.x3⟩

def N (X : Alb R) : R :=
  X.e1 * X.e2 * X.e3 - X.e1 * Oct.nrm X.x1 - X.e2 * Oct.nrm X.x2 - X.e3 * Oct.nrm X.x3
    + (Oct.re ((X.x1 * X.x2) * X.x3) + Oct.re ((X.x1 * X.x2) * X.x3))

def sharp (X : Alb R) : Alb R :=
  ⟨X.e2 * X.e3 - Oct.nrm X.x1, X.e3 * X.e1 - Oct.nrm X.x2, X.e1 * X.e2 - Oct.nrm X.x3,
   Oct.conj (X.x2 * X.x3) - Oct.smul X.e1 X.x1,
   Oct.conj (X.x3 * X.x1) - Oct.smul X.e2 X.x2,
   Oct.conj (X.x1 * X.x2) - Oct.smul X.e3 X.x3⟩

def cross (X Y : Alb R) : Alb R :=
  ⟨X.e2 * Y.e3 + Y.e2 * X.e3 - (Oct.dot X.x1 Y.x1 + Oct.dot X.x1 Y.x1),
   X.e3 * Y.e1 + Y.e3 * X.e1 - (Oct.dot X.x2 Y.x2 + Oct.dot X.x2 Y.x2),
   X.e1 * Y.e2 + Y.e1 * X.e2 - (Oct.dot X.x3 Y.x3 + Oct.dot X.x3 Y.x3),
   Oct.conj (X.x2 * Y.x3) + Oct.conj (Y.x2 * X.x3) - Oct.smul X.e1 Y.x1 - Oct.smul Y.e1 X.x1,
   Oct.conj (X.x3 * Y.x1) + Oct.conj (Y.x3 * X.x1) - Oct.smul X.e2 Y.x2 - Oct.smul Y.e2 X.x2,
   Oct.conj (X.x1 * Y.x2) + Oct.conj (Y.x1 * X.x2) - Oct.smul X.e3 Y.x3 - Oct.smul Y.e3 X.x3⟩

def T (X Y : Alb R) : R :=
  X.e1 * Y.e1 + X.e2 * Y.e2 + X.e3 * Y.e3
    + ((Oct.dot X.x1 Y.x1 + Oct.dot X.x2 Y.x2 + Oct.dot X.x3 Y.x3)
      + (Oct.dot X.x1 Y.x1 + Oct.dot X.x2 Y.x2 + Oct.dot X.x3 Y.x3))

def tr (X : Alb R) : R := X.e1 + X.e2 + X.e3

def S2 (X : Alb R) : R :=
  X.e1 * X.e2 + X.e2 * X.e3 + X.e3 * X.e1 - Oct.nrm X.x1 - Oct.nrm X.x2 - Oct.nrm X.x3

def map {S : Type} (f : R → S) (X : Alb R) : Alb S :=
  ⟨f X.e1, f X.e2, f X.e3, Oct.map f X.x1, Oct.map f X.x2, Oct.map f X.x3⟩

end Alb

structure Mat3 (R : Type) where
  a11 : Oct R
  a12 : Oct R
  a13 : Oct R
  a21 : Oct R
  a22 : Oct R
  a23 : Oct R
  a31 : Oct R
  a32 : Oct R
  a33 : Oct R
  deriving DecidableEq, Repr

namespace Mat3

variable {R : Type} [Ops R]

def add (P Q : Mat3 R) : Mat3 R :=
  ⟨P.a11 + Q.a11, P.a12 + Q.a12, P.a13 + Q.a13, P.a21 + Q.a21, P.a22 + Q.a22, P.a23 + Q.a23,
   P.a31 + Q.a31, P.a32 + Q.a32, P.a33 + Q.a33⟩

def sub (P Q : Mat3 R) : Mat3 R :=
  ⟨P.a11 - Q.a11, P.a12 - Q.a12, P.a13 - Q.a13, P.a21 - Q.a21, P.a22 - Q.a22, P.a23 - Q.a23,
   P.a31 - Q.a31, P.a32 - Q.a32, P.a33 - Q.a33⟩

def mul (P Q : Mat3 R) : Mat3 R :=
  ⟨P.a11 * Q.a11 + P.a12 * Q.a21 + P.a13 * Q.a31,
   P.a11 * Q.a12 + P.a12 * Q.a22 + P.a13 * Q.a32,
   P.a11 * Q.a13 + P.a12 * Q.a23 + P.a13 * Q.a33,
   P.a21 * Q.a11 + P.a22 * Q.a21 + P.a23 * Q.a31,
   P.a21 * Q.a12 + P.a22 * Q.a22 + P.a23 * Q.a32,
   P.a21 * Q.a13 + P.a22 * Q.a23 + P.a23 * Q.a33,
   P.a31 * Q.a11 + P.a32 * Q.a21 + P.a33 * Q.a31,
   P.a31 * Q.a12 + P.a32 * Q.a22 + P.a33 * Q.a32,
   P.a31 * Q.a13 + P.a32 * Q.a23 + P.a33 * Q.a33⟩

def neg (P : Mat3 R) : Mat3 R :=
  ⟨-P.a11, -P.a12, -P.a13, -P.a21, -P.a22, -P.a23, -P.a31, -P.a32, -P.a33⟩

def zero : Mat3 R :=
  ⟨Ops.zero, Ops.zero, Ops.zero, Ops.zero, Ops.zero, Ops.zero, Ops.zero, Ops.zero, Ops.zero⟩

instance : Ops (Mat3 R) where
  add := add
  sub := sub
  mul := mul
  neg := neg
  zero := zero

def smul (r : R) (P : Mat3 R) : Mat3 R :=
  ⟨Oct.smul r P.a11, Oct.smul r P.a12, Oct.smul r P.a13, Oct.smul r P.a21, Oct.smul r P.a22,
   Oct.smul r P.a23, Oct.smul r P.a31, Oct.smul r P.a32, Oct.smul r P.a33⟩

def scalar (r : R) : Mat3 R :=
  ⟨Oct.scalar r, Ops.zero, Ops.zero, Ops.zero, Oct.scalar r, Ops.zero, Ops.zero, Ops.zero,
   Oct.scalar r⟩

def map {S : Type} (f : R → S) (P : Mat3 R) : Mat3 S :=
  ⟨P.a11.map f, P.a12.map f, P.a13.map f, P.a21.map f, P.a22.map f, P.a23.map f, P.a31.map f,
   P.a32.map f, P.a33.map f⟩

def retr (P : Mat3 R) : R := Oct.re P.a11 + Oct.re P.a22 + Oct.re P.a33

end Mat3

def Alb.toMat {R : Type} [Ops R] (X : Alb R) : Mat3 R :=
  ⟨Oct.scalar X.e1, X.x3, Oct.conj X.x2, Oct.conj X.x3, Oct.scalar X.e2, X.x1, X.x2, Oct.conj X.x1,
   Oct.scalar X.e3⟩

def Quat.vars (k : Nat) : Quat Poly := ⟨Poly.var k, Poly.var (k + 1), Poly.var (k + 2), Poly.var (k + 3)⟩

def Oct.vars (k : Nat) : Oct Poly := ⟨Quat.vars k, Quat.vars (k + 4)⟩

def Alb.vars (k : Nat) : Alb Poly :=
  ⟨Poly.var k, Poly.var (k + 1), Poly.var (k + 2), Oct.vars (k + 3), Oct.vars (k + 11),
   Oct.vars (k + 19)⟩

def Quat.coords {R : Type} (p : Quat R) : List R := [p.w, p.x, p.y, p.z]

def Oct.coords {R : Type} (p : Oct R) : List R := p.fst.coords ++ p.snd.coords

def Alb.coords {R : Type} (X : Alb R) : List R :=
  [X.e1, X.e2, X.e3] ++ X.x1.coords ++ X.x2.coords ++ X.x3.coords

def env (l : List Int) (i : Nat) : Int := l.getD i 0

end DiscreteMath.ExceptionalAlgebra.AlbertDefs
