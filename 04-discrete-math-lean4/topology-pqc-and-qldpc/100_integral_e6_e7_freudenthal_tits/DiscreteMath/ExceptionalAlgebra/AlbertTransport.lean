-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertTransportMeta
import DiscreteMath.ExceptionalAlgebra.AlbertDefs

namespace DiscreteMath.ExceptionalAlgebra.AlbertTransport

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs

variable {R S : Type} [Ops R] [Ops S] {f : R → S}

theorem quat_map_add (hf : IsHom f) (p q : Quat R) : (p + q).map f = p.map f + q.map f := by
  show Quat.map f (Quat.add p q) = Quat.add (Quat.map f p) (Quat.map f q)
  simp only [Quat.map, Quat.add, hf.add]

theorem quat_map_sub (hf : IsHom f) (p q : Quat R) : (p - q).map f = p.map f - q.map f := by
  show Quat.map f (Quat.sub p q) = Quat.sub (Quat.map f p) (Quat.map f q)
  simp only [Quat.map, Quat.sub, hf.sub]

theorem quat_map_neg (hf : IsHom f) (p : Quat R) : (-p).map f = -(p.map f) := by
  show Quat.map f (Quat.neg p) = Quat.neg (Quat.map f p)
  simp only [Quat.map, Quat.neg, hf.neg]

theorem quat_map_mul (hf : IsHom f) (p q : Quat R) : (p * q).map f = p.map f * q.map f := by
  show Quat.map f (Quat.mul p q) = Quat.mul (Quat.map f p) (Quat.map f q)
  simp only [Quat.map, Quat.mul, hf.add, hf.sub, hf.mul]

theorem quat_map_zero (hf : IsHom f) : (Ops.zero : Quat R).map f = Ops.zero := by
  show Quat.map f Quat.zero = Quat.zero
  simp only [Quat.map, Quat.zero, hf.zero]

theorem quat_map_conj (hf : IsHom f) (p : Quat R) : (Quat.conj p).map f = Quat.conj (p.map f) := by
  simp only [Quat.map, Quat.conj, hf.neg]

theorem quat_map_dot (hf : IsHom f) (p q : Quat R) : f (Quat.dot p q) = Quat.dot (p.map f) (q.map f) := by
  simp only [Quat.map, Quat.dot, hf.add, hf.mul]

theorem quat_map_smul (hf : IsHom f) (r : R) (p : Quat R) :
    (Quat.smul r p).map f = Quat.smul (f r) (p.map f) := by
  simp only [Quat.map, Quat.smul, hf.mul]

theorem quat_map_scalar (hf : IsHom f) (r : R) : (Quat.scalar r).map f = Quat.scalar (f r) := by
  simp only [Quat.map, Quat.scalar, hf.zero]

theorem oct_map_add (hf : IsHom f) (p q : Oct R) : (p + q).map f = p.map f + q.map f := by
  show Oct.map f (Oct.add p q) = Oct.add (Oct.map f p) (Oct.map f q)
  simp only [Oct.map, Oct.add, quat_map_add hf]

theorem oct_map_sub (hf : IsHom f) (p q : Oct R) : (p - q).map f = p.map f - q.map f := by
  show Oct.map f (Oct.sub p q) = Oct.sub (Oct.map f p) (Oct.map f q)
  simp only [Oct.map, Oct.sub, quat_map_sub hf]

theorem oct_map_neg (hf : IsHom f) (p : Oct R) : (-p).map f = -(p.map f) := by
  show Oct.map f (Oct.neg p) = Oct.neg (Oct.map f p)
  simp only [Oct.map, Oct.neg, quat_map_neg hf]

theorem oct_map_mul (hf : IsHom f) (p q : Oct R) : (p * q).map f = p.map f * q.map f := by
  show Oct.map f (Oct.mul p q) = Oct.mul (Oct.map f p) (Oct.map f q)
  simp only [Oct.map, Oct.mul, quat_map_add hf, quat_map_sub hf, quat_map_mul hf, quat_map_conj hf]

theorem oct_map_zero (hf : IsHom f) : (Ops.zero : Oct R).map f = Ops.zero := by
  show Oct.map f Oct.zero = Oct.zero
  simp only [Oct.map, Oct.zero, quat_map_zero hf]

theorem oct_map_conj (hf : IsHom f) (p : Oct R) : (Oct.conj p).map f = Oct.conj (p.map f) := by
  simp only [Oct.map, Oct.conj, quat_map_conj hf, quat_map_neg hf]

theorem oct_map_dot (hf : IsHom f) (p q : Oct R) : f (Oct.dot p q) = Oct.dot (p.map f) (q.map f) := by
  simp only [Oct.map, Oct.dot, hf.add, quat_map_dot hf]

theorem oct_map_nrm (hf : IsHom f) (p : Oct R) : f (Oct.nrm p) = Oct.nrm (p.map f) :=
  oct_map_dot hf p p

omit [Ops R] [Ops S] in
theorem oct_map_re (p : Oct R) : f (Oct.re p) = Oct.re (p.map f) := rfl

theorem oct_map_smul (hf : IsHom f) (r : R) (p : Oct R) :
    (Oct.smul r p).map f = Oct.smul (f r) (p.map f) := by
  simp only [Oct.map, Oct.smul, quat_map_smul hf]

theorem oct_map_scalar (hf : IsHom f) (r : R) : (Oct.scalar r).map f = Oct.scalar (f r) := by
  simp only [Oct.map, Oct.scalar, quat_map_scalar hf, quat_map_zero hf]

theorem alb_map_add (hf : IsHom f) (X Y : Alb R) : (Alb.add X Y).map f = Alb.add (X.map f) (Y.map f) := by
  simp only [Alb.map, Alb.add, hf.add, oct_map_add hf]

theorem alb_map_sub (hf : IsHom f) (X Y : Alb R) : (Alb.sub X Y).map f = Alb.sub (X.map f) (Y.map f) := by
  simp only [Alb.map, Alb.sub, hf.sub, oct_map_sub hf]

theorem alb_map_smul (hf : IsHom f) (r : R) (X : Alb R) :
    (Alb.smul r X).map f = Alb.smul (f r) (X.map f) := by
  simp only [Alb.map, Alb.smul, hf.mul, oct_map_smul hf]

theorem alb_map_N (hf : IsHom f) (X : Alb R) : f (Alb.N X) = Alb.N (X.map f) := by
  simp only [Alb.map, Alb.N, hf.add, hf.sub, hf.mul, oct_map_nrm hf, oct_map_re (f := f), oct_map_mul hf]

theorem alb_map_sharp (hf : IsHom f) (X : Alb R) : (Alb.sharp X).map f = Alb.sharp (X.map f) := by
  simp only [Alb.map, Alb.sharp, hf.sub, hf.mul, oct_map_nrm hf, oct_map_sub hf, oct_map_conj hf,
    oct_map_mul hf, oct_map_smul hf]

theorem alb_map_cross (hf : IsHom f) (X Y : Alb R) :
    (Alb.cross X Y).map f = Alb.cross (X.map f) (Y.map f) := by
  simp only [Alb.map, Alb.cross, hf.add, hf.sub, hf.mul, oct_map_dot hf, oct_map_add hf, oct_map_sub hf,
    oct_map_conj hf, oct_map_mul hf, oct_map_smul hf]

theorem alb_map_T (hf : IsHom f) (X Y : Alb R) : f (Alb.T X Y) = Alb.T (X.map f) (Y.map f) := by
  simp only [Alb.map, Alb.T, hf.add, hf.mul, oct_map_dot hf]

theorem alb_map_tr (hf : IsHom f) (X : Alb R) : f (Alb.tr X) = Alb.tr (X.map f) := by
  simp only [Alb.map, Alb.tr, hf.add]

theorem alb_map_S2 (hf : IsHom f) (X : Alb R) : f (Alb.S2 X) = Alb.S2 (X.map f) := by
  simp only [Alb.map, Alb.S2, hf.add, hf.sub, hf.mul, oct_map_nrm hf]

theorem mat_map_add (hf : IsHom f) (P Q : Mat3 R) : (P + Q).map f = P.map f + Q.map f := by
  show Mat3.map f (Mat3.add P Q) = Mat3.add (Mat3.map f P) (Mat3.map f Q)
  simp only [Mat3.map, Mat3.add, oct_map_add hf]

theorem mat_map_sub (hf : IsHom f) (P Q : Mat3 R) : (P - Q).map f = P.map f - Q.map f := by
  show Mat3.map f (Mat3.sub P Q) = Mat3.sub (Mat3.map f P) (Mat3.map f Q)
  simp only [Mat3.map, Mat3.sub, oct_map_sub hf]

theorem mat_map_mul (hf : IsHom f) (P Q : Mat3 R) : (P * Q).map f = P.map f * Q.map f := by
  show Mat3.map f (Mat3.mul P Q) = Mat3.mul (Mat3.map f P) (Mat3.map f Q)
  simp only [Mat3.map, Mat3.mul, oct_map_add hf, oct_map_mul hf]

theorem mat_map_smul (hf : IsHom f) (r : R) (P : Mat3 R) :
    (Mat3.smul r P).map f = Mat3.smul (f r) (P.map f) := by
  simp only [Mat3.map, Mat3.smul, oct_map_smul hf]

theorem mat_map_scalar (hf : IsHom f) (r : R) : (Mat3.scalar r).map f = Mat3.scalar (f r) := by
  simp only [Mat3.map, Mat3.scalar, oct_map_scalar hf, oct_map_zero hf]

theorem mat_map_retr (hf : IsHom f) (P : Mat3 R) : f (Mat3.retr P) = Mat3.retr (P.map f) := by
  simp only [Mat3.retr, hf.add, oct_map_re (f := f), Mat3.map]

theorem alb_map_toMat (hf : IsHom f) (X : Alb R) : (Alb.toMat X).map f = Alb.toMat (X.map f) := by
  simp only [Mat3.map, Alb.toMat, Alb.map, oct_map_scalar hf, oct_map_conj hf]

theorem quat_ext {R : Type} {p q : Quat R} (h1 : p.w = q.w) (h2 : p.x = q.x) (h3 : p.y = q.y)
    (h4 : p.z = q.z) : p = q := by
  cases p; cases q
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem oct_ext {R : Type} {p q : Oct R} (h1 : p.fst.w = q.fst.w) (h2 : p.fst.x = q.fst.x)
    (h3 : p.fst.y = q.fst.y) (h4 : p.fst.z = q.fst.z) (h5 : p.snd.w = q.snd.w) (h6 : p.snd.x = q.snd.x)
    (h7 : p.snd.y = q.snd.y) (h8 : p.snd.z = q.snd.z) : p = q := by
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      have k1 : a = c := quat_ext h1 h2 h3 h4
      have k2 : b = d := quat_ext h5 h6 h7 h8
      subst k1 k2
      rfl

theorem alb_ext {R : Type} {X Y : Alb R} (h1 : X.e1 = Y.e1) (h2 : X.e2 = Y.e2) (h3 : X.e3 = Y.e3)
    (a1 : X.x1.fst.w = Y.x1.fst.w) (a2 : X.x1.fst.x = Y.x1.fst.x) (a3 : X.x1.fst.y = Y.x1.fst.y)
    (a4 : X.x1.fst.z = Y.x1.fst.z) (a5 : X.x1.snd.w = Y.x1.snd.w) (a6 : X.x1.snd.x = Y.x1.snd.x)
    (a7 : X.x1.snd.y = Y.x1.snd.y) (a8 : X.x1.snd.z = Y.x1.snd.z)
    (b1 : X.x2.fst.w = Y.x2.fst.w) (b2 : X.x2.fst.x = Y.x2.fst.x) (b3 : X.x2.fst.y = Y.x2.fst.y)
    (b4 : X.x2.fst.z = Y.x2.fst.z) (b5 : X.x2.snd.w = Y.x2.snd.w) (b6 : X.x2.snd.x = Y.x2.snd.x)
    (b7 : X.x2.snd.y = Y.x2.snd.y) (b8 : X.x2.snd.z = Y.x2.snd.z)
    (c1 : X.x3.fst.w = Y.x3.fst.w) (c2 : X.x3.fst.x = Y.x3.fst.x) (c3 : X.x3.fst.y = Y.x3.fst.y)
    (c4 : X.x3.fst.z = Y.x3.fst.z) (c5 : X.x3.snd.w = Y.x3.snd.w) (c6 : X.x3.snd.x = Y.x3.snd.x)
    (c7 : X.x3.snd.y = Y.x3.snd.y) (c8 : X.x3.snd.z = Y.x3.snd.z) : X = Y := by
  cases X with
  | mk e1 e2 e3 x1 x2 x3 =>
    cases Y with
    | mk f1 f2 f3 y1 y2 y3 =>
      have k1 : x1 = y1 := oct_ext a1 a2 a3 a4 a5 a6 a7 a8
      have k2 : x2 = y2 := oct_ext b1 b2 b3 b4 b5 b6 b7 b8
      have k3 : x3 = y3 := oct_ext c1 c2 c3 c4 c5 c6 c7 c8
      simp only at h1 h2 h3
      subst h1 h2 h3 k1 k2 k3
      rfl

theorem mat_ext {R : Type} {P Q : Mat3 R} (h11 : P.a11 = Q.a11) (h12 : P.a12 = Q.a12)
    (h13 : P.a13 = Q.a13) (h21 : P.a21 = Q.a21) (h22 : P.a22 = Q.a22) (h23 : P.a23 = Q.a23)
    (h31 : P.a31 = Q.a31) (h32 : P.a32 = Q.a32) (h33 : P.a33 = Q.a33) : P = Q := by
  cases P; cases Q
  simp only at h11 h12 h13 h21 h22 h23 h31 h32 h33
  subst h11 h12 h13 h21 h22 h23 h31 h32 h33
  rfl

theorem mat_ext72 {R : Type} {P Q : Mat3 R}
    (h1 : P.a11.fst.w = Q.a11.fst.w) (h2 : P.a11.fst.x = Q.a11.fst.x) (h3 : P.a11.fst.y = Q.a11.fst.y)
    (h4 : P.a11.fst.z = Q.a11.fst.z) (h5 : P.a11.snd.w = Q.a11.snd.w) (h6 : P.a11.snd.x = Q.a11.snd.x)
    (h7 : P.a11.snd.y = Q.a11.snd.y) (h8 : P.a11.snd.z = Q.a11.snd.z)
    (i1 : P.a12.fst.w = Q.a12.fst.w) (i2 : P.a12.fst.x = Q.a12.fst.x) (i3 : P.a12.fst.y = Q.a12.fst.y)
    (i4 : P.a12.fst.z = Q.a12.fst.z) (i5 : P.a12.snd.w = Q.a12.snd.w) (i6 : P.a12.snd.x = Q.a12.snd.x)
    (i7 : P.a12.snd.y = Q.a12.snd.y) (i8 : P.a12.snd.z = Q.a12.snd.z)
    (j1 : P.a13.fst.w = Q.a13.fst.w) (j2 : P.a13.fst.x = Q.a13.fst.x) (j3 : P.a13.fst.y = Q.a13.fst.y)
    (j4 : P.a13.fst.z = Q.a13.fst.z) (j5 : P.a13.snd.w = Q.a13.snd.w) (j6 : P.a13.snd.x = Q.a13.snd.x)
    (j7 : P.a13.snd.y = Q.a13.snd.y) (j8 : P.a13.snd.z = Q.a13.snd.z)
    (k1 : P.a21.fst.w = Q.a21.fst.w) (k2 : P.a21.fst.x = Q.a21.fst.x) (k3 : P.a21.fst.y = Q.a21.fst.y)
    (k4 : P.a21.fst.z = Q.a21.fst.z) (k5 : P.a21.snd.w = Q.a21.snd.w) (k6 : P.a21.snd.x = Q.a21.snd.x)
    (k7 : P.a21.snd.y = Q.a21.snd.y) (k8 : P.a21.snd.z = Q.a21.snd.z)
    (l1 : P.a22.fst.w = Q.a22.fst.w) (l2 : P.a22.fst.x = Q.a22.fst.x) (l3 : P.a22.fst.y = Q.a22.fst.y)
    (l4 : P.a22.fst.z = Q.a22.fst.z) (l5 : P.a22.snd.w = Q.a22.snd.w) (l6 : P.a22.snd.x = Q.a22.snd.x)
    (l7 : P.a22.snd.y = Q.a22.snd.y) (l8 : P.a22.snd.z = Q.a22.snd.z)
    (m1 : P.a23.fst.w = Q.a23.fst.w) (m2 : P.a23.fst.x = Q.a23.fst.x) (m3 : P.a23.fst.y = Q.a23.fst.y)
    (m4 : P.a23.fst.z = Q.a23.fst.z) (m5 : P.a23.snd.w = Q.a23.snd.w) (m6 : P.a23.snd.x = Q.a23.snd.x)
    (m7 : P.a23.snd.y = Q.a23.snd.y) (m8 : P.a23.snd.z = Q.a23.snd.z)
    (n1 : P.a31.fst.w = Q.a31.fst.w) (n2 : P.a31.fst.x = Q.a31.fst.x) (n3 : P.a31.fst.y = Q.a31.fst.y)
    (n4 : P.a31.fst.z = Q.a31.fst.z) (n5 : P.a31.snd.w = Q.a31.snd.w) (n6 : P.a31.snd.x = Q.a31.snd.x)
    (n7 : P.a31.snd.y = Q.a31.snd.y) (n8 : P.a31.snd.z = Q.a31.snd.z)
    (o1 : P.a32.fst.w = Q.a32.fst.w) (o2 : P.a32.fst.x = Q.a32.fst.x) (o3 : P.a32.fst.y = Q.a32.fst.y)
    (o4 : P.a32.fst.z = Q.a32.fst.z) (o5 : P.a32.snd.w = Q.a32.snd.w) (o6 : P.a32.snd.x = Q.a32.snd.x)
    (o7 : P.a32.snd.y = Q.a32.snd.y) (o8 : P.a32.snd.z = Q.a32.snd.z)
    (p1 : P.a33.fst.w = Q.a33.fst.w) (p2 : P.a33.fst.x = Q.a33.fst.x) (p3 : P.a33.fst.y = Q.a33.fst.y)
    (p4 : P.a33.fst.z = Q.a33.fst.z) (p5 : P.a33.snd.w = Q.a33.snd.w) (p6 : P.a33.snd.x = Q.a33.snd.x)
    (p7 : P.a33.snd.y = Q.a33.snd.y) (p8 : P.a33.snd.z = Q.a33.snd.z) : P = Q :=
  mat_ext (oct_ext h1 h2 h3 h4 h5 h6 h7 h8) (oct_ext i1 i2 i3 i4 i5 i6 i7 i8)
    (oct_ext j1 j2 j3 j4 j5 j6 j7 j8) (oct_ext k1 k2 k3 k4 k5 k6 k7 k8) (oct_ext l1 l2 l3 l4 l5 l6 l7 l8)
    (oct_ext m1 m2 m3 m4 m5 m6 m7 m8) (oct_ext n1 n2 n3 n4 n5 n6 n7 n8) (oct_ext o1 o2 o3 o4 o5 o6 o7 o8)
    (oct_ext p1 p2 p3 p4 p5 p6 p7 p8)

end DiscreteMath.ExceptionalAlgebra.AlbertTransport
