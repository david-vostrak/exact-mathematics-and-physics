-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements

namespace DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertCoxeterStatements

variable {R : Type} [Ops R]

def coxTr (k : Oct R) : R := k.fst.w + k.fst.w + k.fst.z + k.snd.x + k.snd.y

def coxConj (k : Oct R) : Oct R :=
  ⟨⟨coxTr k - k.fst.w, -k.fst.x, -k.fst.y, -k.fst.z⟩, ⟨-k.snd.w, -k.snd.x, -k.snd.y, -k.snd.z⟩⟩

def coxAlb (C : Alb R) : Alb R :=
  ⟨C.e1 + C.e1, C.e2 + C.e2, C.e3 + C.e3, coxEmbed C.x1, coxEmbed C.x2, coxEmbed C.x3⟩

def coxN (C : Alb R) : R :=
  C.e1 * C.e2 * C.e3 - C.e1 * coxQ C.x1 - C.e2 * coxQ C.x2 - C.e3 * coxQ C.x3
    + coxTr (coxMul (coxMul C.x1 C.x2) C.x3)

def coxSharp (C : Alb R) : Alb R :=
  ⟨C.e2 * C.e3 - coxQ C.x1, C.e3 * C.e1 - coxQ C.x2, C.e1 * C.e2 - coxQ C.x3,
   coxConj (coxMul C.x2 C.x3) - Oct.smul C.e1 C.x1,
   coxConj (coxMul C.x3 C.x1) - Oct.smul C.e2 C.x2,
   coxConj (coxMul C.x1 C.x2) - Oct.smul C.e3 C.x3⟩

def coxT (C D : Alb R) : R :=
  C.e1 * D.e1 + C.e2 * D.e2 + C.e3 * D.e3 + coxGram C.x1 D.x1 + coxGram C.x2 D.x2 + coxGram C.x3 D.x3

def CoxeterAlbertStatement : Prop :=
  (∀ C : Alb Int, Alb.sharp (coxAlb C) = Alb.add (coxAlb (coxSharp C)) (coxAlb (coxSharp C)))
  ∧ (∀ C : Alb Int, Alb.N (coxAlb C) = 8 * coxN C)
  ∧ (∀ C D : Alb Int, Alb.T (coxAlb C) (coxAlb D) = 4 * coxT C D)
  ∧ (∀ k : Oct Int, coxEmbed (coxConj k) = Oct.conj (coxEmbed k))
  ∧ (∀ C : Alb Int, coxSharp (coxSharp C) = Alb.smul (coxN C) C)
  ∧ (∀ C : Alb Int, coxN (coxSharp C) = coxN C * coxN C)
  ∧ (∀ C : Alb Int, Alb.toMat (coxAlb C) * Alb.toMat (coxAlb (coxSharp C))
      + Alb.toMat (coxAlb (coxSharp C)) * Alb.toMat (coxAlb C) = Mat3.scalar (8 * coxN C))

end DiscreteMath.ExceptionalAlgebra.AlbertCoxeterJordanStatements
