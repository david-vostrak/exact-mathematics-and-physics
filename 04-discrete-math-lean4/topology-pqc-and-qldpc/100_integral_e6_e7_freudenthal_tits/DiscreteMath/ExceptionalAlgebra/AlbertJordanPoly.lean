-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.ExceptionalAlgebra.AlbertTransport

namespace DiscreteMath.ExceptionalAlgebra.AlbertJordanPoly

open DiscreteMath.ExceptionalAlgebra.AlbertPolyRing
open DiscreteMath.ExceptionalAlgebra.AlbertDefs
open DiscreteMath.ExceptionalAlgebra.AlbertTransport

alb_poly_identity poly_sharp_sharp :
  (Alb.sharp (Alb.sharp (Alb.vars 0))) = (Alb.smul (Alb.N (Alb.vars 0)) (Alb.vars 0))

theorem poly_T_sharp_self :
    Alb.T (Alb.sharp (Alb.vars 0)) (Alb.vars 0)
      = Alb.N (Alb.vars 0) + Alb.N (Alb.vars 0) + Alb.N (Alb.vars 0) := by
  decide +kernel

mat_poly_identity poly_jordan :
  (Alb.toMat (Alb.vars 0) * Alb.toMat (Alb.sharp (Alb.vars 0))
    + Alb.toMat (Alb.sharp (Alb.vars 0)) * Alb.toMat (Alb.vars 0))
  = (Mat3.scalar (Alb.N (Alb.vars 0) + Alb.N (Alb.vars 0)))

mat_poly_identity poly_sharp_matrix :
  (Alb.toMat (Alb.sharp (Alb.vars 0)))
  = (Alb.toMat (Alb.vars 0) * Alb.toMat (Alb.vars 0) - Mat3.smul (Alb.tr (Alb.vars 0)) (Alb.toMat (Alb.vars 0))
      + Mat3.scalar (Alb.S2 (Alb.vars 0)))

theorem poly_trace_form :
    Alb.T (Alb.vars 0) (Alb.vars 27) = Mat3.retr (Alb.toMat (Alb.vars 0) * Alb.toMat (Alb.vars 27)) := by
  decide +kernel

theorem poly_T_comm : Alb.T (Alb.vars 0) (Alb.vars 27) = Alb.T (Alb.vars 27) (Alb.vars 0) := by
  decide +kernel

theorem poly_T_add :
    Alb.T (Alb.add (Alb.vars 0) (Alb.vars 27)) (Alb.vars 54)
      = Alb.T (Alb.vars 0) (Alb.vars 54) + Alb.T (Alb.vars 27) (Alb.vars 54) := by
  decide +kernel

theorem poly_T_smul :
    Alb.T (Alb.smul (Poly.var 54) (Alb.vars 0)) (Alb.vars 27)
      = Poly.var 54 * Alb.T (Alb.vars 0) (Alb.vars 27) := by
  decide +kernel

alb_poly_identity poly_cross_comm :
  (Alb.cross (Alb.vars 0) (Alb.vars 27)) = (Alb.cross (Alb.vars 27) (Alb.vars 0))

alb_poly_identity poly_cross_add :
  (Alb.cross (Alb.add (Alb.vars 0) (Alb.vars 27)) (Alb.vars 54))
  = (Alb.add (Alb.cross (Alb.vars 0) (Alb.vars 54)) (Alb.cross (Alb.vars 27) (Alb.vars 54)))

alb_poly_identity poly_cross_smul :
  (Alb.cross (Alb.smul (Poly.var 54) (Alb.vars 0)) (Alb.vars 27))
  = (Alb.smul (Poly.var 54) (Alb.cross (Alb.vars 0) (Alb.vars 27)))

alb_poly_identity poly_cross_self :
  (Alb.cross (Alb.vars 0) (Alb.vars 0)) = (Alb.add (Alb.sharp (Alb.vars 0)) (Alb.sharp (Alb.vars 0)))

alb_poly_identity poly_sharp_add :
  (Alb.sharp (Alb.add (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (Alb.add (Alb.sharp (Alb.vars 0)) (Alb.cross (Alb.vars 0) (Alb.vars 27))) (Alb.sharp (Alb.vars 27)))

alb_poly_identity poly_sharp_smul :
  (Alb.sharp (Alb.smul (Poly.var 27) (Alb.vars 0)))
  = (Alb.smul (Poly.var 27 * Poly.var 27) (Alb.sharp (Alb.vars 0)))

theorem poly_N_add :
    Alb.N (Alb.add (Alb.vars 0) (Alb.vars 27))
      = Alb.N (Alb.vars 0) + Alb.T (Alb.sharp (Alb.vars 0)) (Alb.vars 27)
        + Alb.T (Alb.vars 0) (Alb.sharp (Alb.vars 27)) + Alb.N (Alb.vars 27) := by
  decide +kernel

theorem poly_N_smul :
    Alb.N (Alb.smul (Poly.var 27) (Alb.vars 0))
      = Poly.var 27 * Poly.var 27 * Poly.var 27 * Alb.N (Alb.vars 0) := by
  decide +kernel

theorem poly_T_cross :
    Alb.T (Alb.cross (Alb.vars 0) (Alb.vars 27)) (Alb.vars 54)
      = Alb.T (Alb.vars 0) (Alb.cross (Alb.vars 27) (Alb.vars 54)) := by
  decide +kernel

alb_poly_identity poly_sharp_cross_adj :
  (Alb.cross (Alb.sharp (Alb.vars 0)) (Alb.cross (Alb.vars 0) (Alb.vars 27)))
  = (Alb.add (Alb.smul (Alb.N (Alb.vars 0)) (Alb.vars 27))
      (Alb.smul (Alb.T (Alb.sharp (Alb.vars 0)) (Alb.vars 27)) (Alb.vars 0)))

alb_poly_identity poly_sharp_of_cross :
  (Alb.add (Alb.sharp (Alb.cross (Alb.vars 0) (Alb.vars 27)))
    (Alb.cross (Alb.sharp (Alb.vars 0)) (Alb.sharp (Alb.vars 27))))
  = (Alb.add (Alb.smul (Alb.T (Alb.sharp (Alb.vars 0)) (Alb.vars 27)) (Alb.vars 27))
      (Alb.smul (Alb.T (Alb.vars 0) (Alb.sharp (Alb.vars 27))) (Alb.vars 0)))

end DiscreteMath.ExceptionalAlgebra.AlbertJordanPoly
