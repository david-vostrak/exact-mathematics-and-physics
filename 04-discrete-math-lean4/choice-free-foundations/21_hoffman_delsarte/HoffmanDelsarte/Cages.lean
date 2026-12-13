-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  Cages.lean
  100% Axiom-Free (`0` axioms) Lean 4 formalizations of the two non-SRG famous cages:
    1. McGee_24 (3-regular girth-7 non-vertex-transitive cage):
       - Exact Rational Hoffman Ratio Bound (`s = 8/3`, `17*|S| <= 192` -> `|S| <= 11`)
       - Exact Rational Dual Lovasz theta SDP Bound (`theta = 109/10 = 10.9 < 11`, `10*|S| <= 109` -> `|S| <= 10`!)
         STRICTLY SEPARATING Lovasz theta from Hoffman (`11.054 > 11 > 10.9 > 10.732 > 10`)!
       - Explicit 10-vertex independent set witness -> `alpha(McGee_24) = 10` EXACTLY!
    2. Tutte-Coxeter_30 (3-regular girth-8 bipartite cage):
       - Exact 3-Term Symmetric Polynomial SOS Hoffman Spectral Bound:
         `1080 * (5*(A + 3*I) - J) = 50*B1^2 + 54*B2^2 + B3^2` -> `|S| <= 15`!
       - Exact Bipartite 3-Regular Double-Counting Bound -> `|S| <= 15`!
       - Explicit 15-vertex independent set witness -> `alpha(Tutte-Coxeter_30) = 15` EXACTLY!
-/

import HoffmanDelsarte.BitmaskBridge

namespace HoffmanDelsarte

/-! ### 1. McGee 24-Vertex Cage (Girth 7, 3-Regular, Non-Vertex-Transitive) -/

def mcgeeMask (i : Nat) : Nat :=
  if i < 24 then
    (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 8392706 else (if i < 2 then 261 else 524298))
      else
        (if i < 4 then 32788 else (if i < 5 then 2088 else 4194384)))
    else
      (if i < 9 then
        (if i < 7 then 262304 else (if i < 8 then 16704 else 642))
      else
        (if i < 10 then 2098432 else (if i < 11 then 133632 else 5136))))
  else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then 10241 else (if i < 14 then 1069056 else 41088))
      else
        (if i < 16 then 81928 else (if i < 17 then 8552448 else 328704)))
    else
      (if i < 21 then
        (if i < 19 then 655424 else (if i < 20 then 1310724 else 2629632))
      else
        (if i < 22 then 5243392 else (if i < 23 then 10485792 else 4259841)))))
  else 0

def mcgeeAdj : Nat → Nat → Int := adjOfMask mcgeeMask
def mcgeeWitMask : Nat := 5326165

def mcgeeLovaszY (i j : Nat) : Int :=
  if i < 24 && j < 24 then
    (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 40 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 62 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 40)))))
        else
          (if i < 2 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 40 else (if j < 2 then 0 else 44)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 44)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 44 else 0)) else (if j < 4 then 40 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 44 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))))
      else
        (if i < 4 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 40)) else (if j < 4 then 0 else (if j < 5 then 40 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 62 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
        else
          (if i < 5 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 40 else (if j < 5 then 0 else 44))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 44)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 44 else 0))) else (if j < 9 then (if j < 7 then 40 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 44 else 0))))))))
    else
      (if i < 9 then
        (if i < 7 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 40))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 40 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 62 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
        else
          (if i < 8 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 40 else (if j < 8 then 0 else 44)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 44)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 44 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 44 else 0)) else (if j < 10 then 40 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))))
      else
        (if i < 10 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 40)) else (if j < 10 then 0 else (if j < 11 then 40 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 62 else (if j < 23 then 0 else 0)))))
        else
          (if i < 11 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 40 else (if j < 11 then 0 else 44)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 44))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 44 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 44 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 40 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))))))
  else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 62 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 40)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 40 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
        else
          (if i < 14 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 40 else (if j < 14 then 0 else 44)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 44)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 44 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 44 else 0)) else (if j < 16 then 40 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))))
      else
        (if i < 16 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 62 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 40)) else (if j < 16 then 0 else (if j < 17 then 40 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
        else
          (if i < 17 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 40 else (if j < 17 then 0 else 44))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 44)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 44 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 44 else 0))) else (if j < 21 then (if j < 19 then 40 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0))))))))
    else
      (if i < 21 then
        (if i < 19 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 62 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 40))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 40 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
        else
          (if i < 20 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 44)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 40 else (if j < 20 then 0 else 44)) else (if j < 22 then 0 else (if j < 23 then 0 else 0)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 44 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 44 else 0)) else (if j < 22 then 40 else (if j < 23 then 0 else 0)))))))
      else
        (if i < 22 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 62 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 40)) else (if j < 22 then 0 else (if j < 23 then 40 else 0)))))
        else
          (if i < 23 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 44))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 40 else (if j < 23 then 0 else 44)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 40 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 44 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 44 else 0))))))))))
  else 0

def mcgeeLovaszU (i j : Nat) : Int :=
  if i < 24 && j < 24 then
    (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 1488 else (if j < 2 then 454 else (-151))) else (if j < 4 then (-151) else (if j < 5 then (-151) else (-151)))) else (if j < 9 then (if j < 7 then (-151) else (if j < 8 then (-151) else (-151))) else (if j < 10 then (-151) else (if j < 11 then (-151) else (-151))))) else (if j < 18 then (if j < 15 then (if j < 13 then 787 else (if j < 14 then (-151) else (-151))) else (if j < 16 then (-151) else (if j < 17 then (-151) else (-151)))) else (if j < 21 then (if j < 19 then (-151) else (if j < 20 then (-151) else (-151))) else (if j < 22 then (-151) else (if j < 23 then (-151) else 454)))))
        else
          (if i < 2 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 1417 else 588)) else (if j < 4 then (-110) else (if j < 5 then (-110) else (-110)))) else (if j < 9 then (if j < 7 then (-110) else (if j < 8 then (-110) else 588)) else (if j < 10 then (-110) else (if j < 11 then (-110) else (-110))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-411) else (if j < 14 then (-110) else (-110))) else (if j < 16 then (-110) else (if j < 17 then (-110) else (-110)))) else (if j < 21 then (if j < 19 then (-110) else (if j < 20 then (-110) else (-110))) else (if j < 22 then (-110) else (if j < 23 then (-110) else (-304))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 1358)) else (if j < 4 then 528 else (if j < 5 then (-135) else (-135)))) else (if j < 9 then (if j < 7 then (-135) else (if j < 8 then (-135) else (-438))) else (if j < 10 then (-135) else (if j < 11 then (-135) else (-135))))) else (if j < 18 then (if j < 15 then (if j < 13 then 100 else (if j < 14 then (-135) else (-135))) else (if j < 16 then (-135) else (if j < 17 then (-135) else (-135)))) else (if j < 21 then (if j < 19 then (-135) else (if j < 20 then 594 else (-135))) else (if j < 22 then (-135) else (if j < 23 then (-135) else 17)))))))
      else
        (if i < 4 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 1378 else (if j < 5 then 516 else (-137)))) else (if j < 9 then (if j < 7 then (-137) else (if j < 8 then (-137) else 35)) else (if j < 10 then (-137) else (if j < 11 then (-137) else (-137))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-148) else (if j < 14 then (-137) else (-137))) else (if j < 16 then 875 else (if j < 17 then (-137) else (-137)))) else (if j < 21 then (if j < 19 then (-137) else (if j < 20 then (-417) else (-137))) else (if j < 22 then (-137) else (if j < 23 then (-137) else (-144))))))
        else
          (if i < 5 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 1376 else 569))) else (if j < 9 then (if j < 7 then (-151) else (if j < 8 then (-151) else (-189))) else (if j < 10 then (-151) else (if j < 11 then (-151) else 569)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-45) else (if j < 14 then (-151) else (-151))) else (if j < 16 then (-530) else (if j < 17 then (-151) else (-151)))) else (if j < 21 then (if j < 19 then (-151) else (if j < 20 then 25 else (-151))) else (if j < 22 then (-151) else (if j < 23 then (-151) else (-82))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 1348))) else (if j < 9 then (if j < 7 then 511 else (if j < 8 then (-157) else (-96))) else (if j < 10 then (-157) else (if j < 11 then (-157) else (-460))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-99) else (if j < 14 then (-157) else (-157))) else (if j < 16 then 106 else (if j < 17 then (-157) else (-157)))) else (if j < 21 then (if j < 19 then (-157) else (if j < 20 then (-187) else (-157))) else (if j < 22 then (-157) else (if j < 23 then 578 else (-119)))))))))
    else
      (if i < 9 then
        (if i < 7 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 1363 else (if j < 8 then 485 else (-159))) else (if j < 10 then (-176) else (if j < 11 then (-176) else 18)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-84) else (if j < 14 then (-176) else (-176))) else (if j < 16 then (-215) else (if j < 17 then (-176) else (-176)))) else (if j < 21 then (if j < 19 then 848 else (if j < 20 then (-101) else (-176))) else (if j < 22 then (-176) else (if j < 23 then (-451) else (-117))))))
        else
          (if i < 8 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 1363 else 577)) else (if j < 10 then (-190) else (if j < 11 then (-190) else (-214))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-102) else (if j < 14 then (-190) else 536)) else (if j < 16 then (-86) else (if j < 17 then (-190) else (-190)))) else (if j < 21 then (if j < 19 then (-554) else (if j < 20 then (-157) else (-190))) else (if j < 22 then (-190) else (if j < 23 then (-8) else (-134))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 1117)) else (if j < 10 then 628 else (if j < 11 then (-178) else (-43))))) else (if j < 18 then (if j < 15 then (if j < 13 then 190 else (if j < 14 then (-178) else (-553))) else (if j < 16 then (-311) else (if j < 17 then (-178) else (-178)))) else (if j < 21 then (if j < 19 then 155 else (if j < 20 then 137 else (-178))) else (if j < 22 then (-178) else (if j < 23 then (-248) else 59)))))))
      else
        (if i < 10 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 1278 else (if j < 11 then 470 else (-230))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-261) else (if j < 14 then (-234) else 58)) else (if j < 16 then (-63) else (if j < 17 then (-234) else (-234)))) else (if j < 21 then (if j < 19 then (-311) else (if j < 20 then (-310) else (-234))) else (if j < 22 then 857 else (if j < 23 then (-121) else (-252))))))
        else
          (if i < 11 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 1332 else 578)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-43) else (if j < 14 then (-250) else (-300))) else (if j < 16 then (-226) else (if j < 17 then (-250) else 493))) else (if j < 21 then (if j < 19 then (-95) else (if j < 20 then (-105) else (-250))) else (if j < 22 then (-635) else (if j < 23 then (-223) else (-117))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 1082)))) else (if j < 18 then (if j < 15 then (if j < 13 then 623 else (if j < 14 then (-220) else (-2))) else (if j < 16 then 259 else (if j < 17 then (-220) else (-617)))) else (if j < 21 then (if j < 19 then (-395) else (if j < 20 then (-346) else (-220))) else (if j < 22 then 218 else (if j < 23 then 140 else (-213))))))))))
  else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 932 else (if j < 14 then 841 else (-34))) else (if j < 16 then (-190) else (if j < 17 then (-124) else 176))) else (if j < 21 then (if j < 19 then (-37) else (if j < 20 then (-226) else (-124))) else (if j < 22 then (-129) else (if j < 23 then (-245) else (-771))))))
        else
          (if i < 14 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 1059 else 552)) else (if j < 16 then (-175) else (if j < 17 then (-477) else (-622)))) else (if j < 21 then (if j < 19 then (-401) else (if j < 20 then (-256) else 459)) else (if j < 22 then (-231) else (if j < 23 then (-190) else 226)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 1034)) else (if j < 16 then 524 else (if j < 17 then (-169) else 133))) else (if j < 21 then (if j < 19 then 384 else (if j < 20 then (-1) else (-668))) else (if j < 22 then (-472) else (if j < 23 then (-391) else (-316))))))))
      else
        (if i < 16 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 698 else (if j < 17 then 769 else (-314)))) else (if j < 21 then (if j < 19 then (-367) else (if j < 20 then 265 else 88)) else (if j < 22 then (-422) else (if j < 23 then (-636) else (-56))))))
        else
          (if i < 17 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 983 else 476))) else (if j < 21 then (if j < 19 then (-311) else (if j < 20 then (-828) else (-596))) else (if j < 22 then (-238) else (if j < 23 then (-108) else 593)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 744))) else (if j < 21 then (if j < 19 then 129 else (if j < 20 then (-217) else 265)) else (if j < 22 then 173 else (if j < 23 then (-481) else (-522)))))))))
    else
      (if i < 21 then
        (if i < 19 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 474 else (if j < 20 then 273 else (-439))) else (if j < 22 then (-312) else (if j < 23 then 93 else 38)))))
        else
          (if i < 20 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 584 else 476)) else (if j < 22 then (-107) else (if j < 23 then (-523) else (-374))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 551)) else (if j < 22 then 155 else (if j < 23 then (-369) else (-231))))))))
      else
        (if i < 22 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 344 else (if j < 23 then 103 else (-195))))))
        else
          (if i < 23 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 331 else 51)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 10 then 0 else (if j < 11 then 0 else 0)))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 0 else 0)) else (if j < 16 then 0 else (if j < 17 then 0 else 0))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 0 else 0)) else (if j < 22 then 0 else (if j < 23 then 0 else 327))))))))))
  else 0

def mcgeeLovaszR (i j : Nat) : Int :=
  if i < 24 && j < 24 then
    (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 13356 else (if j < 2 then (-552) else (-312))) else (if j < 4 then (-312) else (if j < 5 then (-312) else (-312)))) else (if j < 9 then (if j < 7 then (-312) else (if j < 8 then (-312) else (-312))) else (if j < 10 then (-312) else (if j < 11 then (-312) else (-312))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-1056) else (if j < 14 then (-312) else (-312))) else (if j < 16 then (-312) else (if j < 17 then (-312) else (-312)))) else (if j < 21 then (if j < 19 then (-312) else (if j < 20 then (-312) else (-312))) else (if j < 22 then (-312) else (if j < 23 then (-312) else (-552))))))
        else
          (if i < 2 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-552) else (if j < 2 then 13495 else 358)) else (if j < 4 then (-576) else (if j < 5 then (-576) else (-576)))) else (if j < 9 then (if j < 7 then (-576) else (if j < 8 then (-576) else 358)) else (if j < 10 then (-576) else (if j < 11 then (-576) else (-576))))) else (if j < 18 then (if j < 15 then (if j < 13 then 89 else (if j < 14 then (-576) else (-576))) else (if j < 16 then (-576) else (if j < 17 then (-576) else (-576)))) else (if j < 21 then (if j < 19 then (-576) else (if j < 20 then (-576) else (-576))) else (if j < 22 then (-576) else (if j < 23 then (-576) else (-348))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then 358 else 14791)) else (if j < 4 then (-145) else (if j < 5 then 209 else 209))) else (if j < 9 then (if j < 7 then 209 else (if j < 8 then 209 else 1259)) else (if j < 10 then 209 else (if j < 11 then 209 else 209)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-295) else (if j < 14 then 209 else 209)) else (if j < 16 then 209 else (if j < 17 then 209 else 209))) else (if j < 21 then (if j < 19 then 209 else (if j < 20 then 227 else 209)) else (if j < 22 then 209 else (if j < 23 then 209 else (-780))))))))
      else
        (if i < 4 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else (-145))) else (if j < 4 then 14931 else (if j < 5 then 331 else 165))) else (if j < 9 then (if j < 7 then 165 else (if j < 8 then 165 else (-87))) else (if j < 10 then 165 else (if j < 11 then 165 else 165)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-229) else (if j < 14 then 165 else 165)) else (if j < 16 then 629 else (if j < 17 then 165 else 165))) else (if j < 21 then (if j < 19 then 165 else (if j < 20 then 1093 else 165)) else (if j < 22 then 165 else (if j < 23 then 165 else (-430))))))
        else
          (if i < 5 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 331 else (if j < 5 then 14742 else (-378)))) else (if j < 9 then (if j < 7 then 342 else (if j < 8 then 342 else (-247))) else (if j < 10 then 342 else (if j < 11 then 342 else (-378))))) else (if j < 18 then (if j < 15 then (if j < 13 then 415 else (if j < 14 then 342 else 342)) else (if j < 16 then (-346) else (if j < 17 then 342 else 342))) else (if j < 21 then (if j < 19 then 342 else (if j < 20 then 1061 else 342)) else (if j < 22 then 342 else (if j < 23 then 342 else (-455))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then (-378) else 14740))) else (if j < 9 then (if j < 7 then 196 else (if j < 8 then 660 else (-507))) else (if j < 10 then 660 else (if j < 11 then 660 else (-576))))) else (if j < 18 then (if j < 15 then (if j < 13 then 908 else (if j < 14 then 660 else 660)) else (if j < 16 then 431 else (if j < 17 then 660 else 660))) else (if j < 21 then (if j < 19 then 660 else (if j < 20 then 1011 else 660)) else (if j < 22 then 660 else (if j < 23 then (-120) else (-249)))))))))
    else
      (if i < 9 then
        (if i < 7 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 196))) else (if j < 9 then (if j < 7 then 13914 else (if j < 8 then (-524) else (-222))) else (if j < 10 then 419 else (if j < 11 then 419 else (-450))))) else (if j < 18 then (if j < 15 then (if j < 13 then 137 else (if j < 14 then 419 else 419)) else (if j < 16 then 598 else (if j < 17 then 419 else 419))) else (if j < 21 then (if j < 19 then (-293) else (if j < 20 then 155 else 419)) else (if j < 22 then 419 else (if j < 23 then (-341) else 579)))))
        else
          (if i < 8 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then (-524) else (if j < 8 then 15161 else (-403))) else (if j < 10 then (-15) else (if j < 11 then (-15) else (-244))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-721) else (if j < 14 then (-15) else 447)) else (if j < 16 then (-146) else (if j < 17 then (-15) else (-15)))) else (if j < 21 then (if j < 19 then (-523) else (if j < 20 then 552 else (-15))) else (if j < 22 then (-15) else (if j < 23 then 689 else 1003)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then 358 else 1259)) else (if j < 4 then (-87) else (if j < 5 then (-247) else (-507)))) else (if j < 9 then (if j < 7 then (-222) else (if j < 8 then (-403) else 15050)) else (if j < 10 then (-897) else (if j < 11 then (-595) else 296)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-256) else (if j < 14 then (-595) else (-622))) else (if j < 16 then (-46) else (if j < 17 then (-595) else (-595)))) else (if j < 21 then (if j < 19 then 288 else (if j < 20 then (-80) else (-595))) else (if j < 22 then (-595) else (if j < 23 then (-584) else 682)))))))
      else
        (if i < 10 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-897))) else (if j < 10 then 13411 else (if j < 11 then (-297) else 256)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-413) else (if j < 14 then (-585) else (-321))) else (if j < 16 then 3 else (if j < 17 then (-585) else (-585)))) else (if j < 21 then (if j < 19 then (-239) else (if j < 20 then 114 else (-585))) else (if j < 22 then 117 else (if j < 23 then 536 else 568)))))
        else
          (if i < 11 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then (-297) else (if j < 11 then 14271 else (-138))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-885) else (if j < 14 then (-125) else 425)) else (if j < 16 then (-535) else (if j < 17 then (-125) else 199))) else (if j < 21 then (if j < 19 then (-57) else (if j < 20 then (-84) else (-125))) else (if j < 22 then (-75) else (if j < 23 then (-84) else 350)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then (-378) else (-576)))) else (if j < 9 then (if j < 7 then (-450) else (if j < 8 then (-244) else 296)) else (if j < 10 then 256 else (if j < 11 then (-138) else 14567)))) else (if j < 18 then (if j < 15 then (if j < 13 then 508 else (if j < 14 then 378 else (-199))) else (if j < 16 then 72 else (if j < 17 then 378 else 478))) else (if j < 21 then (if j < 19 then 419 else (if j < 20 then 788 else 378)) else (if j < 22 then (-78) else (if j < 23 then 230 else 698)))))))))
  else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-1056) else (if j < 2 then 89 else (-295))) else (if j < 4 then (-229) else (if j < 5 then 415 else 908))) else (if j < 9 then (if j < 7 then 137 else (if j < 8 then (-721) else (-256))) else (if j < 10 then (-413) else (if j < 11 then (-885) else 508)))) else (if j < 18 then (if j < 15 then (if j < 13 then 15197 else (if j < 14 then 593 else (-357))) else (if j < 16 then 91 else (if j < 17 then (-27) else (-347)))) else (if j < 21 then (if j < 19 then 100 else (if j < 20 then 360 else (-27))) else (if j < 22 then (-45) else (if j < 23 then 648 else 37)))))
        else
          (if i < 14 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then (-585) else (if j < 11 then (-125) else 378)))) else (if j < 18 then (if j < 15 then (if j < 13 then 593 else (if j < 14 then 14977 else 243)) else (if j < 16 then (-324) else (if j < 17 then 666 else 331))) else (if j < 21 then (if j < 19 then (-415) else (if j < 20 then 616 else (-558))) else (if j < 22 then (-239) else (if j < 23 then 1 else 65)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then 447 else (-622))) else (if j < 10 then (-321) else (if j < 11 then 425 else (-199))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-357) else (if j < 14 then 243 else 15690)) else (if j < 16 then (-670) else (if j < 17 then 51 else 129))) else (if j < 21 then (if j < 19 then (-652) else (if j < 20 then 163 else (-655))) else (if j < 22 then (-511) else (if j < 23 then 60 else 343)))))))
      else
        (if i < 16 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 629 else (if j < 5 then (-346) else 431))) else (if j < 9 then (if j < 7 then 598 else (if j < 8 then (-146) else (-46))) else (if j < 10 then 3 else (if j < 11 then (-535) else 72)))) else (if j < 18 then (if j < 15 then (if j < 13 then 91 else (if j < 14 then (-324) else (-670))) else (if j < 16 then 15640 else (if j < 17 then (-680) else (-628)))) else (if j < 21 then (if j < 19 then 229 else (if j < 20 then (-206) else (-66))) else (if j < 22 then (-209) else (if j < 23 then 401 else (-186))))))
        else
          (if i < 17 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then (-585) else (if j < 11 then (-125) else 378)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-27) else (if j < 14 then 666 else 51)) else (if j < 16 then (-680) else (if j < 17 then 14623 else 814))) else (if j < 21 then (if j < 19 then 776 else (if j < 20 then (-720) else 110)) else (if j < 22 then (-836) else (if j < 23 then 905 else (-73))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then (-585) else (if j < 11 then 199 else 478)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-347) else (if j < 14 then 331 else 129)) else (if j < 16 then (-628) else (if j < 17 then 814 else 16644))) else (if j < 21 then (if j < 19 then 419 else (if j < 20 then (-438) else (-17))) else (if j < 22 then (-1140) else (if j < 23 then 526 else 170))))))))
    else
      (if i < 21 then
        (if i < 19 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then (-293) else (if j < 8 then (-523) else 288)) else (if j < 10 then (-239) else (if j < 11 then (-57) else 419)))) else (if j < 18 then (if j < 15 then (if j < 13 then 100 else (if j < 14 then (-415) else (-652))) else (if j < 16 then 229 else (if j < 17 then 776 else 419))) else (if j < 21 then (if j < 19 then 13986 else (if j < 20 then (-340) else 633)) else (if j < 22 then 68 else (if j < 23 then (-154) else 469)))))
        else
          (if i < 20 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 227)) else (if j < 4 then 1093 else (if j < 5 then 1061 else 1011))) else (if j < 9 then (if j < 7 then 155 else (if j < 8 then 552 else (-80))) else (if j < 10 then 114 else (if j < 11 then (-84) else 788)))) else (if j < 18 then (if j < 15 then (if j < 13 then 360 else (if j < 14 then 616 else 163)) else (if j < 16 then (-206) else (if j < 17 then (-720) else (-438)))) else (if j < 21 then (if j < 19 then (-340) else (if j < 20 then 14724 else 818)) else (if j < 22 then (-12) else (if j < 23 then 86 else (-1370))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then (-585) else (if j < 11 then (-125) else 378)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-27) else (if j < 14 then (-558) else (-655))) else (if j < 16 then (-66) else (if j < 17 then 110 else (-17)))) else (if j < 21 then (if j < 19 then 633 else (if j < 20 then 818 else 15375)) else (if j < 22 then (-618) else (if j < 23 then 547 else (-765))))))))
      else
        (if i < 22 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else 660))) else (if j < 9 then (if j < 7 then 419 else (if j < 8 then (-15) else (-595))) else (if j < 10 then 117 else (if j < 11 then (-75) else (-78))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-45) else (if j < 14 then (-239) else (-511))) else (if j < 16 then (-209) else (if j < 17 then (-836) else (-1140)))) else (if j < 21 then (if j < 19 then 68 else (if j < 20 then (-12) else (-618))) else (if j < 22 then 15600 else (if j < 23 then 1470 else 295)))))
        else
          (if i < 23 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-312) else (if j < 2 then (-576) else 209)) else (if j < 4 then 165 else (if j < 5 then 342 else (-120)))) else (if j < 9 then (if j < 7 then (-341) else (if j < 8 then 689 else (-584))) else (if j < 10 then 536 else (if j < 11 then (-84) else 230)))) else (if j < 18 then (if j < 15 then (if j < 13 then 648 else (if j < 14 then 1 else 60)) else (if j < 16 then 401 else (if j < 17 then 905 else 526))) else (if j < 21 then (if j < 19 then (-154) else (if j < 20 then 86 else 547)) else (if j < 22 then 1470 else (if j < 23 then 14745 else (-225))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-552) else (if j < 2 then (-348) else (-780))) else (if j < 4 then (-430) else (if j < 5 then (-455) else (-249)))) else (if j < 9 then (if j < 7 then 579 else (if j < 8 then 1003 else 682)) else (if j < 10 then 568 else (if j < 11 then 350 else 698)))) else (if j < 18 then (if j < 15 then (if j < 13 then 37 else (if j < 14 then 65 else 343)) else (if j < 16 then (-186) else (if j < 17 then (-73) else 170))) else (if j < 21 then (if j < 19 then 469 else (if j < 20 then (-1370) else (-765))) else (if j < 22 then 295 else (if j < 23 then (-225) else 14492))))))))))
  else 0


def mcgeeHoffmanU (i j : Nat) : Int :=
  if i < 23 && j < 24 then
    (if i < 11 then
    (if i < 5 then
      (if i < 2 then
        (if i < 1 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-51) else (if j < 2 then 90 else (-90))) else (if j < 4 then 51 else (if j < 5 then (-90) else 90))) else (if j < 9 then (if j < 7 then (-51) else (if j < 8 then 90 else (-90))) else (if j < 10 then 51 else (if j < 11 then (-90) else 90)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-51) else (if j < 14 then 90 else (-90))) else (if j < 16 then 51 else (if j < 17 then (-90) else 90))) else (if j < 21 then (if j < 19 then (-51) else (if j < 20 then 90 else (-90))) else (if j < 22 then 51 else (if j < 23 then (-90) else 90)))))
        else
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 115 else (if j < 2 then (-123) else 54)) else (if j < 4 then 95 else (if j < 5 then (-182) else 299))) else (if j < 9 then (if j < 7 then (-296) else (if j < 8 then 99 else 119)) else (if j < 10 then (-255) else (if j < 11 then 223 else 31)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-115) else (if j < 14 then 123 else (-54))) else (if j < 16 then (-95) else (if j < 17 then 182 else (-299)))) else (if j < 21 then (if j < 19 then 296 else (if j < 20 then (-99) else (-119))) else (if j < 22 then 255 else (if j < 23 then (-223) else (-31)))))))
      else
        (if i < 3 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5) else (if j < 2 then 162 else (-150))) else (if j < 4 then 283 else (if j < 5 then (-230) else 101))) else (if j < 9 then (if j < 7 then (-146) else (if j < 8 then 94 else (-226))) else (if j < 10 then 272 else (if j < 11 then (-139) else 155)))) else (if j < 18 then (if j < 15 then (if j < 13 then 5 else (if j < 14 then (-162) else 150)) else (if j < 16 then (-283) else (if j < 17 then 230 else (-101)))) else (if j < 21 then (if j < 19 then 146 else (if j < 20 then (-94) else 226)) else (if j < 22 then (-272) else (if j < 23 then 139 else (-155))))))
        else
          (if i < 4 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-32) else (if j < 2 then (-13) else 257)) else (if j < 4 then (-290) else (if j < 5 then 132 else 37))) else (if j < 9 then (if j < 7 then (-249) else (if j < 8 then 298 else (-193))) else (if j < 10 then 167 else (if j < 11 then (-32) else (-57))))) else (if j < 18 then (if j < 15 then (if j < 13 then 32 else (if j < 14 then 13 else (-257))) else (if j < 16 then 290 else (if j < 17 then (-132) else (-37)))) else (if j < 21 then (if j < 19 then 249 else (if j < 20 then (-298) else 193)) else (if j < 22 then (-167) else (if j < 23 then 32 else 57)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 401 else (if j < 2 then (-257) else 128)) else (if j < 4 then (-47) else (if j < 5 then (-65) else (-82)))) else (if j < 9 then (if j < 7 then 63 else (if j < 8 then (-3) else 72)) else (if j < 10 then 90 else (if j < 11 then (-193) else 282)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-401) else (if j < 14 then 257 else (-128))) else (if j < 16 then 47 else (if j < 17 then 65 else 82))) else (if j < 21 then (if j < 19 then (-63) else (if j < 20 then 3 else (-72))) else (if j < 22 then (-90) else (if j < 23 then 193 else (-282)))))))))
    else
      (if i < 8 then
        (if i < 6 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 332 else (-332))) else (if j < 4 then 0 else (if j < 5 then 332 else (-332)))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 332 else (-332))) else (if j < 10 then 0 else (if j < 11 then 332 else (-332))))) else (if j < 18 then (if j < 15 then (if j < 13 then 0 else (if j < 14 then 332 else (-332))) else (if j < 16 then 0 else (if j < 17 then 332 else (-332)))) else (if j < 21 then (if j < 19 then 0 else (if j < 20 then 332 else (-332))) else (if j < 22 then 0 else (if j < 23 then 332 else (-332))))))
        else
          (if i < 7 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-8) else (if j < 2 then 8 else (-622))) else (if j < 4 then 622 else (if j < 5 then (-622) else (-8)))) else (if j < 9 then (if j < 7 then 8 else (if j < 8 then (-8) else 622)) else (if j < 10 then (-622) else (if j < 11 then 622 else 8)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-8) else (if j < 14 then 8 else (-622))) else (if j < 16 then 622 else (if j < 17 then (-622) else (-8)))) else (if j < 21 then (if j < 19 then 8 else (if j < 20 then (-8) else 622)) else (if j < 22 then (-622) else (if j < 23 then 622 else 8)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 622 else (if j < 2 then (-622) else (-8))) else (if j < 4 then 8 else (if j < 5 then (-8) else 622))) else (if j < 9 then (if j < 7 then (-622) else (if j < 8 then 622 else 8)) else (if j < 10 then (-8) else (if j < 11 then 8 else (-622))))) else (if j < 18 then (if j < 15 then (if j < 13 then 622 else (if j < 14 then (-622) else (-8))) else (if j < 16 then 8 else (if j < 17 then (-8) else 622))) else (if j < 21 then (if j < 19 then (-622) else (if j < 20 then 622 else 8)) else (if j < 22 then (-8) else (if j < 23 then 8 else (-622))))))))
      else
        (if i < 9 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 16 else (if j < 2 then 819 else (-160))) else (if j < 4 then (-387) else (if j < 5 then (-45) else (-402)))) else (if j < 9 then (if j < 7 then (-86) else (if j < 8 then 356 else (-242))) else (if j < 10 then (-1061) else (if j < 11 then (-320) else 810)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-16) else (if j < 14 then (-819) else 160)) else (if j < 16 then 387 else (if j < 17 then 45 else 402))) else (if j < 21 then (if j < 19 then 86 else (if j < 20 then (-356) else 242)) else (if j < 22 then 1061 else (if j < 23 then 320 else (-810))))))
        else
          (if i < 10 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-141) else (if j < 2 then 191 else (-556))) else (if j < 4 then (-736) else (if j < 5 then 167 else 392))) else (if j < 9 then (if j < 7 then (-784) else (if j < 8 then (-806) else 607)) else (if j < 10 then 330 else (if j < 11 then (-433) else 266)))) else (if j < 18 then (if j < 15 then (if j < 13 then 141 else (if j < 14 then (-191) else 556)) else (if j < 16 then 736 else (if j < 17 then (-167) else (-392)))) else (if j < 21 then (if j < 19 then 784 else (if j < 20 then 806 else (-607))) else (if j < 22 then (-330) else (if j < 23 then 433 else (-266))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7) else (if j < 2 then (-312) else (-248))) else (if j < 4 then 765 else (if j < 5 then 653 else (-764)))) else (if j < 9 then (if j < 7 then (-807) else (if j < 8 then 337 else 401)) else (if j < 10 then (-214) else (if j < 11 then (-514) else (-308))))) else (if j < 18 then (if j < 15 then (if j < 13 then 7 else (if j < 14 then 312 else 248)) else (if j < 16 then (-765) else (if j < 17 then (-653) else 764))) else (if j < 21 then (if j < 19 then 807 else (if j < 20 then (-337) else (-401))) else (if j < 22 then 214 else (if j < 23 then 514 else 308)))))))))
  else
    (if i < 17 then
      (if i < 14 then
        (if i < 12 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 1124 else (if j < 2 then 313 else (-711))) else (if j < 4 then (-82) else (if j < 5 then 667 else 50))) else (if j < 9 then (if j < 7 then (-102) else (if j < 8 then (-104) else (-560))) else (if j < 10 then 55 else (if j < 11 then 589 else (-282))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-1124) else (if j < 14 then (-313) else 711)) else (if j < 16 then 82 else (if j < 17 then (-667) else (-50)))) else (if j < 21 then (if j < 19 then 102 else (if j < 20 then 104 else 560)) else (if j < 22 then (-55) else (if j < 23 then (-589) else 282)))))
        else
          (if i < 13 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 59 else (if j < 2 then 128 else (-984))) else (if j < 4 then 59 else (if j < 5 then 925 else 128))) else (if j < 9 then (if j < 7 then 59 else (if j < 8 then (-187) else 925)) else (if j < 10 then 59 else (if j < 11 then (-984) else (-187))))) else (if j < 18 then (if j < 15 then (if j < 13 then 59 else (if j < 14 then 128 else (-984))) else (if j < 16 then 59 else (if j < 17 then 925 else 128))) else (if j < 21 then (if j < 19 then 59 else (if j < 20 then (-187) else 925)) else (if j < 22 then 59 else (if j < 23 then (-984) else (-187))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-245) else (if j < 2 then (-784) else (-50))) else (if j < 4 then (-245) else (if j < 5 then 295 else (-784)))) else (if j < 9 then (if j < 7 then (-245) else (if j < 8 then 1029 else 295)) else (if j < 10 then (-245) else (if j < 11 then (-50) else 1029)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-245) else (if j < 14 then (-784) else (-50))) else (if j < 16 then (-245) else (if j < 17 then 295 else (-784)))) else (if j < 21 then (if j < 19 then (-245) else (if j < 20 then 1029 else 295)) else (if j < 22 then (-245) else (if j < 23 then (-50) else 1029)))))))
      else
        (if i < 15 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-751) else (if j < 2 then 684 else 356)) else (if j < 4 then (-751) else (if j < 5 then 395 else 684))) else (if j < 9 then (if j < 7 then (-751) else (if j < 8 then 67 else 395)) else (if j < 10 then (-751) else (if j < 11 then 356 else 67)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-751) else (if j < 14 then 684 else 356)) else (if j < 16 then (-751) else (if j < 17 then 395 else 684))) else (if j < 21 then (if j < 19 then (-751) else (if j < 20 then 67 else 395)) else (if j < 22 then (-751) else (if j < 23 then 356 else 67)))))
        else
          (if i < 16 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 1140 else (if j < 2 then 320 else (-320))) else (if j < 4 then (-1140) else (if j < 5 then (-320) else 320))) else (if j < 9 then (if j < 7 then 1140 else (if j < 8 then 320 else (-320))) else (if j < 10 then (-1140) else (if j < 11 then (-320) else 320)))) else (if j < 18 then (if j < 15 then (if j < 13 then 1140 else (if j < 14 then 320 else (-320))) else (if j < 16 then (-1140) else (if j < 17 then (-320) else 320))) else (if j < 21 then (if j < 19 then 1140 else (if j < 20 then 320 else (-320))) else (if j < 22 then (-1140) else (if j < 23 then (-320) else 320)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 133 else (if j < 2 then (-170) else (-38))) else (if j < 4 then 221 else (if j < 5 then 658 else 1516))) else (if j < 9 then (if j < 7 then 581 else (if j < 8 then 119 else (-403))) else (if j < 10 then (-680) else (if j < 11 then (-1510) else (-543))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-133) else (if j < 14 then 170 else 38)) else (if j < 16 then (-221) else (if j < 17 then (-658) else (-1516)))) else (if j < 21 then (if j < 19 then (-581) else (if j < 20 then (-119) else 403)) else (if j < 22 then 680 else (if j < 23 then 1510 else 543))))))))
    else
      (if i < 20 then
        (if i < 18 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-10) else (if j < 2 then 913 else 1179)) else (if j < 4 then 871 else (if j < 5 then 1272 else 495))) else (if j < 9 then (if j < 7 then 50 else (if j < 8 then (-354) else 486)) else (if j < 10 then 323 else (if j < 11 then 424 else 940)))) else (if j < 18 then (if j < 15 then (if j < 13 then 10 else (if j < 14 then (-913) else (-1179))) else (if j < 16 then (-871) else (if j < 17 then (-1272) else (-495)))) else (if j < 21 then (if j < 19 then (-50) else (if j < 20 then 354 else (-486))) else (if j < 22 then (-323) else (if j < 23 then (-424) else (-940))))))
        else
          (if i < 19 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 696 else (if j < 2 then 875 else 1153)) else (if j < 4 then 141 else (if j < 5 then (-756) else (-429)))) else (if j < 9 then (if j < 7 then (-534) else (if j < 8 then (-1075) else (-262))) else (if j < 10 then (-275) else (if j < 11 then (-513) else (-1084))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-696) else (if j < 14 then (-875) else (-1153))) else (if j < 16 then (-141) else (if j < 17 then 756 else 429))) else (if j < 21 then (if j < 19 then 534 else (if j < 20 then 1075 else 262)) else (if j < 22 then 275 else (if j < 23 then 513 else 1084)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-603) else (if j < 2 then (-1062) else 189)) else (if j < 4 then 197 else (if j < 5 then 364 else (-170)))) else (if j < 9 then (if j < 7 then (-490) else (if j < 8 then (-1209) else (-1513))) else (if j < 10 then (-473) else (if j < 11 then 183 else 634)))) else (if j < 18 then (if j < 15 then (if j < 13 then 603 else (if j < 14 then 1062 else (-189))) else (if j < 16 then (-197) else (if j < 17 then (-364) else 170))) else (if j < 21 then (if j < 19 then 490 else (if j < 20 then 1209 else 1513)) else (if j < 22 then 473 else (if j < 23 then (-183) else (-634))))))))
      else
        (if i < 21 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-141) else (if j < 2 then 800 else 1080)) else (if j < 4 then 421 else (if j < 5 then (-660) else (-800)))) else (if j < 9 then (if j < 7 then 141 else (if j < 8 then 940 else 660)) else (if j < 10 then (-421) else (if j < 11 then (-1080) else (-940))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-141) else (if j < 14 then 800 else 1080)) else (if j < 16 then 421 else (if j < 17 then (-660) else (-800)))) else (if j < 21 then (if j < 19 then 141 else (if j < 20 then 940 else 660)) else (if j < 22 then (-421) else (if j < 23 then (-1080) else (-940))))))
        else
          (if i < 22 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 1463 else (if j < 2 then 772 else 174)) else (if j < 4 then 266 else (if j < 5 then 93 else (-772)))) else (if j < 9 then (if j < 7 then (-1463) else (if j < 8 then (-691) else (-93))) else (if j < 10 then (-266) else (if j < 11 then (-174) else 691)))) else (if j < 18 then (if j < 15 then (if j < 13 then 1463 else (if j < 14 then 772 else 174)) else (if j < 16 then 266 else (if j < 17 then 93 else (-772)))) else (if j < 21 then (if j < 19 then (-1463) else (if j < 20 then (-691) else (-93))) else (if j < 22 then (-266) else (if j < 23 then (-174) else 691)))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 235 else (if j < 2 then 386 else (-433))) else (if j < 4 then (-1402) else (if j < 5 then (-970) else (-386)))) else (if j < 9 then (if j < 7 then (-235) else (if j < 8 then 151 else 970)) else (if j < 10 then 1402 else (if j < 11 then 433 else (-151))))) else (if j < 18 then (if j < 15 then (if j < 13 then 235 else (if j < 14 then 386 else (-433))) else (if j < 16 then (-1402) else (if j < 17 then (-970) else (-386)))) else (if j < 21 then (if j < 19 then (-235) else (if j < 20 then 151 else 970)) else (if j < 22 then 1402 else (if j < 23 then 433 else (-151)))))))))))
  else 0

def mcgeeHoffmanR (i j : Nat) : Int :=
  if i < 24 && j < 24 then
    (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 143418 else (if j < 2 then (-6775) else (-7304))) else (if j < 4 then (-5665) else (if j < 5 then (-6541) else (-6022)))) else (if j < 9 then (if j < 7 then (-7954) else (if j < 8 then (-6172) else (-3961))) else (if j < 10 then (-5001) else (if j < 11 then (-5172) else (-7748))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7680) else (if j < 14 then (-6337) else (-7006))) else (if j < 16 then (-5601) else (if j < 17 then (-6687) else (-5498)))) else (if j < 21 then (if j < 19 then (-6616) else (if j < 20 then (-5258) else (-4591))) else (if j < 22 then (-4957) else (if j < 23 then (-7030) else (-7842))))))
        else
          (if i < 2 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6775) else (if j < 2 then 142368 else (-8680))) else (if j < 4 then (-6667) else (if j < 5 then (-8000) else (-6454)))) else (if j < 9 then (if j < 7 then (-5252) else (if j < 8 then (-5537) else (-7087))) else (if j < 10 then (-5140) else (if j < 11 then (-5889) else (-5858))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6337) else (if j < 14 then (-5464) else (-5756))) else (if j < 16 then (-6769) else (if j < 17 then (-4800) else (-8034)))) else (if j < 21 then (if j < 19 then (-6268) else (if j < 20 then (-5995) else (-7313))) else (if j < 22 then (-4376) else (if j < 23 then (-4683) else (-5234))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7304) else (if j < 2 then (-8680) else 144446)) else (if j < 4 then (-8299) else (if j < 5 then (-6541) else (-4815)))) else (if j < 9 then (if j < 7 then (-6970) else (if j < 8 then (-4397) else (-6200))) else (if j < 10 then (-6267) else (if j < 11 then (-7634) else (-4680))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7006) else (if j < 14 then (-5756) else (-3104))) else (if j < 16 then (-7961) else (if j < 17 then (-6031) else (-5757)))) else (if j < 21 then (if j < 19 then (-5232) else (if j < 20 then (-6141) else (-5908))) else (if j < 22 then (-5665) else (if j < 23 then (-5676) else (-8422))))))))
      else
        (if i < 4 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5665) else (if j < 2 then (-6667) else (-8299))) else (if j < 4 then 144734 else (if j < 5 then (-5926) else (-5574)))) else (if j < 9 then (if j < 7 then (-6232) else (if j < 8 then (-6289) else (-4755))) else (if j < 10 then (-7854) else (if j < 11 then (-6497) else (-5238))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5601) else (if j < 14 then (-6769) else (-7961))) else (if j < 16 then (-5248) else (if j < 17 then (-5544) else (-3942)))) else (if j < 21 then (if j < 19 then (-3726) else (if j < 20 then (-6845) else (-7235))) else (if j < 22 then (-10464) else (if j < 23 then (-5435) else (-6968))))))
        else
          (if i < 5 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6541) else (if j < 2 then (-8000) else (-6541))) else (if j < 4 then (-5926) else (if j < 5 then 144639 else (-7390)))) else (if j < 9 then (if j < 7 then (-3944) else (if j < 8 then (-6238) else (-7970))) else (if j < 10 then (-4981) else (if j < 11 then (-5257) else (-7728))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6687) else (if j < 14 then (-4800) else (-6031))) else (if j < 16 then (-5544) else (if j < 17 then (-7631) else (-7010)))) else (if j < 21 then (if j < 19 then (-4608) else (if j < 20 then (-5034) else (-5738))) else (if j < 22 then (-7009) else (if j < 23 then (-6851) else (-7180))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6022) else (if j < 2 then (-6454) else (-4815))) else (if j < 4 then (-5574) else (if j < 5 then (-7390) else 143071))) else (if j < 9 then (if j < 7 then (-5551) else (if j < 8 then (-6060) else (-6204))) else (if j < 10 then (-6262) else (if j < 11 then (-5235) else (-4689))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5498) else (if j < 14 then (-8034) else (-5757))) else (if j < 16 then (-3942) else (if j < 17 then (-7010) else (-6167)))) else (if j < 21 then (if j < 19 then (-7561) else (if j < 20 then (-5032) else (-6596))) else (if j < 22 then (-7174) else (if j < 23 then (-9201) else (-6843)))))))))
    else
      (if i < 9 then
        (if i < 7 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7954) else (if j < 2 then (-5252) else (-6970))) else (if j < 4 then (-6232) else (if j < 5 then (-3944) else (-5551)))) else (if j < 9 then (if j < 7 then 143945 else (if j < 8 then (-8212) else (-6851))) else (if j < 10 then (-4792) else (if j < 11 then (-7124) else (-4697))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6616) else (if j < 14 then (-6268) else (-5232))) else (if j < 16 then (-3726) else (if j < 17 then (-4608) else (-7561)))) else (if j < 21 then (if j < 19 then (-8207) else (if j < 20 then (-7378) else (-6377))) else (if j < 22 then (-6474) else (if j < 23 then (-7186) else (-6733))))))
        else
          (if i < 8 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6172) else (if j < 2 then (-5537) else (-4397))) else (if j < 4 then (-6289) else (if j < 5 then (-6238) else (-6060)))) else (if j < 9 then (if j < 7 then (-8212) else (if j < 8 then 145157 else (-9110))) else (if j < 10 then (-6608) else (if j < 11 then (-7651) else (-8465))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5258) else (if j < 14 then (-5995) else (-6141))) else (if j < 16 then (-6845) else (if j < 17 then (-5034) else (-5032)))) else (if j < 21 then (if j < 19 then (-7378) else (if j < 20 then (-4863) else (-5798))) else (if j < 22 then (-5598) else (if j < 23 then (-5451) else (-7025))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-3961) else (if j < 2 then (-7087) else (-6200))) else (if j < 4 then (-4755) else (if j < 5 then (-7970) else (-6204)))) else (if j < 9 then (if j < 7 then (-6851) else (if j < 8 then (-9110) else 143002)) else (if j < 10 then (-7342) else (if j < 11 then (-7293) else (-5889))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-4591) else (if j < 14 then (-7313) else (-5908))) else (if j < 16 then (-7235) else (if j < 17 then (-5738) else (-6596)))) else (if j < 21 then (if j < 19 then (-6377) else (if j < 20 then (-5798) else (-5994))) else (if j < 22 then (-4128) else (if j < 23 then (-5279) else (-5383))))))))
      else
        (if i < 10 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5001) else (if j < 2 then (-5140) else (-6267))) else (if j < 4 then (-7854) else (if j < 5 then (-4981) else (-6262)))) else (if j < 9 then (if j < 7 then (-4792) else (if j < 8 then (-6608) else (-7342))) else (if j < 10 then 145220 else (if j < 11 then (-8032) else (-6533))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-4957) else (if j < 14 then (-4376) else (-5665))) else (if j < 16 then (-10464) else (if j < 17 then (-7009) else (-7174)))) else (if j < 21 then (if j < 19 then (-6474) else (if j < 20 then (-5598) else (-4128))) else (if j < 22 then (-5734) else (if j < 23 then (-8228) else (-6601))))))
        else
          (if i < 11 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5172) else (if j < 2 then (-5889) else (-7634))) else (if j < 4 then (-6497) else (if j < 5 then (-5257) else (-5235)))) else (if j < 9 then (if j < 7 then (-7124) else (if j < 8 then (-7651) else (-7293))) else (if j < 10 then (-8032) else (if j < 11 then 145808 else (-6475))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7030) else (if j < 14 then (-4683) else (-5676))) else (if j < 16 then (-5435) else (if j < 17 then (-6851) else (-9201)))) else (if j < 21 then (if j < 19 then (-7186) else (if j < 20 then (-5451) else (-5279))) else (if j < 22 then (-8228) else (if j < 23 then (-4466) else (-4063))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7748) else (if j < 2 then (-5858) else (-4680))) else (if j < 4 then (-5238) else (if j < 5 then (-7728) else (-4689)))) else (if j < 9 then (if j < 7 then (-4697) else (if j < 8 then (-8465) else (-5889))) else (if j < 10 then (-6533) else (if j < 11 then (-6475) else 145683)))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7842) else (if j < 14 then (-5234) else (-8422))) else (if j < 16 then (-6968) else (if j < 17 then (-7180) else (-6843)))) else (if j < 21 then (if j < 19 then (-6733) else (if j < 20 then (-7025) else (-5383))) else (if j < 22 then (-6601) else (if j < 23 then (-4063) else (-5389))))))))))
  else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7680) else (if j < 2 then (-6337) else (-7006))) else (if j < 4 then (-5601) else (if j < 5 then (-6687) else (-5498)))) else (if j < 9 then (if j < 7 then (-6616) else (if j < 8 then (-5258) else (-4591))) else (if j < 10 then (-4957) else (if j < 11 then (-7030) else (-7842))))) else (if j < 18 then (if j < 15 then (if j < 13 then 143418 else (if j < 14 then (-6775) else (-7304))) else (if j < 16 then (-5665) else (if j < 17 then (-6541) else (-6022)))) else (if j < 21 then (if j < 19 then (-7954) else (if j < 20 then (-6172) else (-3961))) else (if j < 22 then (-5001) else (if j < 23 then (-5172) else (-7748))))))
        else
          (if i < 14 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6337) else (if j < 2 then (-5464) else (-5756))) else (if j < 4 then (-6769) else (if j < 5 then (-4800) else (-8034)))) else (if j < 9 then (if j < 7 then (-6268) else (if j < 8 then (-5995) else (-7313))) else (if j < 10 then (-4376) else (if j < 11 then (-4683) else (-5234))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6775) else (if j < 14 then 142368 else (-8680))) else (if j < 16 then (-6667) else (if j < 17 then (-8000) else (-6454)))) else (if j < 21 then (if j < 19 then (-5252) else (if j < 20 then (-5537) else (-7087))) else (if j < 22 then (-5140) else (if j < 23 then (-5889) else (-5858))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7006) else (if j < 2 then (-5756) else (-3104))) else (if j < 4 then (-7961) else (if j < 5 then (-6031) else (-5757)))) else (if j < 9 then (if j < 7 then (-5232) else (if j < 8 then (-6141) else (-5908))) else (if j < 10 then (-5665) else (if j < 11 then (-5676) else (-8422))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7304) else (if j < 14 then (-8680) else 144446)) else (if j < 16 then (-8299) else (if j < 17 then (-6541) else (-4815)))) else (if j < 21 then (if j < 19 then (-6970) else (if j < 20 then (-4397) else (-6200))) else (if j < 22 then (-6267) else (if j < 23 then (-7634) else (-4680))))))))
      else
        (if i < 16 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5601) else (if j < 2 then (-6769) else (-7961))) else (if j < 4 then (-5248) else (if j < 5 then (-5544) else (-3942)))) else (if j < 9 then (if j < 7 then (-3726) else (if j < 8 then (-6845) else (-7235))) else (if j < 10 then (-10464) else (if j < 11 then (-5435) else (-6968))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5665) else (if j < 14 then (-6667) else (-8299))) else (if j < 16 then 144734 else (if j < 17 then (-5926) else (-5574)))) else (if j < 21 then (if j < 19 then (-6232) else (if j < 20 then (-6289) else (-4755))) else (if j < 22 then (-7854) else (if j < 23 then (-6497) else (-5238))))))
        else
          (if i < 17 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6687) else (if j < 2 then (-4800) else (-6031))) else (if j < 4 then (-5544) else (if j < 5 then (-7631) else (-7010)))) else (if j < 9 then (if j < 7 then (-4608) else (if j < 8 then (-5034) else (-5738))) else (if j < 10 then (-7009) else (if j < 11 then (-6851) else (-7180))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6541) else (if j < 14 then (-8000) else (-6541))) else (if j < 16 then (-5926) else (if j < 17 then 144639 else (-7390)))) else (if j < 21 then (if j < 19 then (-3944) else (if j < 20 then (-6238) else (-7970))) else (if j < 22 then (-4981) else (if j < 23 then (-5257) else (-7728))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5498) else (if j < 2 then (-8034) else (-5757))) else (if j < 4 then (-3942) else (if j < 5 then (-7010) else (-6167)))) else (if j < 9 then (if j < 7 then (-7561) else (if j < 8 then (-5032) else (-6596))) else (if j < 10 then (-7174) else (if j < 11 then (-9201) else (-6843))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6022) else (if j < 14 then (-6454) else (-4815))) else (if j < 16 then (-5574) else (if j < 17 then (-7390) else 143071))) else (if j < 21 then (if j < 19 then (-5551) else (if j < 20 then (-6060) else (-6204))) else (if j < 22 then (-6262) else (if j < 23 then (-5235) else (-4689)))))))))
    else
      (if i < 21 then
        (if i < 19 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-6616) else (if j < 2 then (-6268) else (-5232))) else (if j < 4 then (-3726) else (if j < 5 then (-4608) else (-7561)))) else (if j < 9 then (if j < 7 then (-8207) else (if j < 8 then (-7378) else (-6377))) else (if j < 10 then (-6474) else (if j < 11 then (-7186) else (-6733))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7954) else (if j < 14 then (-5252) else (-6970))) else (if j < 16 then (-6232) else (if j < 17 then (-3944) else (-5551)))) else (if j < 21 then (if j < 19 then 143945 else (if j < 20 then (-8212) else (-6851))) else (if j < 22 then (-4792) else (if j < 23 then (-7124) else (-4697))))))
        else
          (if i < 20 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-5258) else (if j < 2 then (-5995) else (-6141))) else (if j < 4 then (-6845) else (if j < 5 then (-5034) else (-5032)))) else (if j < 9 then (if j < 7 then (-7378) else (if j < 8 then (-4863) else (-5798))) else (if j < 10 then (-5598) else (if j < 11 then (-5451) else (-7025))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-6172) else (if j < 14 then (-5537) else (-4397))) else (if j < 16 then (-6289) else (if j < 17 then (-6238) else (-6060)))) else (if j < 21 then (if j < 19 then (-8212) else (if j < 20 then 145157 else (-9110))) else (if j < 22 then (-6608) else (if j < 23 then (-7651) else (-8465))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-4591) else (if j < 2 then (-7313) else (-5908))) else (if j < 4 then (-7235) else (if j < 5 then (-5738) else (-6596)))) else (if j < 9 then (if j < 7 then (-6377) else (if j < 8 then (-5798) else (-5994))) else (if j < 10 then (-4128) else (if j < 11 then (-5279) else (-5383))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-3961) else (if j < 14 then (-7087) else (-6200))) else (if j < 16 then (-4755) else (if j < 17 then (-7970) else (-6204)))) else (if j < 21 then (if j < 19 then (-6851) else (if j < 20 then (-9110) else 143002)) else (if j < 22 then (-7342) else (if j < 23 then (-7293) else (-5889))))))))
      else
        (if i < 22 then
          (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-4957) else (if j < 2 then (-4376) else (-5665))) else (if j < 4 then (-10464) else (if j < 5 then (-7009) else (-7174)))) else (if j < 9 then (if j < 7 then (-6474) else (if j < 8 then (-5598) else (-4128))) else (if j < 10 then (-5734) else (if j < 11 then (-8228) else (-6601))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5001) else (if j < 14 then (-5140) else (-6267))) else (if j < 16 then (-7854) else (if j < 17 then (-4981) else (-6262)))) else (if j < 21 then (if j < 19 then (-4792) else (if j < 20 then (-6608) else (-7342))) else (if j < 22 then 145220 else (if j < 23 then (-8032) else (-6533))))))
        else
          (if i < 23 then
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7030) else (if j < 2 then (-4683) else (-5676))) else (if j < 4 then (-5435) else (if j < 5 then (-6851) else (-9201)))) else (if j < 9 then (if j < 7 then (-7186) else (if j < 8 then (-5451) else (-5279))) else (if j < 10 then (-8228) else (if j < 11 then (-4466) else (-4063))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-5172) else (if j < 14 then (-5889) else (-7634))) else (if j < 16 then (-6497) else (if j < 17 then (-5257) else (-5235)))) else (if j < 21 then (if j < 19 then (-7124) else (if j < 20 then (-7651) else (-7293))) else (if j < 22 then (-8032) else (if j < 23 then 145808 else (-6475))))))
          else
            (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (-7842) else (if j < 2 then (-5234) else (-8422))) else (if j < 4 then (-6968) else (if j < 5 then (-7180) else (-6843)))) else (if j < 9 then (if j < 7 then (-6733) else (if j < 8 then (-7025) else (-5383))) else (if j < 10 then (-6601) else (if j < 11 then (-4063) else (-5389))))) else (if j < 18 then (if j < 15 then (if j < 13 then (-7748) else (if j < 14 then (-5858) else (-4680))) else (if j < 16 then (-5238) else (if j < 17 then (-7728) else (-4689)))) else (if j < 21 then (if j < 19 then (-4697) else (if j < 20 then (-8465) else (-5889))) else (if j < 22 then (-6533) else (if j < 23 then (-6475) else 145683))))))))))
  else 0


/-- Rational Hoffman-Delsarte bound on McGee-24 (`s = 8/3`, `17 * |S| ≤ 192`, hence `|S| ≤ 11`). -/
theorem mcgee_hoffman_upper {x : Nat → Int} (hind : IsIndepIndicator 24 mcgeeAdj x) :
    cardNat 24 x ≤ 11 :=
  n_le_of_mul_le_lt
    (hoffman_of_checkGramDD (D := 200) (Nat.succ_pos 199)
      (rfl : checkGramDD 24 23 200 72 192 17 mcgeeMask mcgeeHoffmanU mcgeeHoffmanR = true) hind)
    (nat_lt_of_blt (rfl : Nat.blt 192 204 = true))

/-- Exact Rational Dual Lovasz theta SDP Certificate on McGee-24 (`theta = 109/10 < 11`, hence `|S| ≤ 10`),
    strictly beating the Hoffman spectral bound (`(9*sqrt(17)-15)/2 ≈ 11.054`)! -/
theorem mcgee_lovasz_theta_upper {x : Nat → Int} (hind : IsIndepIndicator 24 mcgeeAdj x) :
    cardNat 24 x ≤ 10 :=
  n_le_of_mul_le_lt
    (lovasz_of_checkLovaszGramDD (D := 150) (Nat.succ_pos 149)
      (rfl : checkLovaszGramDD 24 24 150 109 10 mcgeeMask mcgeeLovaszY mcgeeLovaszU mcgeeLovaszR = true) hind)
    (nat_lt_of_blt (rfl : Nat.blt 109 110 = true))

theorem mcgee_witness :
    IsIndepIndicator 24 mcgeeAdj (fun i => bitAt mcgeeWitMask i) ∧
    cardNat 24 (fun i => bitAt mcgeeWitMask i) = 10 :=
  indepWitness_of_check (rfl : checkIndepWitness 24 10 mcgeeMask mcgeeWitMask = true)

/-! ### 2. Tutte-Coxeter 30-Vertex Cage (Girth 8, 3-Regular, Bipartite) -/

def tutteCoxeterMask (i : Nat) : Nat :=
  if i < 30 then
    (if i < 15 then
    (if i < 7 then
      (if i < 3 then
        (if i < 1 then 229376 else (if i < 2 then 1835008 else 14680064))
      else
        (if i < 5 then (if i < 4 then 117440512 else 939524096) else (if i < 6 then 153092096 else 302252032)))
    else
      (if i < 11 then
        (if i < 9 then (if i < 8 then 541589504 else 76546048) else (if i < 10 then 604012544 else 276889600))
      else
        (if i < 13 then (if i < 12 then 37879808 else 135397376) else (if i < 14 then 17367040 else 2392064))))
  else
    (if i < 22 then
      (if i < 18 then
        (if i < 16 then 16897 else (if i < 17 then 9217 else 6145))
      else
        (if i < 20 then (if i < 19 then 16450 else 8322) else (if i < 21 then 4354 else 16420)))
    else
      (if i < 26 then
        (if i < 24 then (if i < 23 then 2180 else 1284) else (if i < 25 then 8232 else 2120))
      else
        (if i < 28 then (if i < 27 then 776 else 4144) else (if i < 29 then 1104 else 656)))))
  else 0

def tutteCoxeterAdj : Nat → Nat → Int := adjOfMask tutteCoxeterMask
def tutteCoxeterWitMask : Nat := 32767

def tcB1 (i j : Nat) : Int :=
  if i < 30 && j < 30 then
    (if i < 15 then
    (if i < 7 then
      (if i < 3 then
        (if i < 1 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-12) else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then (-4) else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
        else
          (if i < 2 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-12) else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else (-4)) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-12))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 2 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 0 else 2)) else (if j < 13 then (if j < 12 then 2 else 0) else (if j < 14 then 0 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))))
      else
        (if i < 5 then
          (if i < 4 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-12) else 0) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 2) else (if j < 10 then 2 else 0)) else (if j < 13 then (if j < 12 then 2 else 0) else (if j < 14 then 2 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else (-4))) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else (-12)) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 0) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 0 else 2) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then (-4) else (-4)))))))
        else
          (if i < 6 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then (-12) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 2 else 0)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 0 else (-12)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 2)) else (if j < 13 then (if j < 12 then 2 else 0) else (if j < 14 then 0 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else (-4))) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then (-4) else 1))))))))
    else
      (if i < 11 then
        (if i < 9 then
          (if i < 8 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 0 else 2) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-12) else 0) else (if j < 10 then 2 else 0)) else (if j < 13 then (if j < 12 then 2 else 0) else (if j < 14 then 2 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else (-4)) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else (-4))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-12)) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 0 else 2) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else 1))))))
        else
          (if i < 10 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then (-12) else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else (-4))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 2)) else (if j < 5 then (if j < 4 then 0 else 2) else (if j < 6 then 0 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 2) else (if j < 10 then 0 else (-12))) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 2 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then (-4) else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then (-4) else 1)))))))
      else
        (if i < 13 then
          (if i < 12 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 2)) else (if j < 5 then (if j < 4 then 2 else 0) else (if j < 6 then 0 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then (-12) else 2) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else 1) else (if j < 25 then 1 else (-4))) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 0)) else (if j < 5 then (if j < 4 then 0 else 2) else (if j < 6 then 2 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 2) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 2 else (-12)) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then 1 else 1))))))
        else
          (if i < 14 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 0)) else (if j < 5 then (if j < 4 then 2 else 0) else (if j < 6 then 2 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 0) else (if j < 10 then 0 else 2)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-12) else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then (-4) else 1)) else (if j < 20 then (if j < 19 then 1 else (-4)) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 2 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else (-12))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))))))
  else
    (if i < 22 then
      (if i < 18 then
        (if i < 16 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-12) else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 0) else (if j < 21 then 0 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 2 else 0) else (if j < 29 then 0 else 2)))))
        else
          (if i < 17 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then (-12) else 2)) else (if j < 20 then (if j < 19 then 0 else 2) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 2) else (if j < 25 then 2 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 2 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else (-12))) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 2 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 0) else (if j < 25 then 0 else 2)) else (if j < 28 then (if j < 27 then 0 else 2) else (if j < 29 then 0 else 0)))))))
      else
        (if i < 20 then
          (if i < 19 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then (-12) else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 2)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 2 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 2 else 0)) else (if j < 20 then (if j < 19 then 2 else (-12)) else (if j < 21 then 2 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 0) else (if j < 25 then 2 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 2))))))
        else
          (if i < 21 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then (-12) else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 2) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 2 else 0) else (if j < 21 then 0 else (-12)))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 0)) else (if j < 28 then (if j < 27 then 0 else 2) else (if j < 29 then 0 else 0))))))))
    else
      (if i < 26 then
        (if i < 24 then
          (if i < 23 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 2)) else (if j < 20 then (if j < 19 then 0 else 2) else (if j < 21 then 0 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then (-12) else 2) else (if j < 25 then 0 else 2)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 2 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else (-12)) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 2 else 0) else (if j < 29 then 2 else 0))))))
        else
          (if i < 25 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 2 else 0)) else (if j < 20 then (if j < 19 then 0 else 2) else (if j < 21 then 0 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then (-12) else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 2)) else (if j < 20 then (if j < 19 then 2 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 0) else (if j < 25 then 2 else (-12))) else (if j < 28 then (if j < 27 then 2 else 0) else (if j < 29 then 2 else 0)))))))
      else
        (if i < 28 then
          (if i < 27 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 2 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then (-12) else 0) else (if j < 29 then 0 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 2)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 2 else 0)) else (if j < 28 then (if j < 27 then 0 else (-12)) else (if j < 29 then 2 else 2))))))
        else
          (if i < 29 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 2 else 0)) else (if j < 20 then (if j < 19 then 2 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 2) else (if j < 25 then 0 else 2)) else (if j < 28 then (if j < 27 then 0 else 2) else (if j < 29 then (-12) else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 2) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else (-12)))))))))))
  else 0

def tcB2 (i j : Nat) : Int :=
  if i < 30 && j < 30 then
    (if i < 15 then
    (if i < 7 then
      (if i < 3 then
        (if i < 1 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then (-4) else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
        else
          (if i < 2 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else (-4)) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))))
      else
        (if i < 5 then
          (if i < 4 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else (-4))) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then (-4) else (-4)))))))
        else
          (if i < 6 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else (-4))) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then (-4) else 1))))))))
    else
      (if i < 11 then
        (if i < 9 then
          (if i < 8 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else (-4)) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else (-4))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else 1))))))
        else
          (if i < 10 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then (-4) else 1) else (if j < 29 then 1 else (-4))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then (-4) else 1)) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else (-4)) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then (-4) else 1)))))))
      else
        (if i < 13 then
          (if i < 12 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then (-4) else 1) else (if j < 25 then 1 else (-4))) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then 1 else (-4))) else (if j < 20 then (if j < 19 then 1 else 1) else (if j < 21 then (-4) else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else (-4)) else (if j < 29 then 1 else 1))))))
        else
          (if i < 14 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then 1 else (if j < 17 then (-4) else 1)) else (if j < 20 then (if j < 19 then 1 else (-4)) else (if j < 21 then 1 else 1))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then (-4) else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-4) else (if j < 17 then 1 else 1)) else (if j < 20 then (if j < 19 then (-4) else 1) else (if j < 21 then 1 else (-4)))) else (if j < 26 then (if j < 24 then (if j < 23 then 1 else 1) else (if j < 25 then 1 else 1)) else (if j < 28 then (if j < 27 then 1 else 1) else (if j < 29 then 1 else 1)))))))))
  else
    (if i < 22 then
      (if i < 18 then
        (if i < 16 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
        else
          (if i < 17 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-4) else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))))
      else
        (if i < 20 then
          (if i < 19 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0))))))
        else
          (if i < 21 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then (-4) else 1)) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else (-4))))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0))))))))
    else
      (if i < 26 then
        (if i < 24 then
          (if i < 23 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else (-4))) else (if j < 5 then (if j < 4 then 1 else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0))))))
        else
          (if i < 25 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then (-4) else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then (-4) else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))))
      else
        (if i < 28 then
          (if i < 27 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then (-4) else 1) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else (-4)) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then (-4) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 1 else (-4)) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0))))))
        else
          (if i < 29 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then 1 else (-4)))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else (-4))) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else (-4)) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then (-4) else 1) else (if j < 10 then (-4) else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1)))) else (if j < 22 then (if j < 18 then (if j < 16 then 0 else (if j < 17 then 0 else 0)) else (if j < 20 then (if j < 19 then 0 else 0) else (if j < 21 then 0 else 0))) else (if j < 26 then (if j < 24 then (if j < 23 then 0 else 0) else (if j < 25 then 0 else 0)) else (if j < 28 then (if j < 27 then 0 else 0) else (if j < 29 then 0 else 0))))))))))
  else 0

def tcB3 (i j : Nat) : Int :=
  if i < 30 && j < 30 then
    (if i < 15 then
    (if i < 7 then
      (if i < 3 then
        (if i < 1 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-12) else (if j < 2 then 3 else 3)) else (if j < 5 then (if j < 4 then 3 else 3) else (if j < 6 then 3 else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 3) else (if j < 10 then (-2) else (-2))) else (if j < 13 then (if j < 12 then (-2) else (-2)) else (if j < 14 then (-2) else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-8) else (if j < 17 then (-8) else (-8))) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))
        else
          (if i < 2 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then (-12) else 3)) else (if j < 5 then (if j < 4 then 3 else 3) else (if j < 6 then 3 else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else (-2)) else (if j < 10 then 3 else 3)) else (if j < 13 then (if j < 12 then 3 else (-2)) else (if j < 14 then (-2) else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then (-8) else (-8)) else (if j < 21 then (-8) else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then 3 else (-12))) else (if j < 5 then (if j < 4 then 3 else 3) else (if j < 6 then (-2) else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else (-2)) else (if j < 10 then 3 else (-2))) else (if j < 13 then (if j < 12 then (-2) else 3) else (if j < 14 then 3 else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else (-8)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-8) else (-8)) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))))
      else
        (if i < 5 then
          (if i < 4 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then 3 else 3)) else (if j < 5 then (if j < 4 then (-12) else 3) else (if j < 6 then (-2) else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else (-2)) else (if j < 10 then (-2) else 3)) else (if j < 13 then (if j < 12 then (-2) else 3) else (if j < 14 then (-2) else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then (-8) else (-8))) else (if j < 28 then (if j < 27 then (-8) else 2) else (if j < 29 then 2 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then 3 else 3)) else (if j < 5 then (if j < 4 then 3 else (-12)) else (if j < 6 then (-2) else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else 3) else (if j < 10 then (-2) else (-2))) else (if j < 13 then (if j < 12 then 3 else (-2)) else (if j < 14 then 3 else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else (-8)) else (if j < 29 then (-8) else (-8)))))))
        else
          (if i < 6 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then 3 else (-2))) else (if j < 5 then (if j < 4 then (-2) else (-2)) else (if j < 6 then (-12) else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 3) else (if j < 10 then 3 else 3)) else (if j < 13 then (if j < 12 then 3 else (-2)) else (if j < 14 then (-2) else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else (-8)))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then (-8) else 2)) else (if j < 28 then (if j < 27 then 2 else (-8)) else (if j < 29 then 2 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then (-2) else 3)) else (if j < 5 then (if j < 4 then (-2) else (-2)) else (if j < 6 then 3 else (-12)))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 3) else (if j < 10 then 3 else (-2))) else (if j < 13 then (if j < 12 then (-2) else 3) else (if j < 14 then 3 else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then (-8) else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else (-8))) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then (-8) else 2))))))))
    else
      (if i < 11 then
        (if i < 9 then
          (if i < 8 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then (-2) else (-2))) else (if j < 5 then (if j < 4 then 3 else (-2)) else (if j < 6 then 3 else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then (-12) else 3) else (if j < 10 then (-2) else 3)) else (if j < 13 then (if j < 12 then (-2) else 3) else (if j < 14 then (-2) else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else (-8)) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then (-8) else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else (-8))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 3 else (if j < 2 then (-2) else (-2))) else (if j < 5 then (if j < 4 then (-2) else 3) else (if j < 6 then 3 else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else (-12)) else (if j < 10 then (-2) else (-2))) else (if j < 13 then (if j < 12 then 3 else (-2)) else (if j < 14 then 3 else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then (-8) else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else (-8)) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then (-8) else 2) else (if j < 29 then 2 else 2))))))
        else
          (if i < 10 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then 3 else 3)) else (if j < 5 then (if j < 4 then (-2) else (-2)) else (if j < 6 then 3 else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else (-2)) else (if j < 10 then (-12) else 3)) else (if j < 13 then (if j < 12 then 3 else 3) else (if j < 14 then 3 else (-2))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-8) else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then (-8) else 2) else (if j < 29 then 2 else (-8))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then 3 else (-2))) else (if j < 5 then (if j < 4 then 3 else (-2)) else (if j < 6 then 3 else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else (-2)) else (if j < 10 then 3 else (-12))) else (if j < 13 then (if j < 12 then 3 else 3) else (if j < 14 then (-2) else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then (-8) else 2)) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else (-8)) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then (-8) else 2)))))))
      else
        (if i < 13 then
          (if i < 12 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then 3 else (-2))) else (if j < 5 then (if j < 4 then (-2) else 3) else (if j < 6 then 3 else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else 3) else (if j < 10 then 3 else 3)) else (if j < 13 then (if j < 12 then (-12) else (-2)) else (if j < 14 then 3 else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else (-8))) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then (-8) else 2) else (if j < 25 then 2 else (-8))) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then (-2) else 3)) else (if j < 5 then (if j < 4 then 3 else (-2)) else (if j < 6 then (-2) else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else (-2)) else (if j < 10 then 3 else 3)) else (if j < 13 then (if j < 12 then (-2) else (-12)) else (if j < 14 then 3 else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then 2 else (-8))) else (if j < 20 then (if j < 19 then 2 else 2) else (if j < 21 then (-8) else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else (-8)) else (if j < 29 then 2 else 2))))))
        else
          (if i < 14 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then (-2) else 3)) else (if j < 5 then (if j < 4 then (-2) else 3) else (if j < 6 then (-2) else 3))) else (if j < 11 then (if j < 9 then (if j < 8 then (-2) else 3) else (if j < 10 then 3 else (-2))) else (if j < 13 then (if j < 12 then 3 else 3) else (if j < 14 then (-12) else 3)))) else (if j < 22 then (if j < 18 then (if j < 16 then 2 else (if j < 17 then (-8) else 2)) else (if j < 20 then (if j < 19 then 2 else (-8)) else (if j < 21 then 2 else 2))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then (-8) else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-2) else (if j < 2 then (-2) else (-2))) else (if j < 5 then (if j < 4 then 3 else 3) else (if j < 6 then (-2) else (-2)))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 3) else (if j < 10 then (-2) else 3)) else (if j < 13 then (if j < 12 then 3 else 3) else (if j < 14 then 3 else (-12))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-8) else (if j < 17 then 2 else 2)) else (if j < 20 then (if j < 19 then (-8) else 2) else (if j < 21 then 2 else (-8)))) else (if j < 26 then (if j < 24 then (if j < 23 then 2 else 2) else (if j < 25 then 2 else 2)) else (if j < 28 then (if j < 27 then 2 else 2) else (if j < 29 then 2 else 2)))))))))
  else
    (if i < 22 then
      (if i < 18 then
        (if i < 16 then
          (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-8) else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then (-8) else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else (-8))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-12) else (if j < 17 then (-2) else (-2))) else (if j < 20 then (if j < 19 then (-2) else 3) else (if j < 21 then 3 else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else 3) else (if j < 25 then 3 else 3)) else (if j < 28 then (if j < 27 then (-2) else 3) else (if j < 29 then 3 else (-2))))))
        else
          (if i < 17 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-8) else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else (-8))) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then (-8) else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then (-12) else (-2))) else (if j < 20 then (if j < 19 then 3 else (-2)) else (if j < 21 then 3 else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else (-2)) else (if j < 25 then (-2) else 3)) else (if j < 28 then (if j < 27 then 3 else 3) else (if j < 29 then (-2) else 3)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then (-8) else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then (-8) else (-8)) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then (-2) else (-12))) else (if j < 20 then (if j < 19 then 3 else 3) else (if j < 21 then (-2) else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else 3) else (if j < 25 then 3 else (-2))) else (if j < 28 then (if j < 27 then 3 else (-2)) else (if j < 29 then 3 else 3)))))))
      else
        (if i < 20 then
          (if i < 19 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then (-8) else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else (-8)))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else (-8))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then 3 else 3)) else (if j < 20 then (if j < 19 then (-12) else (-2)) else (if j < 21 then (-2) else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else 3) else (if j < 25 then 3 else (-2))) else (if j < 28 then (if j < 27 then 3 else 3) else (if j < 29 then (-2) else 3)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then (-8) else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then (-8) else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then (-8) else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then (-2) else 3)) else (if j < 20 then (if j < 19 then (-2) else (-12)) else (if j < 21 then (-2) else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else 3) else (if j < 25 then (-2) else 3)) else (if j < 28 then (if j < 27 then 3 else 3) else (if j < 29 then 3 else (-2)))))))
        else
          (if i < 21 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then (-8) else 2)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else (-8)) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else (-8)) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then 3 else (-2))) else (if j < 20 then (if j < 19 then (-2) else (-2)) else (if j < 21 then (-12) else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else (-2)) else (if j < 25 then 3 else 3)) else (if j < 28 then (if j < 27 then (-2) else (-2)) else (if j < 29 then 3 else 3)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else (-8))) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then (-8) else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else (-8))))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then 3 else 3)) else (if j < 20 then (if j < 19 then (-2) else 3) else (if j < 21 then 3 else (-12)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else (-2)) else (if j < 25 then (-2) else 3)) else (if j < 28 then (if j < 27 then 3 else (-2)) else (if j < 29 then 3 else 3))))))))
    else
      (if i < 26 then
        (if i < 24 then
          (if i < 23 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else (-8))) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then (-8) else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then (-8) else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then 3 else (-2))) else (if j < 20 then (if j < 19 then 3 else (-2)) else (if j < 21 then 3 else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-12) else (-2)) else (if j < 25 then 3 else (-2))) else (if j < 28 then (if j < 27 then 3 else 3) else (if j < 29 then 3 else (-2))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else (-8))) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else (-8)) else (if j < 10 then 2 else (-8))) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then (-2) else 3)) else (if j < 20 then (if j < 19 then 3 else 3) else (if j < 21 then (-2) else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else (-12)) else (if j < 25 then 3 else 3)) else (if j < 28 then (if j < 27 then (-2) else 3) else (if j < 29 then (-2) else 3))))))
        else
          (if i < 25 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then (-8) else 2) else (if j < 6 then (-8) else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then (-8) else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then (-2) else 3)) else (if j < 20 then (if j < 19 then 3 else (-2)) else (if j < 21 then 3 else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else 3) else (if j < 25 then (-12) else (-2))) else (if j < 28 then (if j < 27 then (-2) else (-2)) else (if j < 29 then 3 else 3)))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then (-8) else 2) else (if j < 6 then 2 else (-8)))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then (-8) else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then 3 else (-2))) else (if j < 20 then (if j < 19 then (-2) else 3) else (if j < 21 then 3 else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else 3) else (if j < 25 then (-2) else (-12))) else (if j < 28 then (if j < 27 then (-2) else 3) else (if j < 29 then (-2) else 3)))))))
      else
        (if i < 28 then
          (if i < 27 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then (-8) else 2) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else (-8)) else (if j < 10 then (-8) else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then 3 else 3)) else (if j < 20 then (if j < 19 then 3 else 3) else (if j < 21 then (-2) else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else (-2)) else (if j < 25 then (-2) else (-2))) else (if j < 28 then (if j < 27 then (-12) else 3) else (if j < 29 then 3 else (-2))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else (-8)) else (if j < 6 then (-8) else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else (-8)) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then 3 else (-2))) else (if j < 20 then (if j < 19 then 3 else 3) else (if j < 21 then (-2) else (-2)))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else 3) else (if j < 25 then (-2) else 3)) else (if j < 28 then (if j < 27 then 3 else (-12)) else (if j < 29 then (-2) else (-2)))))))
        else
          (if i < 29 then
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else (-8)) else (if j < 6 then 2 else (-8)))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 2) else (if j < 10 then 2 else (-8))) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then 3 else (if j < 17 then (-2) else 3)) else (if j < 20 then (if j < 19 then (-2) else 3) else (if j < 21 then 3 else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then 3 else (-2)) else (if j < 25 then 3 else (-2))) else (if j < 28 then (if j < 27 then 3 else (-2)) else (if j < 29 then (-12) else (-2))))))
          else
            (if j < 15 then (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 2 else 2)) else (if j < 5 then (if j < 4 then 2 else (-8)) else (if j < 6 then 2 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then (-8) else 2) else (if j < 10 then (-8) else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 2)))) else (if j < 22 then (if j < 18 then (if j < 16 then (-2) else (if j < 17 then 3 else 3)) else (if j < 20 then (if j < 19 then 3 else (-2)) else (if j < 21 then 3 else 3))) else (if j < 26 then (if j < 24 then (if j < 23 then (-2) else 3) else (if j < 25 then 3 else 3)) else (if j < 28 then (if j < 27 then (-2) else (-2)) else (if j < 29 then (-2) else (-12)))))))))))
  else 0


/-- Exact 3-Term Symmetric Polynomial SOS Hoffman Bound on Tutte-Coxeter 30:
    `1080 * (5*A + 15*I - J) = 50*B1^2 + 54*B2^2 + B3^2`, proving `|S| ≤ 15`. -/
theorem tutteCoxeter_hoffman_sos_upper {x : Nat → Int} (hind : IsIndepIndicator 30 tutteCoxeterAdj x) :
    cardNat 30 x ≤ 15 := by
  have h := hoffman_of_checkPolySOS3 (D := 1080) (Nat.succ_pos 1079)
    (rfl : checkPolySOS3 30 1080 5 15 1 50 54 1 tutteCoxeterMask tcB1 tcB2 tcB3 = true) hind
  rw [Nat.one_mul] at h
  exact h

/-- Independent Bipartite 3-Regular Double-Counting Bound on Tutte-Coxeter 30: `|S| ≤ 15`. -/
theorem tutteCoxeter_bipartite_upper {x : Nat → Int} (hind : IsIndepIndicator 30 tutteCoxeterAdj x) :
    cardNat 30 x ≤ 15 :=
  bipartite_of_check (m := 15) (k := 3) (Nat.succ_pos 2)
    (rfl : checkBipartiteReg 15 3 tutteCoxeterMask = true) hind

theorem tutteCoxeter_witness :
    IsIndepIndicator 30 tutteCoxeterAdj (fun i => bitAt tutteCoxeterWitMask i) ∧
    cardNat 30 (fun i => bitAt tutteCoxeterWitMask i) = 15 :=
  indepWitness_of_check (rfl : checkIndepWitness 30 15 tutteCoxeterMask tutteCoxeterWitMask = true)

end HoffmanDelsarte
