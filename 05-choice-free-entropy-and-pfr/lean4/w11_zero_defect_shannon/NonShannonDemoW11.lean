-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák. Licensed under the Apache License, Version 2.0.
import EntropyW10
import FarkasTransferW10
import LimitOrderW11
import DecisionW11
import ShannonCompilerW11
import ZhangYeungW11
import ZhangYeungConcreteW11

namespace NonShannonDemoW11

open EntropyW10 FarkasTransferW10 LimitOrderW11 DecisionW11 ShannonCompilerW11 ZhangYeungW11 ZhangYeungConcreteW11

def ingLaw : Law (Nat × Nat × Nat × Nat) :=
  ⟨[(0, 0, 0, 1), (0, 1, 0, 0), (0, 1, 1, 1), (1, 1, 1, 0)], by decide⟩

def vA (p : Nat × Nat × Nat × Nat) : Nat := p.1
def vB (p : Nat × Nat × Nat × Nat) : Nat := p.2.1
def vC (p : Nat × Nat × Nat × Nat) : Nat := p.2.2.1
def vD (p : Nat × Nat × Nat × Nat) : Nat := p.2.2.2

def ingP : List (Obs (Nat × Nat × Nat × Nat)) :=
  [natObs vA, natObs vB, tripleObs vA vB vC, tripleObs vA vB vD, pairObs vC vD]

def ingN : List (Obs (Nat × Nat × Nat × Nat)) :=
  [pairObs vA vB, pairObs vA vC, pairObs vB vC, pairObs vA vD, pairObs vB vD]

theorem ingleton_fails_zero_defect :
    ¬ LimLe (fun M => sumEnt ingP M ingLaw) (fun M => sumEnt ingN M ingLaw) ingLaw.pts.length :=
  fun h => absurd ((limLe_sums_iff ingP ingN ingLaw).mp h) (by decide)

theorem zhang_yeung_on_ingleton_law :
    LimNonpos (fun M => evalRow zyTarget (entVec ingLaw (Yv vA vB vC vD) 4 M)) ingLaw.pts.length :=
  zhang_yeung_zero_defect ingLaw vA vB vC vD

end NonShannonDemoW11
