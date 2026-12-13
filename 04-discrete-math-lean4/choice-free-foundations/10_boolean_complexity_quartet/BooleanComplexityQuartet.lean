-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import BooleanComplexityQuartet.Basic
import BooleanComplexityQuartet.FourierWalsh
import BooleanComplexityQuartet.ComplexityMeasures
import BooleanComplexityQuartet.NisanSzegedy
import BooleanComplexityQuartet.RubinsteinTightness
import BooleanComplexityQuartet.FKNStability

namespace BooleanComplexityQuartet

/-- Grand Bridge Summary Theorem (ALL `n : Nat`, ALL Boolean `f : {0, 1}^n → {±1}`):
    Unifies Fourier-Walsh Parseval, Discrete Poincaré, Average-Sensitivity = Total-Influence ≤ Degree,
    the Sensitivity–Block-Sensitivity–Certificate Chain, the Nisan–Szegedy Quadratic Bound
    `bs(f) ≤ 6 · deg(f)²`, and the Universal Quantitative FKN Stability Bound. -/
theorem universal_boolean_complexity_quartet_grand_bridge {n : Nat} {f : BoolVec n → Int}
    (hf : IsBooleanPM f) :
    sumCube (fun S => walsh f S * walsh f S) = (4 ^ n : Nat) ∧
    varScaled f ≤ totalInfScaled f ∧
    (2 ^ n : Nat) * sumCube (fun x => (sensAt f x : Int)) = totalInfScaled f ∧
    totalInfScaled f ≤ (fourierDeg f : Int) * varScaled f ∧
    maxSens f ≤ blockSens f ∧
    blockSens f ≤ certComplexity f ∧
    blockSens f ≤ 6 * (fourierDeg f) * (fourierDeg f) ∧
    ((maxDegLe1Abs f : Int) * (maxDegLe1Abs f : Int)) + 164 * highWeightEnergy f ≥ (4 ^ n : Nat) :=
  ⟨parseval_boolean hf,
   poincare_inequality f,
   avg_sensitivity_eq_total_influence hf,
   total_influence_le_deg_var (hasDegLe_fourierDeg f),
   maxSens_le_blockSens f,
   blockSens_le_certComplexity f,
   nisan_szegedy_bs_le_six_deg_sq hf,
   fkn_quantitative_stability hf⟩

end BooleanComplexityQuartet
