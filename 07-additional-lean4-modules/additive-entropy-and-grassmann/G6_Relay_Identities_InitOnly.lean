import Init

namespace G6RelayIdentities

/- Standalone Init-only Lean 4.34.1 core (no Mathlib, no Classical.choice, no sorry).
   Cleared-denominator exact integer proofs of:
   1. Theorem B / Theorem R-Out 5-line corner polynomial:
      40*s^2 - 47*s*d + 14*d^2 > 0 for all d != 0 (i.e. 2*s*(1-s)/(2-s) < 7/20).
   2. Exact sqrt-AMGM corner identity:
      (2 - (e + b))^2 - 4*(1 - e)*(1 - b) = (e - b)^2 >= 0.
   3. Exact u + F = (u + b) * alpha identity (cleared denominators):
      u * (u + (1 - h) * b) + u * h * b = u * (u + b).
   4. Universal vertex budget identity (cleared denominators):
      (q - U - B) + U + F = q + F - B  (hence U + F <= q + F - B when U + B <= q).
   5. Universal KKT identity A_{ij} = (h/(1-h)) * beta_e^2 (cleared denominators):
      (1 - h) * (h * (1 - h) * b^2) = h * ((1 - h) * b)^2.
   6. Exact 3-vertex monotone cut-variance identity (for q0 + q1 + q2 = S, d01, d12 >= 0):
      q0*q1*d01^2 + q1*q2*d12^2 + q0*q2*(d01 + d12)^2
      = q0*(q1 + q2)*d01^2 + q2*(q0 + q1)*d12^2 + 2*q0*q2*d01*d12.
-/

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hu := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hu
    exact hu

/-- Exact 5-line singular-corner polynomial for Theorem B (< 14/25) & Theorem R-Out (< 59/100):
    160 * (40*s^2 - 47*s*d + 14*d^2) = (80*s - 47*d)^2 + 31*d^2. -/
theorem corner_poly_identity (s d : Int) :
    160 * (40 * (s * s) - 47 * (s * d) + 14 * (d * d)) =
      (80 * s - 47 * d) * (80 * s - 47 * d) + 31 * (d * d) := by
  have h1 : 160 * (40 * (s * s)) = 6400 * (s * s) := by rw [← Int.mul_assoc]; rfl
  have h2 : 160 * (47 * (s * d)) = 7520 * (s * d) := by rw [← Int.mul_assoc]; rfl
  have h3 : 160 * (14 * (d * d)) = 2240 * (d * d) := by rw [← Int.mul_assoc]; rfl
  have h4 : (80 * s) * (80 * s) = 6400 * (s * s) := by
    calc (80 * s) * (80 * s) = (80 * 80) * (s * s) := by ac_rfl
    _ = 6400 * (s * s) := rfl
  have h5 : (80 * s) * (47 * d) = 3760 * (s * d) := by
    calc (80 * s) * (47 * d) = (80 * 47) * (s * d) := by ac_rfl
    _ = 3760 * (s * d) := rfl
  have h6 : (47 * d) * (80 * s) = 3760 * (s * d) := by
    calc (47 * d) * (80 * s) = (47 * 80) * (s * d) := by ac_rfl
    _ = 3760 * (s * d) := rfl
  have h7 : (47 * d) * (47 * d) = 2209 * (d * d) := by
    calc (47 * d) * (47 * d) = (47 * 47) * (d * d) := by ac_rfl
    _ = 2209 * (d * d) := rfl
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add,
             h1, h2, h3, h4, h5, h6, h7]
  omega

theorem corner_poly_strict_pos (s d : Int) (hd : d ≠ 0) :
    0 < 40 * (s * s) - 47 * (s * d) + 14 * (d * d) := by
  have h1 := corner_poly_identity s d
  have hsq1 := square_nonneg (80 * s - 47 * d)
  have hsq2 : 0 < d * d := by
    rcases Int.lt_trichotomy 0 d with hp | heq | hn
    · exact Int.mul_pos hp hp
    · exact absurd heq.symm hd
    · have hp : 0 < -d := by omega
      have hu := Int.mul_pos hp hp
      rw [Int.neg_mul_neg] at hu
      exact hu
  omega

/-- Exact algebraic square-root AM-GM identity (cleared denominator 4):
    (2*D - (e + b))^2 - 4*(D - e)*(D - b) = (e - b)^2 >= 0. -/
theorem sqrt_amgm_gap (D e b : Int) :
    (2 * D - (e + b)) * (2 * D - (e + b)) - 4 * ((D - e) * (D - b)) =
      (e - b) * (e - b) := by
  have h1 : (2 * D) * (2 * D) = 4 * (D * D) := by
    calc (2 * D) * (2 * D) = (2 * 2) * (D * D) := by ac_rfl
    _ = 4 * (D * D) := rfl
  have h2 : (2 * D) * e = 2 * (D * e) := Int.mul_assoc 2 D e
  have h3 : (2 * D) * b = 2 * (D * b) := Int.mul_assoc 2 D b
  have h4 : e * (2 * D) = 2 * (D * e) := by ac_rfl
  have h5 : b * (2 * D) = 2 * (D * b) := by ac_rfl
  have h6 : e * D = D * e := Int.mul_comm e D
  have h7 : b * e = e * b := Int.mul_comm b e
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
             h1, h2, h3, h4, h5, h6, h7]
  omega

/-- Exact identity u + F = (u + b)*alpha after clearing D = u + (1 - h)*b:
    u*(u + (D_h - h)*b) + u*h*b = u*(u + D_h*b). -/
theorem u_plus_F_cleared (u b h Dh : Int) :
    u * (u + (Dh - h) * b) + u * (h * b) = u * (u + Dh * b) := by
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm]
  omega

/-- Universal vertex budget identity: when U + B <= q, U + F <= q + F - B. -/
theorem universal_vertex_budget (q U B F : Int) (h : U + B ≤ q) :
    U + F ≤ q + F - B := by
  omega

/-- Universal KKT identity A_{ij} = (h/(1-h)) * beta_e^2 (cleared denominator D^2*(1-h)):
    (Dh - h) * (h * (Dh - h) * (b * b)) = h * (((Dh - h) * b) * ((Dh - h) * b)). -/
theorem universal_kkt_A_beta (h Dh b : Int) :
    (Dh - h) * (h * ((Dh - h) * (b * b))) =
      h * (((Dh - h) * b) * ((Dh - h) * b)) := by
  ac_rfl

/-- Exact 3-vertex monotone cut-variance identity:
    q0*q1*d01^2 + q1*q2*d12^2 + q0*q2*(d01 + d12)^2
    = q0*(q1 + q2)*d01^2 + q2*(q0 + q1)*d12^2 + 2*q0*q2*d01*d12. -/
theorem monotone_cut_variance_3v (q0 q1 q2 d01 d12 : Int) :
    q0 * q1 * (d01 * d01) + q1 * q2 * (d12 * d12) +
      q0 * q2 * ((d01 + d12) * (d01 + d12)) =
    q0 * (q1 + q2) * (d01 * d01) + q2 * (q0 + q1) * (d12 * d12) +
      2 * (q0 * q2 * d01 * d12) := by
  have h1 : q2 * q0 = q0 * q2 := Int.mul_comm q2 q0
  have h2 : q2 * q1 = q1 * q2 := Int.mul_comm q2 q1
  have h3 : q0 * q2 * (d01 * d12) = q0 * q2 * d01 * d12 := by ac_rfl
  have h4 : q0 * q2 * (d12 * d01) = q0 * q2 * d01 * d12 := by ac_rfl
  simp only [Int.mul_add, Int.add_mul, h1, h2, h3, h4]
  omega

theorem monotone_cut_variance_3v_ge (q0 q1 q2 d01 d12 : Int)
    (hq0 : 0 ≤ q0) (hq2 : 0 ≤ q2) (hd01 : 0 ≤ d01) (hd12 : 0 ≤ d12) :
    q0 * (q1 + q2) * (d01 * d01) + q2 * (q0 + q1) * (d12 * d12) ≤
      q0 * q1 * (d01 * d01) + q1 * q2 * (d12 * d12) +
        q0 * q2 * ((d01 + d12) * (d01 + d12)) := by
  have heq := monotone_cut_variance_3v q0 q1 q2 d01 d12
  have hcross : 0 ≤ q0 * q2 * d01 * d12 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hq0 hq2) hd01) hd12
  omega

#print axioms corner_poly_identity
#print axioms corner_poly_strict_pos
#print axioms sqrt_amgm_gap
#print axioms u_plus_F_cleared
#print axioms universal_vertex_budget
#print axioms universal_kkt_A_beta
#print axioms monotone_cut_variance_3v
#print axioms monotone_cut_variance_3v_ge


#print axioms square_nonneg

end G6RelayIdentities
