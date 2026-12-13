-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

namespace DiscreteMath.Statistical.LeeYangExactZeros

macro "lzNorm" : tactic => `(tactic| (
  (try simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *);
  (all_goals try simp only [← Int.mul_assoc, Int.reduceMul] at *);
  all_goals omega))

def evalHP : List Int → Int → Int → Int × Int
  | [], _, _ => (0, 1)
  | c :: ps, a, b => (c * (evalHP ps a b).2 + a * (evalHP ps a b).1, b * (evalHP ps a b).2)

def V (P : List Int) (a b : Int) : Int := (evalHP P a b).1

theorem evalHP_hom (t a b : Int) : ∀ P : List Int,
    (evalHP P (t*a) (t*b)).2 = t^P.length * (evalHP P a b).2 ∧
    t * (evalHP P (t*a) (t*b)).1 = t^P.length * (evalHP P a b).1
  | [] => by simp [evalHP]
  | c :: ps => by
    obtain ⟨h2, h1⟩ := evalHP_hom t a b ps
    simp only [evalHP, List.length_cons]
    rw [Int.pow_succ]
    generalize (evalHP ps (t*a) (t*b)).2 = W' at *
    generalize (evalHP ps (t*a) (t*b)).1 = V' at *
    generalize (evalHP ps a b).2 = W at *
    generalize (evalHP ps a b).1 = V0 at *
    generalize t^ps.length = T at *
    constructor
    · rw [h2]; lzNorm
    · have e : t * (c * W' + t * a * V') = t * c * W' + t * a * (t * V') := by lzNorm
      rw [e, h1, h2]; lzNorm

theorem evalHP_emod (p a b : Int) : ∀ P : List Int,
    (evalHP P a b).1 % p = (evalHP P (a % p) (b % p)).1 % p ∧
    (evalHP P a b).2 % p = (evalHP P (a % p) (b % p)).2 % p
  | [] => by simp [evalHP]
  | c :: ps => by
    obtain ⟨h1, h2⟩ := evalHP_emod p a b ps
    simp only [evalHP]
    generalize (evalHP ps a b).1 = V0 at *
    generalize (evalHP ps a b).2 = W at *
    generalize (evalHP ps (a % p) (b % p)).1 = V' at *
    generalize (evalHP ps (a % p) (b % p)).2 = W' at *
    constructor
    · rw [Int.add_emod (c * W), Int.mul_emod c W, Int.mul_emod a V0, h1, h2,
        Int.add_emod (c * W'), Int.mul_emod c W', Int.mul_emod (a % p) V', Int.emod_emod]
    · rw [Int.mul_emod b W, h2, Int.mul_emod (b % p) W', Int.emod_emod]

theorem pow_ne_zero' (t : Int) (ht : t ≠ 0) : ∀ k : Nat, t^k ≠ 0
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_ne_zero (pow_ne_zero' t ht k) ht

theorem no_nonzero_zero (P : List Int) (p : Nat) (hp : 2 ≤ p)
    (hcheck : ∀ r s : Fin p, V P (r.val : Int) (s.val : Int) % (p : Int) = 0 → r.val = 0 ∧ s.val = 0) :
    ∀ n : Nat, ∀ r s : Int, r.natAbs + s.natAbs ≤ n → V P r s = 0 → r = 0 ∧ s = 0
  | 0, r, s, hn, _ => ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
  | n + 1, r, s, hn, h => by
    have hpz : (0 : Int) < (p : Int) := by omega
    have hm := (evalHP_emod (p : Int) r s P).1
    have hr0 : 0 ≤ r % (p : Int) := Int.emod_nonneg r (by omega)
    have hr1 : r % (p : Int) < p := Int.emod_lt_of_pos r hpz
    have hs0 : 0 ≤ s % (p : Int) := Int.emod_nonneg s (by omega)
    have hs1 : s % (p : Int) < p := Int.emod_lt_of_pos s hpz
    have hc := hcheck ⟨(r % (p : Int)).toNat, by omega⟩ ⟨(s % (p : Int)).toNat, by omega⟩ (by
      simp only [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hs0]
      unfold V
      rw [← hm]
      unfold V at h
      rw [h]; simp)
    simp only at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hrm : r % (p : Int) = 0 := by omega
    have hsm : s % (p : Int) = 0 := by omega
    have er : r = (p : Int) * (r / (p : Int)) := by have := Int.mul_ediv_add_emod r (p : Int); omega
    have es : s = (p : Int) * (s / (p : Int)) := by have := Int.mul_ediv_add_emod s (p : Int); omega
    generalize r / (p : Int) = r' at er
    generalize s / (p : Int) = s' at es
    have hh := (evalHP_hom (p : Int) r' s' P).2
    rw [← er, ← es] at hh
    unfold V at h
    rw [h, Int.mul_zero] at hh
    have hv : V P r' s' = 0 := by
      rcases Int.mul_eq_zero.mp hh.symm with h0 | h0
      · exact absurd h0 (pow_ne_zero' _ (by omega) _)
      · exact h0
    by_cases hz : r = 0 ∧ s = 0
    · exact hz
    · have har : r.natAbs = p * r'.natAbs := by rw [er, Int.natAbs_mul]; rfl
      have has : s.natAbs = p * s'.natAbs := by rw [es, Int.natAbs_mul]; rfl
      have h2r : 2 * r'.natAbs ≤ r.natAbs := by rw [har]; exact Nat.mul_le_mul_right _ hp
      have h2s : 2 * s'.natAbs ≤ s.natAbs := by rw [has]; exact Nat.mul_le_mul_right _ hp
      have hpos : 0 < r.natAbs + s.natAbs := by
        apply Nat.pos_of_ne_zero
        intro h0
        apply hz
        exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
      obtain ⟨hr', hs'⟩ := no_nonzero_zero P p hp hcheck n r' s' (by omega) hv
      exact ⟨by rw [er, hr']; simp, by rw [es, hs']; simp⟩

theorem chebyshev_unit_circle (a b y : Int) (hy : y*y = 4*b*b - a*a) :
    a*a + y*y = 4*b*b ∧ (a*a - y*y) - 2*a*a + 4*b*b = 0 ∧ 2*a*y - 2*a*y = 0 := by
  refine ⟨by omega, by lzNorm, by lzNorm⟩

def edgeW (u v : Int) (s : Nat) (e : Nat × Nat) : Int :=
  if s.testBit e.1 = s.testBit e.2 then v else u

def cfgW (u v : Int) (s : Nat) : List (Nat × Nat) → Int
  | [] => 1
  | e :: es => edgeW u v s e * cfgW u v s es

def popc (s : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (if s.testBit i then 1 else 0) + popc s i

def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | y :: ys, 0, x => (y + x) :: ys
  | y :: ys, k + 1, x => y :: addAt ys k x

def isingCoeffs (n : Nat) (edges : List (Nat × Nat)) (u v : Int) : List Int :=
  (List.range (2^n)).foldl (fun acc s => addAt acc (popc s n) (cfgW u v s edges)) (List.replicate (n + 1) 0)

def K2Edges : List (Nat × Nat) := [(0, 1)]

theorem K2_coeffs : isingCoeffs 2 K2Edges 1 2 = [2, 2, 2] := by decide

theorem K2_palindromic_reduction (Z d : Int) :
    V [2, 2, 2] Z d = 2 * V [1, 1] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem K2_root_isolation :
    V [1, 1] (-1) 1 = 0 ∧
    -2*1 < (-1:Int) ∧ (-1:Int) < 2*1 := by
  decide

def P3Edges : List (Nat × Nat) := [(0, 1), (1, 2)]

theorem P3_coeffs : isingCoeffs 3 P3Edges 1 2 = [4, 5, 5, 4] := by decide

theorem P3_palindromic_reduction (Z d : Int) :
    V [4, 5, 5, 4] Z d = 1 * (Z + d) * V [1, 4] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem P3_root_isolation :
    V [1, 4] (-1) 4 = 0 ∧
    -2*4 < (-1:Int) ∧ (-1:Int) < 2*4 := by
  decide

def K3Edges : List (Nat × Nat) := [(0, 1), (1, 2), (0, 2)]

theorem K3_coeffs : isingCoeffs 3 K3Edges 1 2 = [8, 6, 6, 8] := by decide

theorem K3_palindromic_reduction (Z d : Int) :
    V [8, 6, 6, 8] Z d = 2 * (Z + d) * V [(-1), 4] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem K3_root_isolation :
    V [(-1), 4] (1) 4 = 0 ∧
    -2*4 < (1:Int) ∧ (1:Int) < 2*4 := by
  decide

def C4Edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0)]

theorem C4_coeffs : isingCoeffs 4 C4Edges 1 2 = [16, 16, 18, 16, 16] := by decide

theorem C4_palindromic_reduction (Z d : Int) :
    V [16, 16, 18, 16, 16] Z d = 2 * V [(-7), 8, 8] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem C4_root_isolation :
    V [(-7), 8, 8] (-1636471) 1048576 * V [(-7), 8, 8] (-1636470) 1048576 < 0 ∧
    V [(-7), 8, 8] (587894) 1048576 * V [(-7), 8, 8] (587895) 1048576 < 0 ∧
    -2097152 < (-1636471:Int) ∧ (-1636470:Int) < 2097152 ∧
    -2097152 < (587894:Int) ∧ (587895:Int) < 2097152 ∧
    (-1636470:Int) < 587894 := by
  decide

theorem C4_no_rational_root (r s : Int) (h : V [(-7), 8, 8] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-7), 8, 8] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

def P4Edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3)]

theorem P4_coeffs : isingCoeffs 4 P4Edges 1 2 = [8, 12, 14, 12, 8] := by decide

theorem P4_palindromic_reduction (Z d : Int) :
    V [8, 12, 14, 12, 8] Z d = 2 * V [(-1), 6, 4] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem P4_root_isolation :
    V [(-1), 6, 4] (-1731606) 1048576 * V [(-1), 6, 4] (-1731605) 1048576 < 0 ∧
    V [(-1), 6, 4] (158741) 1048576 * V [(-1), 6, 4] (158742) 1048576 < 0 ∧
    -2097152 < (-1731606:Int) ∧ (-1731605:Int) < 2097152 ∧
    -2097152 < (158741:Int) ∧ (158742:Int) < 2097152 ∧
    (-1731605:Int) < 158741 := by
  decide

theorem P4_no_rational_root (r s : Int) (h : V [(-1), 6, 4] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-1), 6, 4] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

def K4Edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem K4_coeffs : isingCoeffs 4 K4Edges 1 2 = [64, 32, 24, 32, 64] := by decide

theorem K4_palindromic_reduction (Z d : Int) :
    V [64, 32, 24, 32, 64] Z d = 8 * V [(-13), 4, 8] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem K4_root_isolation :
    V [(-13), 4, 8] (-1624285) 1048576 * V [(-13), 4, 8] (-1624284) 1048576 < 0 ∧
    V [(-13), 4, 8] (1099996) 1048576 * V [(-13), 4, 8] (1099997) 1048576 < 0 ∧
    -2097152 < (-1624285:Int) ∧ (-1624284:Int) < 2097152 ∧
    -2097152 < (1099996:Int) ∧ (1099997:Int) < 2097152 ∧
    (-1624284:Int) < 1099996 := by
  decide

theorem K4_no_rational_root (r s : Int) (h : V [(-13), 4, 8] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-13), 4, 8] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

def K5Edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

theorem K5_coeffs : isingCoeffs 5 K5Edges 1 2 = [1024, 320, 160, 160, 320, 1024] := by decide

theorem K5_palindromic_reduction (Z d : Int) :
    V [1024, 320, 160, 160, 320, 1024] Z d = 32 * (Z + d) * V [(-37), (-22), 32] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem K5_root_isolation :
    V [(-37), (-22), 32] (-823289) 1048576 * V [(-37), (-22), 32] (-823288) 1048576 < 0 ∧
    V [(-37), (-22), 32] (1544184) 1048576 * V [(-37), (-22), 32] (1544185) 1048576 < 0 ∧
    -2097152 < (-823289:Int) ∧ (-823288:Int) < 2097152 ∧
    -2097152 < (1544184:Int) ∧ (1544185:Int) < 2097152 ∧
    (-823288:Int) < 1544184 := by
  decide

theorem K5_no_rational_root (r s : Int) (h : V [(-37), (-22), 32] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-37), (-22), 32] 7 (by decide) (by decide) _ r s (Nat.le_refl _) h

def C6Edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

theorem C6_coeffs : isingCoeffs 6 C6Edges 1 2 = [64, 96, 132, 146, 132, 96, 64] := by decide

theorem C6_palindromic_reduction (Z d : Int) :
    V [64, 96, 132, 146, 132, 96, 64] Z d = 2 * V [(-23), (-30), 48, 32] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem C6_root_isolation :
    V [(-23), (-30), 48, 32] (-1886429) 1048576 * V [(-23), (-30), 48, 32] (-1886428) 1048576 < 0 ∧
    V [(-23), (-30), 48, 32] (837852) 1048576 * V [(-23), (-30), 48, 32] (837853) 1048576 < 0 ∧
    V [(-23), (-30), 48, 32] (-1) 2 = 0 ∧
    -2097152 < (-1886429:Int) ∧ (-1886428:Int) < 2097152 ∧
    -2097152 < (837852:Int) ∧ (837853:Int) < 2097152 ∧
    -2*2 < (-1:Int) ∧ (-1:Int) < 2*2 ∧
    (-1886428:Int) < 837852 ∧
    (-1886428:Int) * 2 < -1 * 1048576 ∧
    (-1:Int) * 1048576 < 837852 * 2 := by
  decide

theorem C6_factor (a b : Int) : V [(-23), (-30), 48, 32] a b = (2*a + b) * V [(-23), 16, 16] a b := by
  simp only [V, evalHP]
  lzNorm

theorem C6_quadratic_no_rational_root (r s : Int) (h : V [(-23), 16, 16] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-23), 16, 16] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

def K33Edges : List (Nat × Nat) := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

theorem K33_coeffs : isingCoeffs 6 K33Edges 1 2 = [512, 384, 336, 290, 336, 384, 512] := by decide

theorem K33_palindromic_reduction (Z d : Int) :
    V [512, 384, 336, 290, 336, 384, 512] Z d = 2 * V [(-239), (-600), 192, 256] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem K33_root_isolation :
    V [(-239), (-600), 192, 256] (-1860555) 1048576 * V [(-239), (-600), 192, 256] (-1860554) 1048576 < 0 ∧
    V [(-239), (-600), 192, 256] (-394041) 1048576 * V [(-239), (-600), 192, 256] (-394040) 1048576 < 0 ∧
    V [(-239), (-600), 192, 256] (1468163) 1048576 * V [(-239), (-600), 192, 256] (1468164) 1048576 < 0 ∧
    -2097152 < (-1860555:Int) ∧ (-1860554:Int) < 2097152 ∧
    -2097152 < (-394041:Int) ∧ (-394040:Int) < 2097152 ∧
    -2097152 < (1468163:Int) ∧ (1468164:Int) < 2097152 ∧
    (-1860554:Int) < -394041 ∧
    (-394040:Int) < 1468163 := by
  decide

theorem K33_no_rational_root (r s : Int) (h : V [(-239), (-600), 192, 256] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-239), (-600), 192, 256] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

def P6Edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]

theorem P6_coeffs : isingCoeffs 6 P6Edges 1 2 = [32, 64, 94, 106, 94, 64, 32] := by decide

theorem P6_palindromic_reduction (Z d : Int) :
    V [32, 64, 94, 106, 94, 64, 32] Z d = 2 * V [(-11), (-1), 32, 16] (Z*Z + d*d) (Z*d) := by
  simp only [V, evalHP]
  lzNorm

theorem P6_root_isolation :
    V [(-11), (-1), 32, 16] (-1917391) 1048576 * V [(-11), (-1), 32, 16] (-1917390) 1048576 < 0 ∧
    V [(-11), (-1), 32, 16] (-739088) 1048576 * V [(-11), (-1), 32, 16] (-739087) 1048576 < 0 ∧
    V [(-11), (-1), 32, 16] (559326) 1048576 * V [(-11), (-1), 32, 16] (559327) 1048576 < 0 ∧
    -2097152 < (-1917391:Int) ∧ (-1917390:Int) < 2097152 ∧
    -2097152 < (-739088:Int) ∧ (-739087:Int) < 2097152 ∧
    -2097152 < (559326:Int) ∧ (559327:Int) < 2097152 ∧
    (-1917390:Int) < -739088 ∧
    (-739087:Int) < 559326 := by
  decide

theorem P6_no_rational_root (r s : Int) (h : V [(-11), (-1), 32, 16] r s = 0) : r = 0 ∧ s = 0 :=
  no_nonzero_zero [(-11), (-1), 32, 16] 5 (by decide) (by decide) _ r s (Nat.le_refl _) h

end DiscreteMath.Statistical.LeeYangExactZeros
