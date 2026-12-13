/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák

  ExtremalQuasirandom/QuasirandomCGW.lean
  THEOREM 3 — Universal Exact-Rational Chung–Graham–Wilson (CGW) Quasirandomness Equivalence:
  - Exact rational codegree & degree variance identity (`codegree_variance_exact`)
  - P_2 (C_4 count) => P_3 (codegree & degree variance): `cgw_c4_to_codegree`, `cgw_c4_to_degree_variance`
  - Exact centered fourth-moment trace expansion (`cgw_trace_B4_exact`)
  - Eigenvalue-free Schatten-4 to bilinear discrepancy (`cgw_trace_B4_to_discrepancy`)
  - P_2 => P_4^{bip} & P_4 (`cgw_c4_to_bipartite_discrepancy`, `cgw_c4_to_discrepancy`)
  - P_4^{bip} => P_2 & P_4 => P_2 (`cgw_bipartite_discrepancy_to_c4`, `cgw_discrepancy_to_c4`)
  Zero reals, zero eigenvalues, zero Classical.choice, Init-only Lean 4.
-/

import ExtremalQuasirandom.Basic
import ExtremalQuasirandom.RatQ

namespace ExtremalQuasirandom

/-! ### 1. Exact `Q` Algebra, Congruence, Absolute Value, and Fixed-Denominator Bridge -/

theorem q_le_of_eq_left {a b c : Q} (hab : Q.Eq a b) (hbc : Q.Le b c) : Q.Le a c :=
  Q.le_trans (Q.le_of_eq hab) hbc

theorem q_le_of_eq_right {a b c : Q} (hab : Q.Le a b) (hbc : Q.Eq b c) : Q.Le a c :=
  Q.le_trans hab (Q.le_of_eq hbc)

theorem q_neg_neg (a : Q) : Q.Eq (Q.neg (Q.neg a)) a := by
  unfold Q.Eq Q.neg
  rw [Int.neg_neg]

theorem q_sub_eq_add_neg (a b : Q) : Q.sub a b = Q.add a (Q.neg b) := rfl

theorem q_neg_le_neg {a b : Q} (h : Q.Le a b) : Q.Le (Q.neg b) (Q.neg a) := by
  unfold Q.Le Q.neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem q_add_neg_self (a : Q) : Q.Eq (Q.add a (Q.neg a)) Q.zero := by
  unfold Q.Eq Q.add Q.neg Q.zero Q.ofInt
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  omega

theorem q_sub_self (a : Q) : Q.Eq (Q.sub a a) Q.zero := q_add_neg_self a

theorem q_neg_add (a b : Q) : Q.Eq (Q.neg (Q.add a b)) (Q.add (Q.neg a) (Q.neg b)) := by
  unfold Q.Eq Q.neg Q.add
  simp only [Int.natCast_mul]
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem q_neg_sub (a b : Q) : Q.Eq (Q.neg (Q.sub a b)) (Q.sub b a) := by
  refine Q.eq_trans (q_neg_add a (Q.neg b)) ?_
  exact Q.eq_trans (Q.add_congr (Q.eq_refl _) (q_neg_neg b)) (Q.add_comm (Q.neg a) b)

theorem q_sub_le_sub_right {a b c : Q} (hab : Q.Le a b) : Q.Le (Q.sub a c) (Q.sub b c) :=
  Q.add_le_add hab (Q.le_refl (Q.neg c))

theorem q_add_right_le_of_le_sub {a b c : Q} (h : Q.Le a (Q.sub b c)) : Q.Le (Q.add a c) b := by
  have h1 : Q.Le (Q.add a c) (Q.add (Q.add b (Q.neg c)) c) := Q.add_le_add h (Q.le_refl c)
  have h2 : Q.Eq (Q.add (Q.add b (Q.neg c)) c) b := by
    refine Q.eq_trans (Q.add_assoc b (Q.neg c) c) ?_
    refine Q.eq_trans (Q.add_congr (Q.eq_refl b) (Q.eq_trans (Q.add_comm (Q.neg c) c) (q_add_neg_self c))) ?_
    exact Q.add_zero b
  exact q_le_of_eq_right h1 h2

theorem q_sub_le_of_le_add {a b c : Q} (h : Q.Le a (Q.add b c)) : Q.Le (Q.sub a b) c := by
  have h1 : Q.Le (Q.add a (Q.neg b)) (Q.add (Q.add b c) (Q.neg b)) := Q.add_le_add h (Q.le_refl (Q.neg b))
  have h2 : Q.Eq (Q.add (Q.add b c) (Q.neg b)) c := by
    refine Q.eq_trans (Q.add_congr (Q.add_comm b c) (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.add_assoc c b (Q.neg b)) ?_
    exact Q.eq_trans (Q.add_congr (Q.eq_refl c) (q_add_neg_self b)) (Q.add_zero c)
  exact q_le_of_eq_right h1 h2

theorem q_mul_zero (a : Q) : Q.Eq (Q.mul a Q.zero) Q.zero := by
  unfold Q.Eq Q.mul Q.zero Q.ofInt; simp

theorem q_zero_mul (a : Q) : Q.Eq (Q.mul Q.zero a) Q.zero := by
  unfold Q.Eq Q.mul Q.zero Q.ofInt; simp

theorem q_mul_neg (a b : Q) : Q.Eq (Q.mul a (Q.neg b)) (Q.neg (Q.mul a b)) := by
  unfold Q.Eq Q.mul Q.neg
  rw [Int.mul_neg, Int.neg_mul]

theorem q_neg_mul (a b : Q) : Q.Eq (Q.mul (Q.neg a) b) (Q.neg (Q.mul a b)) := by
  unfold Q.Eq Q.mul Q.neg
  rw [Int.neg_mul, Int.neg_mul]

theorem q_add_mul (a b c : Q) : Q.Eq (Q.mul (Q.add a b) c) (Q.add (Q.mul a c) (Q.mul b c)) := by
  refine Q.eq_trans (Q.mul_comm (Q.add a b) c) ?_
  refine Q.eq_trans (Q.mul_add c a b) ?_
  exact Q.add_congr (Q.mul_comm c a) (Q.mul_comm c b)

theorem q_mul_sub (a b c : Q) : Q.Eq (Q.mul a (Q.sub b c)) (Q.sub (Q.mul a b) (Q.mul a c)) := by
  refine Q.eq_trans (Q.mul_add a b (Q.neg c)) ?_
  exact Q.add_congr (Q.eq_refl _) (q_mul_neg a c)

theorem q_sub_mul (a b c : Q) : Q.Eq (Q.mul (Q.sub a b) c) (Q.sub (Q.mul a c) (Q.mul b c)) := by
  refine Q.eq_trans (q_add_mul a (Q.neg b) c) ?_
  exact Q.add_congr (Q.eq_refl _) (q_neg_mul b c)

theorem q_ofNat_nonneg (k : Nat) : Q.Le Q.zero (Q.ofNat k) := by
  rw [Q.le_iff_nonneg]; exact Int.natCast_nonneg k

theorem q_sq_nonneg (a : Q) : Q.Le Q.zero (Q.mul a a) := by
  rw [Q.le_iff_nonneg]
  exact int_sq_nonneg a.num

theorem q_pow_nonneg {a : Q} (ha : Q.Le Q.zero a) (k : Nat) : Q.Le Q.zero (Q.pow a k) := by
  induction k with
  | zero => exact q_ofNat_nonneg 1
  | succ k ih =>
    simp only [Q.pow]
    exact q_le_of_eq_left (Q.eq_symm (q_mul_zero (Q.pow a k))) (Q.mul_le_mul_of_nonneg_left ih ha)

theorem q_pow_two_nonneg (a : Q) : Q.Le Q.zero (Q.pow a 2) := by
  have h : Q.Eq (Q.pow a 2) (Q.mul a a) := by
    simp only [Q.pow]
    exact Q.mul_congr (Q.one_mul a) (Q.eq_refl a)
  exact q_le_of_eq_right (q_sq_nonneg a) (Q.eq_symm h)

theorem q_pow_two_eq_mul (a : Q) : Q.Eq (Q.pow a 2) (Q.mul a a) := by
  simp only [Q.pow]
  exact Q.mul_congr (Q.one_mul a) (Q.eq_refl a)

theorem q_pow_four_eq_sq_sq (a : Q) : Q.Eq (Q.pow a 4) (Q.mul (Q.mul a a) (Q.mul a a)) := by
  have h1 : Q.Eq (Q.pow a 4) (Q.mul (Q.pow a 2) (Q.pow a 2)) := Q.pow_add_exp a 2 2
  exact Q.eq_trans h1 (Q.mul_congr (q_pow_two_eq_mul a) (q_pow_two_eq_mul a))

theorem q_mul_nonneg {a b : Q} (ha : Q.Le Q.zero a) (hb : Q.Le Q.zero b) : Q.Le Q.zero (Q.mul a b) :=
  q_le_of_eq_left (Q.eq_symm (q_mul_zero a)) (Q.mul_le_mul_of_nonneg_left ha hb)

theorem q_add_nonneg {a b : Q} (ha : Q.Le Q.zero a) (hb : Q.Le Q.zero b) : Q.Le Q.zero (Q.add a b) :=
  q_le_of_eq_left (Q.eq_symm (Q.zero_add Q.zero)) (Q.add_le_add ha hb)

theorem q_sumFinQ_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, Q.Le Q.zero (f i)) :
    Q.Le Q.zero (Q.sumFinQ n f) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ n ih =>
    simp only [Q.sumFinQ]
    exact q_add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem q_sumFinQ_neg (n : Nat) (f : Fin n → Q) :
    Q.Eq (Q.sumFinQ n (fun i => Q.neg (f i))) (Q.neg (Q.sumFinQ n f)) := by
  induction n with
  | zero => unfold Q.sumFinQ Q.Eq Q.neg Q.zero Q.ofInt; simp
  | succ n ih =>
    simp only [Q.sumFinQ]
    exact Q.eq_trans (Q.add_congr (ih (fun i => f i.castSucc)) (Q.eq_refl _))
      (Q.eq_symm (q_neg_add _ _))

theorem q_sumFinQ_sub (n : Nat) (f g : Fin n → Q) :
    Q.Eq (Q.sumFinQ n (fun i => Q.sub (f i) (g i))) (Q.sub (Q.sumFinQ n f) (Q.sumFinQ n g)) := by
  refine Q.eq_trans (Q.sumFinQ_add n f (fun i => Q.neg (g i))) ?_
  exact Q.add_congr (Q.eq_refl _) (q_sumFinQ_neg n g)

theorem q_sumFinQ_mul_right (n : Nat) (c : Q) (f : Fin n → Q) :
    Q.Eq (Q.sumFinQ n (fun i => Q.mul (f i) c)) (Q.mul (Q.sumFinQ n f) c) := by
  refine Q.eq_trans (Q.sumFinQ_congr (fun i => Q.mul_comm (f i) c)) ?_
  exact Q.eq_trans (Q.sumFinQ_mul_left n c f) (Q.mul_comm c _)

theorem q_sumFinQ_comm (m n : Nat) (f : Fin m → Fin n → Q) :
    Q.Eq (Q.sumFinQ m (fun i => Q.sumFinQ n (fun j => f i j)))
         (Q.sumFinQ n (fun j => Q.sumFinQ m (fun i => f i j))) := by
  induction m with
  | zero =>
    simp only [Q.sumFinQ]
    refine Q.eq_symm ?_
    exact Q.eq_trans (Q.sumFinQ_const n Q.zero) (q_mul_zero _)
  | succ m ih =>
    simp only [Q.sumFinQ]
    refine Q.eq_trans (Q.add_congr (ih (fun i j => f i.castSucc j)) (Q.eq_refl _)) ?_
    exact Q.eq_symm (Q.sumFinQ_add n (fun j => Q.sumFinQ m (fun i => f i.castSucc j)) (fun j => f (Fin.last m) j))

theorem q_abs_nonneg (a : Q) : Q.Le Q.zero (Q.abs a) := by
  unfold Q.abs
  rw [Q.le_iff_nonneg]
  by_cases h : 0 ≤ a.num
  · simp [h]
  · simp only [h, ite_false, Q.neg]; omega

theorem q_abs_eq_self {a : Q} (h : Q.Le Q.zero a) : Q.Eq (Q.abs a) a := by
  rw [Q.le_iff_nonneg] at h
  unfold Q.abs
  simp only [h, ite_true]
  exact Q.eq_refl a

theorem q_abs_eq_neg {a : Q} (h : Q.Le a Q.zero) : Q.Eq (Q.abs a) (Q.neg a) := by
  unfold Q.Le Q.zero Q.ofInt at h
  dsimp only at h
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul] at h
  unfold Q.abs
  by_cases h0 : 0 ≤ a.num
  · have ha0 : a.num = 0 := by omega
    unfold Q.Eq Q.neg; dsimp only; simp [ha0]
  · simp only [h0, ite_false]
    exact Q.eq_refl _

theorem q_le_abs (a : Q) : Q.Le a (Q.abs a) := by
  unfold Q.abs
  by_cases h : 0 ≤ a.num
  · simp only [h, ite_true]; exact Q.le_refl a
  · simp only [h, ite_false]
    unfold Q.Le Q.neg; dsimp only
    have hd : (0 : Int) < (a.den : Int) := a.den_pos_int
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)

theorem q_neg_le_abs (a : Q) : Q.Le (Q.neg a) (Q.abs a) := by
  unfold Q.abs
  by_cases h : 0 ≤ a.num
  · simp only [h, ite_true]
    unfold Q.Le Q.neg; dsimp only
    have hd : (0 : Int) < (a.den : Int) := a.den_pos_int
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
  · simp only [h, ite_false]; exact Q.le_refl _

theorem q_abs_le_iff {x y : Q} : Q.Le (Q.abs x) y ↔ Q.Le (Q.neg y) x ∧ Q.Le x y := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (q_le_abs x) h⟩
    have h1 : Q.Le (Q.neg x) y := Q.le_trans (q_neg_le_abs x) h
    have h2 : Q.Le (Q.neg y) (Q.neg (Q.neg x)) := q_neg_le_neg h1
    exact q_le_of_eq_right h2 (q_neg_neg x)
  · rintro ⟨h1, h2⟩
    unfold Q.abs
    by_cases h : 0 ≤ x.num
    · simp only [h, ite_true]; exact h2
    · simp only [h, ite_false]
      have h3 : Q.Le (Q.neg x) (Q.neg (Q.neg y)) := q_neg_le_neg h1
      exact q_le_of_eq_right h3 (q_neg_neg y)

theorem q_abs_congr {a b : Q} (h : Q.Eq a b) : Q.Eq (Q.abs a) (Q.abs b) := by
  have h1 : Q.Le (Q.abs a) (Q.abs b) :=
    q_abs_le_iff.mpr ⟨q_le_of_eq_right (q_le_of_eq_left (Q.neg_congr (Q.eq_refl _)) (q_neg_le_neg (q_neg_le_abs b))) (Q.eq_trans (q_neg_neg b) (Q.eq_symm h)),
                      q_le_of_eq_left h (q_le_abs b)⟩
  have h2 : Q.Le (Q.abs b) (Q.abs a) :=
    q_abs_le_iff.mpr ⟨q_le_of_eq_right (q_neg_le_neg (q_neg_le_abs a)) (Q.eq_trans (q_neg_neg a) h),
                      q_le_of_eq_left (Q.eq_symm h) (q_le_abs a)⟩
  unfold Q.Le at h1 h2; unfold Q.Eq; omega

theorem q_abs_add_le (a b : Q) : Q.Le (Q.abs (Q.add a b)) (Q.add (Q.abs a) (Q.abs b)) := by
  rw [q_abs_le_iff]
  refine ⟨?_, Q.add_le_add (q_le_abs a) (q_le_abs b)⟩
  have ha : Q.Le (Q.neg (Q.abs a)) a :=
    q_le_of_eq_right (q_neg_le_neg (q_neg_le_abs a)) (q_neg_neg a)
  have hb : Q.Le (Q.neg (Q.abs b)) b :=
    q_le_of_eq_right (q_neg_le_neg (q_neg_le_abs b)) (q_neg_neg b)
  exact q_le_of_eq_left (q_neg_add (Q.abs a) (Q.abs b)) (Q.add_le_add ha hb)

theorem q_abs_sub_le (a b : Q) : Q.Le (Q.abs (Q.sub a b)) (Q.add (Q.abs a) (Q.abs b)) := by
  have hab : Q.Eq (Q.abs (Q.neg b)) (Q.abs b) := by
    have h1 : Q.Le (Q.abs (Q.neg b)) (Q.abs b) :=
      q_abs_le_iff.mpr ⟨q_neg_le_neg (q_le_abs b), q_neg_le_abs b⟩
    have h2 : Q.Le (Q.abs b) (Q.abs (Q.neg b)) :=
      q_abs_le_iff.mpr ⟨q_le_of_eq_right (q_neg_le_neg (q_le_abs (Q.neg b))) (q_neg_neg b),
                        q_le_of_eq_left (Q.eq_symm (q_neg_neg b)) (q_neg_le_abs (Q.neg b))⟩
    unfold Q.Le at h1 h2; unfold Q.Eq; omega
  exact q_le_of_eq_right (q_abs_add_le a (Q.neg b)) (Q.add_congr (Q.eq_refl _) hab)

theorem q_abs_mul_nonneg_left {c : Q} (hc : Q.Le Q.zero c) (a : Q) :
    Q.Eq (Q.abs (Q.mul c a)) (Q.mul c (Q.abs a)) := by
  rw [Q.le_iff_nonneg] at hc
  unfold Q.abs
  by_cases ha : 0 ≤ a.num
  · have hca : 0 ≤ (Q.mul c a).num := Int.mul_nonneg hc ha
    simp only [ha, hca, ite_true]
    exact Q.eq_refl _
  · by_cases hc0 : c.num = 0
    · have hca : (Q.mul c a).num = 0 := by unfold Q.mul; rw [hc0]; simp
      have hge : 0 ≤ (Q.mul c a).num := by omega
      simp only [ha, hge, ite_true, ite_false]
      unfold Q.Eq Q.mul Q.neg; rw [hc0]; simp
    · have hca_neg : ¬ (0 ≤ (Q.mul c a).num) := by
        unfold Q.mul; dsimp only
        have hpos : 0 < c.num := by omega
        have hneg : 0 < -a.num := by omega
        have hp : 0 < c.num * (-a.num) := Int.mul_pos hpos hneg
        rw [Int.mul_neg] at hp; omega
      simp only [ha, hca_neg, ite_false]
      exact Q.eq_symm (q_mul_neg c a)

theorem q_abs_mul_nonneg_right (a : Q) {c : Q} (hc : Q.Le Q.zero c) :
    Q.Eq (Q.abs (Q.mul a c)) (Q.mul (Q.abs a) c) := by
  refine Q.eq_trans (q_abs_congr (Q.mul_comm a c)) ?_
  exact Q.eq_trans (q_abs_mul_nonneg_left hc a) (Q.mul_comm c (Q.abs a))

theorem q_abs_sumFinQ_le (n : Nat) (f : Fin n → Q) :
    Q.Le (Q.abs (Q.sumFinQ n f)) (Q.sumFinQ n (fun i => Q.abs (f i))) := by
  induction n with
  | zero =>
    simp only [Q.sumFinQ]
    exact Q.le_of_eq (q_abs_eq_self (Q.le_refl Q.zero))
  | succ n ih =>
    simp only [Q.sumFinQ]
    exact Q.le_trans (q_abs_add_le _ _) (Q.add_le_add (ih (fun i => f i.castSucc)) (Q.le_refl _))

/-- Fixed-denominator `Q` bridge lemmas for fast exact `Int`-kernel algebra. -/
theorem q_mkPos_eq_iff (x y : Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.mkPos x d hd) (Q.mkPos y d hd) ↔ x = y := by
  unfold Q.Eq Q.mkPos; dsimp only
  constructor
  · intro h
    have hdiff : (x - y) * (d : Int) = 0 := by rw [Int.sub_mul]; omega
    cases Int.mul_eq_zero.mp hdiff with
    | inl hx => omega
    | inr hd0 => omega
  · intro h; rw [h]

theorem q_mkPos_le_iff (x y : Int) (d : Nat) (hd : 0 < d) :
    Q.Le (Q.mkPos x d hd) (Q.mkPos y d hd) ↔ x ≤ y := by
  unfold Q.Le Q.mkPos; dsimp only
  have hd_pos : (0 : Int) < (d : Int) := by omega
  constructor
  · intro h
    cases Int.le_total x y with
    | inl hok => exact hok
    | inr hbad =>
      by_cases heq : x = y
      · omega
      · have hp : 0 < (x - y) * (d : Int) := Int.mul_pos (by omega) hd_pos
        rw [Int.sub_mul] at hp; omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd_pos)

theorem q_mkPos_add (x y : Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.add (Q.mkPos x d hd) (Q.mkPos y d hd)) (Q.mkPos (x + y) d hd) := by
  unfold Q.Eq Q.add Q.mkPos; dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  simp only [Int.mul_assoc]

theorem q_mkPos_sub (x y : Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.sub (Q.mkPos x d hd) (Q.mkPos y d hd)) (Q.mkPos (x - y) d hd) := by
  unfold Q.Eq Q.sub Q.add Q.neg Q.mkPos; dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.neg_mul, Int.sub_mul, Int.neg_mul]
  simp only [Int.mul_assoc]
  omega

theorem q_mkPos_mul (x y : Int) (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) :
    Q.Eq (Q.mul (Q.mkPos x d1 h1) (Q.mkPos y d2 h2)) (Q.mkPos (x * y) (d1 * d2) (Nat.mul_pos h1 h2)) :=
  Q.eq_refl _

theorem q_mkPos_mul_ofNat (x : Int) (d k : Nat) (hd : 0 < d) :
    Q.Eq (Q.mul (Q.mkPos x d hd) (Q.ofNat k)) (Q.mkPos (x * (k : Int)) d hd) := by
  unfold Q.Eq Q.mul Q.mkPos Q.ofNat; dsimp only; simp

theorem q_ofNat_mul_mkPos (k : Nat) (x : Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.mul (Q.ofNat k) (Q.mkPos x d hd)) (Q.mkPos ((k : Int) * x) d hd) := by
  unfold Q.Eq Q.mul Q.mkPos Q.ofNat; dsimp only; simp

theorem q_mkPos_den_eq (x : Int) {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) (heq : d1 = d2) :
    Q.Eq (Q.mkPos x d1 h1) (Q.mkPos x d2 h2) := by
  unfold Q.Eq Q.mkPos; dsimp only; rw [heq]

theorem q_le_of_mul_two_le {a b : Q} (h : Q.Le (Q.mul (Q.ofNat 2) a) (Q.mul (Q.ofNat 2) b)) :
    Q.Le a b := by
  unfold Q.Le at h ⊢
  unfold Q.mul Q.ofNat at h
  dsimp only at h
  simp only [Nat.one_mul, Int.mul_assoc] at h
  omega

theorem q_mkPos_scale (x : Int) (d k : Nat) (hd : 0 < d) (hk : 0 < k) :
    Q.Eq (Q.mkPos x d hd) (Q.mkPos (x * (k : Int)) (d * k) (Nat.mul_pos hd hk)) := by
  unfold Q.Eq Q.mkPos
  simp only [Int.natCast_mul, Int.mul_assoc]
  congr 1
  exact Int.mul_comm (d : Int) (k : Int)

theorem q_ofInt_eq_mkPos (x : Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.ofInt x) (Q.mkPos (x * (d : Int)) d hd) := by
  unfold Q.Eq Q.ofInt Q.mkPos; simp

theorem q_ofNat_eq_mkPos (k : Nat) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.ofNat k) (Q.mkPos ((k : Int) * (d : Int)) d hd) :=
  q_ofInt_eq_mkPos (k : Int) d hd

theorem q_sumFinQ_mkPos (n : Nat) (f : Fin n → Int) (d : Nat) (hd : 0 < d) :
    Q.Eq (Q.sumFinQ n (fun i => Q.mkPos (f i) d hd)) (Q.mkPos (sumFinInt n f) d hd) := by
  induction n with
  | zero =>
    unfold Q.sumFinQ sumFinInt Q.Eq Q.zero Q.ofInt Q.mkPos; simp
  | succ n ih =>
    simp only [Q.sumFinQ, sumFinInt]
    exact Q.eq_trans (Q.add_congr (ih (fun i => f i.castSucc)) (Q.eq_refl _)) (q_mkPos_add _ _ d hd)

theorem q_pow_mkPos (x : Int) (d : Nat) (hd : 0 < d) :
    ∀ k : Nat, Q.Eq (Q.pow (Q.mkPos x d hd) k) (Q.mkPos (x ^ k) (d ^ k) (Nat.pow_pos hd))
  | 0 => by unfold Q.pow Q.Eq Q.one Q.ofInt Q.mkPos; simp
  | k + 1 => by
    simp only [Q.pow, Int.pow_succ, Nat.pow_succ]
    exact Q.eq_trans (Q.mul_congr (q_pow_mkPos x d hd k) (Q.eq_refl _)) (q_mkPos_mul _ _ _ _ _ _)

/-! ### 2. 2D Finite Cauchy–Schwarz over `Int` and Centered Adjacency Definitions -/

/-- Exact 2D Cauchy–Schwarz inequality over `Fin n × Fin n` in `Int`. -/
theorem cauchy_schwarz_int2 (n : Nat) (a b : Fin n → Fin n → Int) :
    sumFinInt n (fun i => sumFinInt n (fun j => a i j * b i j)) *
    sumFinInt n (fun i => sumFinInt n (fun j => a i j * b i j)) ≤
    sumFinInt n (fun i => sumFinInt n (fun j => a i j * a i j)) *
    sumFinInt n (fun i => sumFinInt n (fun j => b i j * b i j)) := by
  have hnn : 0 ≤ sumFinInt n (fun i => sumFinInt n (fun j =>
      sumFinInt n (fun k => sumFinInt n (fun l =>
        (a i j * b k l - a k l * b i j) * (a i j * b k l - a k l * b i j))))) :=
    sumFinInt_nonneg (fun _ => sumFinInt_nonneg (fun _ =>
      sumFinInt_nonneg (fun _ => sumFinInt_nonneg (fun _ => int_sq_nonneg _))))
  have hexp : ∀ i j k l : Fin n,
      (a i j * b k l - a k l * b i j) * (a i j * b k l - a k l * b i j) =
      (a i j * a i j) * (b k l * b k l) + (b i j * b i j) * (a k l * a k l) -
      2 * ((a i j * b i j) * (a k l * b k l)) := by
    intro i j k l
    have h1 : (a i j * b k l - a k l * b i j) * (a i j * b k l - a k l * b i j) =
              (a i j * b k l) * (a i j * b k l) - (a i j * b k l) * (a k l * b i j) -
              ((a k l * b i j) * (a i j * b k l) - (a k l * b i j) * (a k l * b i j)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : (a i j * b k l) * (a i j * b k l) = (a i j * a i j) * (b k l * b k l) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b k l) (a i j) (b k l)]
    have h3 : (a k l * b i j) * (a k l * b i j) = (b i j * b i j) * (a k l * a k l) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm (a k l) (b i j * (a k l * b i j))]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a k l) (b i j) (a k l)]
    have h4 : (a i j * b k l) * (a k l * b i j) = (a i j * b i j) * (a k l * b k l) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b k l) (a k l) (b i j)]
      rw [Int.mul_comm (b k l) (b i j)]
      rw [Int.mul_left_comm (a k l) (b i j) (b k l)]
    have h5 : (a k l * b i j) * (a i j * b k l) = (a i j * b i j) * (a k l * b k l) := by
      rw [Int.mul_comm (a k l * b i j) (a i j * b k l), h4]
    rw [h1, h2, h3, h4, h5]; omega
  rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j =>
      sumFinInt_congr (fun k => sumFinInt_congr (fun l => hexp i j k l))))] at hnn
  simp only [sumFinInt_sub, sumFinInt_add] at hnn
  have hprod : ∀ f g : Fin n → Fin n → Int,
      sumFinInt n (fun i => sumFinInt n (fun j =>
        sumFinInt n (fun k => sumFinInt n (fun l => f i j * g k l)))) =
      sumFinInt n (fun i => sumFinInt n (fun j => f i j)) *
      sumFinInt n (fun k => sumFinInt n (fun l => g k l)) := by
    intro f g
    have hinner : ∀ i j : Fin n,
        sumFinInt n (fun k => sumFinInt n (fun l => f i j * g k l)) =
        f i j * sumFinInt n (fun k => sumFinInt n (fun l => g k l)) := by
      intro i j
      rw [sumFinInt_congr (fun k => sumFinInt_mul_left n (f i j) (fun l => g k l))]
      exact sumFinInt_mul_left n (f i j) _
    rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => hinner i j))]
    rw [sumFinInt_congr (fun i => sumFinInt_mul_right n _ (fun j => f i j))]
    exact sumFinInt_mul_right n _ _
  have h1 := hprod (fun i j => a i j * a i j) (fun k l => b k l * b k l)
  have h2 := hprod (fun i j => b i j * b i j) (fun k l => a k l * a k l)
  have h3 : sumFinInt n (fun i => sumFinInt n (fun j =>
              sumFinInt n (fun k => sumFinInt n (fun l => 2 * ((a i j * b i j) * (a k l * b k l)))))) =
            2 * (sumFinInt n (fun i => sumFinInt n (fun j => a i j * b i j)) *
                 sumFinInt n (fun k => sumFinInt n (fun l => a k l * b k l))) := by
    rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j =>
        sumFinInt_congr (fun k => sumFinInt_mul_left n 2 _)))]
    rw [sumFinInt_congr (fun i => sumFinInt_congr (fun j => sumFinInt_mul_left n 2 _))]
    rw [sumFinInt_congr (fun i => sumFinInt_mul_left n 2 _)]
    rw [sumFinInt_mul_left]
    rw [hprod (fun i j => a i j * b i j) (fun k l => a k l * b k l)]
  rw [h1, h2, h3, Int.mul_comm (sumFinInt n fun i => sumFinInt n fun j => b i j * b i j)] at hnn
  omega

/-- Centered adjacency matrix `B(u, v) = A(u, v) - p` over exact rationals `Q`. -/
def centeredAdj {n : Nat} (G : SymGraph n) (p : Q) (u v : Fin n) : Q :=
  Q.sub (Q.ofInt (G.adjInt u v)) p

/-- Square of the centered adjacency matrix `(B^2)_{u,v} = ∑_w B(u, w) B(w, v)`. -/
def centeredAdjSq {n : Nat} (G : SymGraph n) (p : Q) (u v : Fin n) : Q :=
  Q.sumFinQ n (fun w => Q.mul (centeredAdj G p u w) (centeredAdj G p w v))

/-- Exact fourth-moment Schatten-4 trace `tr(B^4) = ∑_{u,v} ((B^2)_{u,v})^2`. -/
def traceB4 {n : Nat} (G : SymGraph n) (p : Q) : Q :=
  Q.sumFinQ n (fun u => Q.sumFinQ n (fun v => Q.mul (centeredAdjSq G p u v) (centeredAdjSq G p u v)))

/-- Exact codegree variance `∑_{u,v} (codeg(u, v) - p^2 n)^2`. -/
def codegVar {n : Nat} (G : SymGraph n) (p : Q) : Q :=
  Q.sumFinQ n (fun u => Q.sumFinQ n (fun v =>
    Q.pow (Q.sub (Q.ofNat (G.codeg u v)) (Q.mul (Q.pow p 2) (Q.ofNat n))) 2))

/-- Exact degree variance `∑_v (d(v) - p n)^2`. -/
def degVar {n : Nat} (G : SymGraph n) (p : Q) : Q :=
  Q.sumFinQ n (fun v => Q.pow (Q.sub (Q.ofNat (G.deg v)) (Q.mul p (Q.ofNat n))) 2)

/-- Ordered edge count `e(S, T) = ∑_{u ∈ S, v ∈ T} A(u, v)`. -/
def edgesBetween {n : Nat} (G : SymGraph n) (S T : Fin n → Bool) : Nat :=
  sumFinNat n (fun u => sumFinNat n (fun v => if S u && T v then G.adjNat u v else 0))

/-- Exact bipartite discrepancy `e(S, T) - p |S| |T| = ∑_{u ∈ S, v ∈ T} (A(u, v) - p)`. -/
def discBip {n : Nat} (G : SymGraph n) (p : Q) (S T : Fin n → Bool) : Q :=
  Q.sub (Q.ofNat (edgesBetween G S T)) (Q.mul p (Q.ofNat (countFin n S * countFin n T)))

/-- Exact induced-subset discrepancy `e(S, S) - p |S|^2`. -/
def discSub {n : Nat} (G : SymGraph n) (p : Q) (S : Fin n → Bool) : Q :=
  discBip G p S S

theorem codegVar_nonneg {n : Nat} (G : SymGraph n) (p : Q) : Q.Le Q.zero (codegVar G p) :=
  q_sumFinQ_nonneg (fun _ => q_sumFinQ_nonneg (fun _ => q_pow_two_nonneg _))

theorem degVar_nonneg {n : Nat} (G : SymGraph n) (p : Q) : Q.Le Q.zero (degVar G p) :=
  q_sumFinQ_nonneg (fun _ => q_pow_two_nonneg _)

theorem traceB4_nonneg {n : Nat} (G : SymGraph n) (p : Q) : Q.Le Q.zero (traceB4 G p) :=
  q_sumFinQ_nonneg (fun _ => q_sumFinQ_nonneg (fun _ => q_sq_nonneg _))

/-! ### 3. Exact Codegree & Degree Variance Identity (`codegree_variance_exact`, `cgw_c4_to_codegree`, `cgw_c4_to_degree_variance`) -/

/-- Exact integer identity for codegree and degree variance with rational density `a / b`. -/
private theorem codegree_variance_exact_int {n : Nat} (G : SymGraph n) (a b : Int) :
    sumFinInt n (fun u => sumFinInt n (fun v =>
      ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
      ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)))) +
    2 * (n : Int) * (a * a) *
      sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) =
    ((G.tracePow 4 : Int) * ((b * b) * (b * b)) - ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) +
    4 * ((n * n : Nat) : Int) * (a * a * a) *
      (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b) := by
  let b2 := b * b
  let b4 := b2 * b2
  let a2 := a * a
  let a3 := a2 * a
  let a4 := a2 * a2
  -- Expand codegree variance sum:
  have hcodeg_exp :
      sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * b2 - a2 * (n : Int)) *
        ((G.codeg u v : Int) * b2 - a2 * (n : Int)))) =
      (G.tracePow 4 : Int) * b4 -
      2 * a2 * (n : Int) * b2 * (G.walkCount 2 : Int) +
      a4 * ((n ^ 4 : Nat) : Int) := by
    have hterm : ∀ u v : Fin n,
        ((G.codeg u v : Int) * b2 - a2 * (n : Int)) *
        ((G.codeg u v : Int) * b2 - a2 * (n : Int)) =
        ((G.codeg u v * G.codeg u v : Nat) : Int) * b4 -
        2 * a2 * (n : Int) * b2 * (G.codeg u v : Int) +
        a4 * ((n * n : Nat) : Int) := by
      intro u v
      simp only [Int.natCast_mul]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : (G.codeg u v : Int) * b2 * ((G.codeg u v : Int) * b2) =
                (G.codeg u v : Int) * (G.codeg u v : Int) * b4 := by
        simp only [b4, Int.mul_assoc]; rw [Int.mul_left_comm b2 (G.codeg u v : Int) b2]
      have t2 : (G.codeg u v : Int) * b2 * (a2 * (n : Int)) =
                a2 * (n : Int) * b2 * (G.codeg u v : Int) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_comm (G.codeg u v : Int) (b2 * (a2 * (n : Int)))]
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm b2 a2]
        rw [Int.mul_left_comm b2 (n : Int)]
      have t3 : a2 * (n : Int) * ((G.codeg u v : Int) * b2) =
                a2 * (n : Int) * b2 * (G.codeg u v : Int) := by
        rw [Int.mul_comm (a2 * (n : Int)), t2]
      have t4 : a2 * (n : Int) * (a2 * (n : Int)) = a4 * ((n : Int) * (n : Int)) := by
        simp only [a4, Int.mul_assoc]; rw [Int.mul_left_comm (n : Int) a2 (n : Int)]
      have t5 : 2 * a2 * (n : Int) * b2 * (G.codeg u v : Int) =
                a2 * (n : Int) * b2 * (G.codeg u v : Int) +
                a2 * (n : Int) * b2 * (G.codeg u v : Int) := by
        simp only [Int.mul_assoc]
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, Int.add_mul, Int.one_mul]
      rw [t1, t2, t3, t4, t5]; omega
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun v => hterm u v))]
    simp only [sumFinInt_add, sumFinInt_sub]
    have hS1 : sumFinInt n (fun u => sumFinInt n (fun v => ((G.codeg u v * G.codeg u v : Nat) : Int) * b4)) =
               (G.tracePow 4 : Int) * b4 := by
      rw [sumFinInt_congr (fun u => sumFinInt_mul_right n b4 _), sumFinInt_mul_right]
      rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat]
      rw [G.tracePow_four_eq_sum_codeg_sq]
    have hS2 : sumFinInt n (fun u => sumFinInt n (fun v => 2 * a2 * (n : Int) * b2 * (G.codeg u v : Int))) =
               2 * a2 * (n : Int) * b2 * (G.walkCount 2 : Int) := by
      rw [sumFinInt_congr (fun u => sumFinInt_mul_left n (2 * a2 * (n : Int) * b2) _), sumFinInt_mul_left]
      rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat]
      rw [G.sum_codeg_eq_walkCount_two]
    have hS3 : sumFinInt n (fun _ => sumFinInt n (fun _ => a4 * ((n * n : Nat) : Int))) =
               a4 * ((n ^ 4 : Nat) : Int) := by
      rw [sumFinInt_congr (fun _ => sumFinInt_const n _), sumFinInt_const]
      have hn4 : (n ^ 4 : Nat) = n * n * (n * n) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [hn4]
      simp only [Int.natCast_mul, Int.mul_assoc]
      rw [Int.mul_left_comm (n : Int) a4, Int.mul_left_comm (n : Int) a4]
    rw [hS1, hS2, hS3]
  -- Expand degree variance sum:
  have hdeg_exp :
      sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) =
      (G.walkCount 2 : Int) * b2 -
      2 * a * (n : Int) * b * (G.twiceEdges : Int) +
      a2 * ((n * n * n : Nat) : Int) := by
    have hterm : ∀ v : Fin n,
        ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int)) =
        ((G.deg v * G.deg v : Nat) : Int) * b2 -
        2 * a * (n : Int) * b * (G.deg v : Int) +
        a2 * ((n * n : Nat) : Int) := by
      intro v
      simp only [Int.natCast_mul]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : (G.deg v : Int) * b * ((G.deg v : Int) * b) =
                (G.deg v : Int) * (G.deg v : Int) * b2 := by
        simp only [b2, Int.mul_assoc]; rw [Int.mul_left_comm b (G.deg v : Int) b]
      have t2 : (G.deg v : Int) * b * (a * (n : Int)) =
                a * (n : Int) * b * (G.deg v : Int) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_comm (G.deg v : Int) (b * (a * (n : Int)))]
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm b a, Int.mul_left_comm b (n : Int)]
      have t3 : a * (n : Int) * ((G.deg v : Int) * b) =
                a * (n : Int) * b * (G.deg v : Int) := by
        rw [Int.mul_comm (a * (n : Int)), t2]
      have t4 : a * (n : Int) * (a * (n : Int)) = a2 * ((n : Int) * (n : Int)) := by
        simp only [a2, Int.mul_assoc]; rw [Int.mul_left_comm (n : Int) a (n : Int)]
      have t5 : 2 * a * (n : Int) * b * (G.deg v : Int) =
                a * (n : Int) * b * (G.deg v : Int) +
                a * (n : Int) * b * (G.deg v : Int) := by
        simp only [Int.mul_assoc]
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, Int.add_mul, Int.one_mul]
      rw [t1, t2, t3, t4, t5]; omega
    rw [sumFinInt_congr hterm]
    simp only [sumFinInt_add, sumFinInt_sub]
    have hD1 : sumFinInt n (fun v => ((G.deg v * G.deg v : Nat) : Int) * b2) = (G.walkCount 2 : Int) * b2 := by
      rw [sumFinInt_mul_right, sumFinInt_ofNat, G.walkCount_two]
    have hD2 : sumFinInt n (fun v => 2 * a * (n : Int) * b * (G.deg v : Int)) =
               2 * a * (n : Int) * b * (G.twiceEdges : Int) := by
      rw [sumFinInt_mul_left, sumFinInt_ofNat]; rfl
    have hD3 : sumFinInt n (fun _ => a2 * ((n * n : Nat) : Int)) = a2 * ((n * n * n : Nat) : Int) := by
      rw [sumFinInt_const]
      simp only [Int.natCast_mul, Int.mul_assoc]
      rw [Int.mul_left_comm (n : Int) a2]
    rw [hD1, hD2, hD3]
  rw [hcodeg_exp, hdeg_exp]
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
  have e1 : 2 * (n : Int) * a2 * ((G.walkCount 2 : Int) * b2) =
            2 * a2 * (n : Int) * b2 * (G.walkCount 2 : Int) := by
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm (n : Int) a2]
    congr 1; congr 1
    exact Int.mul_comm (G.walkCount 2 : Int) b2
  have e2 : 2 * (n : Int) * a2 * (2 * a * (n : Int) * b * (G.twiceEdges : Int)) =
            4 * ((n * n : Nat) : Int) * a3 * ((G.twiceEdges : Int) * b) := by
    simp only [a3, Int.natCast_mul, Int.mul_assoc]
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]; simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm (n : Int) a2, Int.mul_left_comm (n : Int) 2, Int.mul_left_comm a2 2]
    congr 1
    rw [Int.mul_left_comm a2 (n : Int)]
    congr 1
    rw [Int.mul_left_comm a (n : Int), Int.mul_left_comm a2 (n : Int)]
    congr 1; congr 1; congr 1
    exact Int.mul_comm b (G.twiceEdges : Int)
  have e3 : 2 * (n : Int) * a2 * (a2 * ((n * n * n : Nat) : Int)) =
            2 * (a4 * ((n ^ 4 : Nat) : Int)) := by
    have hn4 : (n ^ 4 : Nat) = n * (n * n * n) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hn4]
    simp only [a4, Int.natCast_mul, Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm (n : Int) a2, Int.mul_left_comm (n : Int) a2]
  have e4 : 4 * ((n * n : Nat) : Int) * a3 * (a * ((n * n : Nat) : Int)) =
            4 * (a4 * ((n ^ 4 : Nat) : Int)) := by
    have hn4 : (n ^ 4 : Nat) = n * n * (n * n) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hn4]
    simp only [a4, a3, Int.natCast_mul, Int.mul_assoc]
    congr 1
    have haa : a * (a * ((n : Int) * (n : Int))) = a2 * ((n : Int) * (n : Int)) := by
      rw [← Int.mul_assoc a a]
    rw [haa]
    have h1 : (n : Int) * ((n : Int) * (a2 * (a2 * ((n : Int) * (n : Int))))) =
              (n : Int) * (a2 * ((n : Int) * (a2 * ((n : Int) * (n : Int))))) := by
      congr 1; exact Int.mul_left_comm (n : Int) a2 _
    have h2 : (n : Int) * (a2 * ((n : Int) * (a2 * ((n : Int) * (n : Int))))) =
              a2 * ((n : Int) * ((n : Int) * (a2 * ((n : Int) * (n : Int))))) :=
      Int.mul_left_comm (n : Int) a2 _
    have h3 : a2 * ((n : Int) * ((n : Int) * (a2 * ((n : Int) * (n : Int))))) =
              a2 * ((n : Int) * (a2 * ((n : Int) * ((n : Int) * (n : Int))))) := by
      congr 1; congr 1; exact Int.mul_left_comm (n : Int) a2 _
    have h4 : a2 * ((n : Int) * (a2 * ((n : Int) * ((n : Int) * (n : Int))))) =
              a2 * (a2 * ((n : Int) * ((n : Int) * ((n : Int) * (n : Int))))) := by
      congr 1; exact Int.mul_left_comm (n : Int) a2 _
    exact h1.trans (h2.trans (h3.trans h4))
  rw [e1, e2, e3, e4]
  change ((G.tracePow 4 : Int) * b4 - 2 * a2 * (n : Int) * b2 * (G.walkCount 2 : Int) + a4 * ((n ^ 4 : Nat) : Int)) +
         (2 * a2 * (n : Int) * b2 * (G.walkCount 2 : Int) - 4 * ((n * n : Nat) : Int) * a3 * ((G.twiceEdges : Int) * b) +
          2 * (a4 * ((n ^ 4 : Nat) : Int))) =
         ((G.tracePow 4 : Int) * b4 - a4 * ((n ^ 4 : Nat) : Int)) +
         (4 * (a4 * ((n ^ 4 : Nat) : Int)) - 4 * ((n * n : Nat) : Int) * a3 * ((G.twiceEdges : Int) * b))
  omega

/-- **THEOREM 3A — Exact Rational Codegree & Degree Variance Identity (`codegree_variance_exact`):**
    For EVERY finite symmetric graph `G` on `Fin n` and EVERY rational `p : Q`:
    `∑_{u,v} (codeg(u,v) - p^2 n)^2 + 2 n p^2 ∑_v (d(v) - p n)^2`
    `= (tr(A^4) - p^4 n^4) + 4 n^2 p^3 (p n^2 - 2|E|)`. -/
theorem codegree_variance_exact {n : Nat} (G : SymGraph n) (p : Q) :
    Q.Eq (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))
         (Q.add (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
                (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                       (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)))) := by
  let a := p.num
  let D := p.den
  let b : Int := (D : Int)
  have hD : 0 < D := p.den_pos
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have hD4 : 0 < (D * D) * (D * D) := Nat.mul_pos hD2 hD2
  have hp_eq : Q.Eq p (Q.mkPos a D hD) := Q.eq_refl p
  have hp2_eq : Q.Eq (Q.pow p 2) (Q.mkPos (a * a) (D * D) hD2) := by
    refine Q.eq_trans (q_pow_two_eq_mul p) (q_mkPos_mul a a D D hD hD)
  have hp3_eq : Q.Eq (Q.pow p 3) (Q.mkPos (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
    show Q.Eq (Q.mul (Q.pow p 2) p) _
    exact Q.eq_trans (Q.mul_congr hp2_eq hp_eq) (q_mkPos_mul (a * a) a (D * D) D hD2 hD)
  have hp4_eq : Q.Eq (Q.pow p 4) (Q.mkPos ((a * a) * (a * a)) ((D * D) * (D * D)) hD4) := by
    refine Q.eq_trans (q_pow_four_eq_sq_sq p) ?_
    exact Q.eq_trans (Q.mul_congr (q_mkPos_mul a a D D hD hD) (q_mkPos_mul a a D D hD hD))
      (q_mkPos_mul _ _ _ _ hD2 hD2)
  -- Express codegVar G p as mkPos over D^4:
  have hCV : Q.Eq (codegVar G p)
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int))))) ((D * D) * (D * D)) hD4) := by
    unfold codegVar
    have hterm : ∀ u v : Fin n,
        Q.Eq (Q.pow (Q.sub (Q.ofNat (G.codeg u v)) (Q.mul (Q.pow p 2) (Q.ofNat n))) 2)
             (Q.mkPos (((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
                       ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int))) ((D * D) * (D * D)) hD4) := by
      intro u v
      have hsub : Q.Eq (Q.sub (Q.ofNat (G.codeg u v)) (Q.mul (Q.pow p 2) (Q.ofNat n)))
                       (Q.mkPos ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) (D * D) hD2) := by
        have h1 : Q.Eq (Q.ofNat (G.codeg u v)) (Q.mkPos ((G.codeg u v : Int) * (b * b)) (D * D) hD2) := by
          have h := q_ofNat_eq_mkPos (G.codeg u v) (D * D) hD2
          simpa [b, Int.natCast_mul] using h
        have h2 : Q.Eq (Q.mul (Q.pow p 2) (Q.ofNat n)) (Q.mkPos ((a * a) * (n : Int)) (D * D) hD2) :=
          Q.eq_trans (Q.mul_congr hp2_eq (Q.eq_refl _)) (q_mkPos_mul_ofNat (a * a) (D * D) n hD2)
        exact Q.eq_trans (Q.sub_congr h1 h2) (q_mkPos_sub _ _ (D * D) hD2)
      exact Q.eq_trans (q_pow_two_eq_mul _) (Q.eq_trans (Q.mul_congr hsub hsub) (q_mkPos_mul _ _ _ _ hD2 hD2))
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hterm u v))) ?_
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ _ hD4)) ?_
    exact q_sumFinQ_mkPos n _ _ hD4
  -- Express 2*n*p^2 * degVar G p as mkPos over D^4:
  have hDV : Q.Eq (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))
      (Q.mkPos (2 * (n : Int) * (a * a) *
        sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))))
        ((D * D) * (D * D)) hD4) := by
    have hcoeff : Q.Eq (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (Q.mkPos (2 * (n : Int) * (a * a)) (D * D) hD2) := by
      refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp2_eq) ?_
      have h := q_ofNat_mul_mkPos (2 * n) (a * a) (D * D) hD2
      simpa [Int.natCast_mul] using h
    have hsum : Q.Eq (degVar G p)
        (Q.mkPos (sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))))
          (D * D) hD2) := by
      unfold degVar
      have hterm : ∀ v : Fin n,
          Q.Eq (Q.pow (Q.sub (Q.ofNat (G.deg v)) (Q.mul p (Q.ofNat n))) 2)
               (Q.mkPos (((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) (D * D) hD2) := by
        intro v
        have hsub : Q.Eq (Q.sub (Q.ofNat (G.deg v)) (Q.mul p (Q.ofNat n)))
                         (Q.mkPos ((G.deg v : Int) * b - a * (n : Int)) D hD) := by
          have h1 : Q.Eq (Q.ofNat (G.deg v)) (Q.mkPos ((G.deg v : Int) * b) D hD) :=
            q_ofNat_eq_mkPos (G.deg v) D hD
          have h2 : Q.Eq (Q.mul p (Q.ofNat n)) (Q.mkPos (a * (n : Int)) D hD) :=
            q_mkPos_mul_ofNat a D n hD
          exact Q.eq_trans (Q.sub_congr h1 h2) (q_mkPos_sub _ _ D hD)
        exact Q.eq_trans (q_pow_two_eq_mul _) (Q.eq_trans (Q.mul_congr hsub hsub) (q_mkPos_mul _ _ _ _ hD hD))
      exact Q.eq_trans (Q.sumFinQ_congr hterm) (q_sumFinQ_mkPos n _ _ hD2)
    exact Q.eq_trans (Q.mul_congr hcoeff hsum) (q_mkPos_mul _ _ _ _ hD2 hD2)
  -- Express RHS first term as mkPos over D^4:
  have hR1 : Q.Eq (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
      (Q.mkPos ((G.tracePow 4 : Int) * ((b * b) * (b * b)) - ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int))
        ((D * D) * (D * D)) hD4) := by
    have h1 : Q.Eq (Q.ofNat (G.tracePow 4)) (Q.mkPos ((G.tracePow 4 : Int) * ((b * b) * (b * b))) ((D * D) * (D * D)) hD4) := by
      have h := q_ofNat_eq_mkPos (G.tracePow 4) ((D * D) * (D * D)) hD4
      simpa [b, Int.natCast_mul] using h
    have h2 : Q.Eq (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))
                   (Q.mkPos (((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) ((D * D) * (D * D)) hD4) :=
      Q.eq_trans (Q.mul_congr hp4_eq (Q.eq_refl _)) (q_mkPos_mul_ofNat _ ((D * D) * (D * D)) (n ^ 4) hD4)
    exact Q.eq_trans (Q.sub_congr h1 h2) (q_mkPos_sub _ _ _ hD4)
  -- Express RHS second term as mkPos over D^4:
  have hR2 : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                         (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)))
      (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a) * (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b))
        ((D * D) * (D * D)) hD4) := by
    have h3 : Q.Eq (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                   (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a)) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
      refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp3_eq) ?_
      have h := q_ofNat_mul_mkPos (4 * (n * n)) (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)
      simpa [Int.natCast_mul] using h
    have h4 : Q.Eq (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges))
                   (Q.mkPos (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b) D hD) := by
      have h4a : Q.Eq (Q.mul p (Q.ofNat (n * n))) (Q.mkPos (a * ((n * n : Nat) : Int)) D hD) :=
        q_mkPos_mul_ofNat a D (n * n) hD
      have h4b : Q.Eq (Q.ofNat G.twiceEdges) (Q.mkPos ((G.twiceEdges : Int) * b) D hD) :=
        q_ofNat_eq_mkPos G.twiceEdges D hD
      exact Q.eq_trans (Q.sub_congr h4a h4b) (q_mkPos_sub _ _ D hD)
    refine Q.eq_trans (Q.mul_congr h3 h4) ?_
    have hmul := q_mkPos_mul (4 * ((n * n : Nat) : Int) * (a * a * a))
      (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b) ((D * D) * D) D (Nat.mul_pos hD2 hD) hD
    exact Q.eq_trans hmul (q_mkPos_den_eq _ _ hD4 (Nat.mul_assoc (D * D) D D))
  -- Combine LHS and RHS via exact Int identity!
  have hLHS : Q.Eq (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)))) +
        2 * (n : Int) * (a * a) *
          sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))))
        ((D * D) * (D * D)) hD4) :=
    Q.eq_trans (Q.add_congr hCV hDV) (q_mkPos_add _ _ _ hD4)
  have hRHS : Q.Eq (Q.add (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
                          (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                                 (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges))))
      (Q.mkPos (((G.tracePow 4 : Int) * ((b * b) * (b * b)) - ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) +
                4 * ((n * n : Nat) : Int) * (a * a * a) *
                  (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b))
        ((D * D) * (D * D)) hD4) :=
    Q.eq_trans (Q.add_congr hR1 hR2) (q_mkPos_add _ _ _ hD4)
  refine Q.eq_trans hLHS (Q.eq_trans ?_ (Q.eq_symm hRHS))
  exact (q_mkPos_eq_iff _ _ _ hD4).mpr (codegree_variance_exact_int G a b)

/-- Combined upper bound from `C_4` count and lower edge density:
    `codegVar + 2 n p^2 degVar ≤ (ε + 4 p^3 δ) n^4`. -/
theorem cgw_c4_to_combined_variance {n : Nat} (G : SymGraph n) (p ε δ : Q)
    (hp : Q.Le Q.zero p)
    (he : Q.Le (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)) (Q.mul δ (Q.ofNat (n * n))))
    (hc4 : Q.Le (Q.ofNat (G.tracePow 4)) (Q.mul (Q.add (Q.pow p 4) ε) (Q.ofNat (n ^ 4)))) :
    Q.Le (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))
         (Q.mul (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ)) (Q.ofNat (n ^ 4))) := by
  have h1 : Q.Le (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
                 (Q.mul ε (Q.ofNat (n ^ 4))) :=
    q_sub_le_of_le_add (q_le_of_eq_right hc4 (q_add_mul (Q.pow p 4) ε (Q.ofNat (n ^ 4))))
  have hcoeff_nn : Q.Le Q.zero (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) :=
    q_mul_nonneg (q_ofNat_nonneg _) (q_pow_nonneg hp 3)
  have h2 : Q.Le (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                        (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)))
                 (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) (Q.mul δ (Q.ofNat (n * n)))) :=
    Q.mul_le_mul_of_nonneg_left hcoeff_nn he
  have h2_eq : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) (Q.mul δ (Q.ofNat (n * n))))
                    (Q.mul (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ) (Q.ofNat (n ^ 4))) := by
    have hn4 : n ^ 4 = (n * n) * (n * n) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have h4nn : Q.Eq (Q.ofNat (4 * (n * n))) (Q.mul (Q.ofNat 4) (Q.ofNat (n * n))) :=
      Q.eq_symm (Q.ofNat_mul 4 (n * n))
    refine Q.eq_trans (Q.mul_congr (Q.mul_congr h4nn (Q.eq_refl _)) (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.mul_congr (Q.mul_assoc (Q.ofNat 4) (Q.ofNat (n * n)) (Q.pow p 3)) (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.mul_congr (Q.mul_congr (Q.eq_refl _) (Q.mul_comm (Q.ofNat (n * n)) (Q.pow p 3))) (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.mul_congr (Q.eq_symm (Q.mul_assoc (Q.ofNat 4) (Q.pow p 3) (Q.ofNat (n * n)))) (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.mul_four_swap (Q.mul (Q.ofNat 4) (Q.pow p 3)) (Q.ofNat (n * n)) δ (Q.ofNat (n * n))) ?_
    exact Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.ofNat_mul (n * n) (n * n)) (by rw [← hn4]; exact Q.eq_refl _))
  have hsum : Q.Le (Q.add (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
                          (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                                 (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges))))
                   (Q.add (Q.mul ε (Q.ofNat (n ^ 4)))
                          (Q.mul (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ) (Q.ofNat (n ^ 4)))) :=
    Q.add_le_add h1 (q_le_of_eq_right h2 h2_eq)
  exact q_le_of_eq_left (codegree_variance_exact G p)
    (q_le_of_eq_right hsum (Q.eq_symm (q_add_mul ε _ (Q.ofNat (n ^ 4)))))

/-- **THEOREM 3B — CGW `P_2 ⇒ P_3` (Codegree Concentration, `cgw_c4_to_codegree`):**
    If `0 ≤ p`, `p n^2 - 2|E| ≤ δ n^2`, and `tr(A^4) ≤ (p^4 + ε) n^4`, then
    `∑_{u,v} (codeg(u, v) - p^2 n)^2 ≤ (ε + 4 p^3 δ) n^4`. -/
theorem cgw_c4_to_codegree {n : Nat} (G : SymGraph n) (p ε δ : Q)
    (hp : Q.Le Q.zero p)
    (he : Q.Le (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)) (Q.mul δ (Q.ofNat (n * n))))
    (hc4 : Q.Le (Q.ofNat (G.tracePow 4)) (Q.mul (Q.add (Q.pow p 4) ε) (Q.ofNat (n ^ 4)))) :
    Q.Le (codegVar G p)
         (Q.mul (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ)) (Q.ofNat (n ^ 4))) := by
  have hdv : Q.Le Q.zero (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)) :=
    q_mul_nonneg (q_mul_nonneg (q_ofNat_nonneg _) (q_pow_two_nonneg p)) (degVar_nonneg G p)
  have hle : Q.Le (codegVar G p)
                  (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))) :=
    q_le_of_eq_left (Q.eq_symm (Q.add_zero _)) (Q.add_le_add (Q.le_refl _) hdv)
  exact Q.le_trans hle (cgw_c4_to_combined_variance G p ε δ hp he hc4)

/-- **THEOREM 3C — CGW `P_2 ⇒` Degree Concentration (`cgw_c4_to_degree_variance`):**
    If `0 ≤ p`, `p n^2 - 2|E| ≤ δ n^2`, and `tr(A^4) ≤ (p^4 + ε) n^4`, then
    `2 n p^2 ∑_v (d(v) - p n)^2 ≤ (ε + 4 p^3 δ) n^4`. -/
theorem cgw_c4_to_degree_variance {n : Nat} (G : SymGraph n) (p ε δ : Q)
    (hp : Q.Le Q.zero p)
    (he : Q.Le (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)) (Q.mul δ (Q.ofNat (n * n))))
    (hc4 : Q.Le (Q.ofNat (G.tracePow 4)) (Q.mul (Q.add (Q.pow p 4) ε) (Q.ofNat (n ^ 4)))) :
    Q.Le (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))
         (Q.mul (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ)) (Q.ofNat (n ^ 4))) := by
  have hle : Q.Le (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))
                  (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))) :=
    q_le_of_eq_left (Q.eq_symm (Q.zero_add _)) (Q.add_le_add (codegVar_nonneg G p) (Q.le_refl _))
  exact Q.le_trans hle (cgw_c4_to_combined_variance G p ε δ hp he hc4)

/-! ### 4. Exact Centered Trace `tr((A - pJ)^4)` (`cgw_trace_B4_exact`) & Eigenvalue-Free Bound -/

/-- Exact integer expression for `(b^2) * (B^2)_{u,v}` in terms of `codeg`, `deg`, and `n`. -/
private theorem centeredAdjSq_int {n : Nat} (G : SymGraph n) (a b : Int) (u v : Fin n) :
    sumFinInt n (fun w => (G.adjInt u w * b - a) * (G.adjInt w v * b - a)) =
    (G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) +
    (a * a) * (n : Int) := by
  have hterm : ∀ w : Fin n,
      (G.adjInt u w * b - a) * (G.adjInt w v * b - a) =
      ((G.adjNat u w * G.adjNat w v : Nat) : Int) * (b * b) -
      a * b * (G.adjNat u w : Int) - a * b * (G.adjNat v w : Int) + a * a := by
    intro w
    have hau : G.adjInt u w = (G.adjNat u w : Int) := by unfold SymGraph.adjInt SymGraph.adjNat; cases G.adj u w <;> rfl
    have hav : G.adjInt w v = (G.adjNat w v : Int) := by unfold SymGraph.adjInt SymGraph.adjNat; cases G.adj w v <;> rfl
    have hsym : G.adjNat w v = G.adjNat v w := by unfold SymGraph.adjNat; rw [G.symm w v]
    rw [hau, hav]
    simp only [Int.natCast_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (G.adjNat u w : Int) * b * ((G.adjNat w v : Int) * b) =
              (G.adjNat u w : Int) * (G.adjNat w v : Int) * (b * b) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm b (G.adjNat w v : Int) b]
    have t2 : (G.adjNat u w : Int) * b * a = a * b * (G.adjNat u w : Int) := by
      rw [Int.mul_comm _ a, Int.mul_comm (G.adjNat u w : Int) b, Int.mul_assoc]
    have t3 : a * ((G.adjNat w v : Int) * b) = a * b * (G.adjNat v w : Int) := by
      rw [hsym, Int.mul_comm (G.adjNat v w : Int) b, Int.mul_assoc]
    rw [t1, t2, t3]; omega
  rw [sumFinInt_congr hterm]
  simp only [sumFinInt_add, sumFinInt_sub]
  have s1 : sumFinInt n (fun w => ((G.adjNat u w * G.adjNat w v : Nat) : Int) * (b * b)) =
            (G.codeg u v : Int) * (b * b) := by
    rw [sumFinInt_mul_right, sumFinInt_ofNat, G.codeg_eq_sum_mul]
  have s2 : sumFinInt n (fun w => a * b * (G.adjNat u w : Int)) = a * b * (G.deg u : Int) := by
    rw [sumFinInt_mul_left, sumFinInt_ofNat, ← G.deg_eq_sum_adjNat]
  have s3 : sumFinInt n (fun w => a * b * (G.adjNat v w : Int)) = a * b * (G.deg v : Int) := by
    rw [sumFinInt_mul_left, sumFinInt_ofNat, ← G.deg_eq_sum_adjNat]
  have s4 : sumFinInt n (fun _ => a * a) = (a * a) * (n : Int) := by
    rw [sumFinInt_const, Int.mul_comm]
  rw [s1, s2, s3, s4]

/-- Exact sum `∑_{u,v} codeg(u,v) * deg(u) = walkCount 3`. -/
private theorem sum_codeg_mul_deg_left {n : Nat} (G : SymGraph n) :
    sumFinNat n (fun u => sumFinNat n (fun v => G.codeg u v * G.deg u)) = G.walkCount 3 := by
  rw [G.walkCount_three]
  rw [sumFinNat_congr (fun u => sumFinNat_congr (fun v => by rw [G.codeg_eq_sum_mul u v, ← sumFinNat_mul_right]))]
  rw [sumFinNat_congr (fun u => sumFinNat_comm n n (fun v w => G.adjNat u w * G.adjNat w v * G.deg u))]
  refine sumFinNat_congr (fun u => sumFinNat_congr (fun w => ?_))
  have h1 : sumFinNat n (fun v => G.adjNat u w * G.adjNat w v * G.deg u) =
            sumFinNat n (fun v => G.adjNat w v * (G.adjNat u w * G.deg u)) := by
    refine sumFinNat_congr (fun v => ?_)
    rw [Nat.mul_assoc, Nat.mul_comm (G.adjNat u w) (G.adjNat w v * G.deg u), Nat.mul_assoc]
    congr 1; exact Nat.mul_comm _ _
  rw [h1, sumFinNat_mul_right, ← G.deg_eq_sum_adjNat, Nat.mul_comm]

private theorem sum_codeg_mul_deg_right {n : Nat} (G : SymGraph n) :
    sumFinNat n (fun u => sumFinNat n (fun v => G.codeg u v * G.deg v)) = G.walkCount 3 := by
  rw [sumFinNat_comm]
  rw [sumFinNat_congr (fun v => sumFinNat_congr (fun u => by rw [G.codeg_symm u v]))]
  exact sum_codeg_mul_deg_left G

/-- Exact integer identity for `b^4 * tr((A - (a/b)J)^4)`. -/
private theorem traceB4_exact_int {n : Nat} (G : SymGraph n) (a b : Int) :
    sumFinInt n (fun u => sumFinInt n (fun v =>
      ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
      ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))) =
    (G.tracePow 4 : Int) * ((b * b) * (b * b)) -
    4 * a * (b * b * b) * (G.walkCount 3 : Int) +
    4 * (a * a) * (b * b) * (n : Int) * (G.walkCount 2 : Int) +
    2 * (a * a) * (b * b) * ((G.twiceEdges * G.twiceEdges : Nat) : Int) -
    4 * (a * a * a) * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) +
    ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int) := by
  let b2 := b * b
  let b3 := b2 * b
  let b4 := b2 * b2
  let a2 := a * a
  let a3 := a2 * a
  let a4 := a2 * a2
  -- Expand (C - U - V + N)^2 term-by-term:
  have hexp : ∀ u v : Fin n,
      ((G.codeg u v : Int) * b2 - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + a2 * (n : Int)) *
      ((G.codeg u v : Int) * b2 - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + a2 * (n : Int)) =
      ((G.codeg u v * G.codeg u v : Nat) : Int) * b4 -
      2 * a * b3 * ((G.codeg u v * G.deg u : Nat) : Int) -
      2 * a * b3 * ((G.codeg u v * G.deg v : Nat) : Int) +
      2 * a2 * b2 * (n : Int) * (G.codeg u v : Int) +
      a2 * b2 * ((G.deg u * G.deg u : Nat) : Int) +
      a2 * b2 * ((G.deg v * G.deg v : Nat) : Int) +
      2 * a2 * b2 * ((G.deg u : Int) * (G.deg v : Int)) -
      2 * a3 * b * (n : Int) * (G.deg u : Int) -
      2 * a3 * b * (n : Int) * (G.deg v : Int) +
      a4 * ((n * n : Nat) : Int) := by
    intro u v
    let c : Int := (G.codeg u v : Int)
    let du : Int := (G.deg u : Int)
    let dv : Int := (G.deg v : Int)
    let ni : Int := (n : Int)
    change (c * b2 - a * b * du - a * b * dv + a2 * ni) *
           (c * b2 - a * b * du - a * b * dv + a2 * ni) =
           ((G.codeg u v * G.codeg u v : Nat) : Int) * b4 -
           2 * a * b3 * ((G.codeg u v * G.deg u : Nat) : Int) -
           2 * a * b3 * ((G.codeg u v * G.deg v : Nat) : Int) +
           2 * a2 * b2 * ni * c +
           a2 * b2 * ((G.deg u * G.deg u : Nat) : Int) +
           a2 * b2 * ((G.deg v * G.deg v : Nat) : Int) +
           2 * a2 * b2 * (du * dv) -
           2 * a3 * b * ni * du -
           2 * a3 * b * ni * dv +
           a4 * ((n * n : Nat) : Int)
    simp only [Int.natCast_mul]
    have hquad : ∀ x y z w : Int,
        (x - y - z + w) * (x - y - z + w) =
        x * x - 2 * (x * y) - 2 * (x * z) + 2 * (x * w) +
        y * y + z * z + 2 * (y * z) - 2 * (y * w) - 2 * (z * w) + w * w := by
      intro x y z w
      rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm w x,
          Int.mul_comm z y, Int.mul_comm w y, Int.mul_comm w z]
      omega
    rw [hquad (c * b2) (a * b * du) (a * b * dv) (a2 * ni)]
    have t1 : (c * b2) * (c * b2) = c * c * b4 := by
      simp only [b4, Int.mul_assoc]; rw [Int.mul_left_comm b2 c b2]
    have t2 : 2 * ((c * b2) * (a * b * du)) = 2 * a * b3 * (c * du) := by
      simp only [b3, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm c b2, Int.mul_left_comm c a, Int.mul_left_comm b2 a]
      congr 1; congr 1
      rw [Int.mul_left_comm c b du]
    have t3 : 2 * ((c * b2) * (a * b * dv)) = 2 * a * b3 * (c * dv) := by
      simp only [b3, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm c b2, Int.mul_left_comm c a, Int.mul_left_comm b2 a]
      congr 1; congr 1
      rw [Int.mul_left_comm c b dv]
    have t4 : 2 * ((c * b2) * (a2 * ni)) = 2 * a2 * b2 * ni * c := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm c b2, Int.mul_left_comm c a2, Int.mul_left_comm b2 a2]
      congr 1; congr 1
      exact Int.mul_comm c ni
    have t5 : (a * b * du) * (a * b * du) = a2 * b2 * (du * du) := by
      simp only [a2, b2, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm du a, Int.mul_left_comm b a]
      congr 1; congr 1
      rw [Int.mul_left_comm du b du]
    have t6 : (a * b * dv) * (a * b * dv) = a2 * b2 * (dv * dv) := by
      simp only [a2, b2, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm dv a, Int.mul_left_comm b a]
      congr 1; congr 1
      rw [Int.mul_left_comm dv b dv]
    have t7 : 2 * ((a * b * du) * (a * b * dv)) = 2 * a2 * b2 * (du * dv) := by
      simp only [a2, b2, Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_left_comm du a, Int.mul_left_comm b a]
      congr 1; congr 1
      rw [Int.mul_left_comm du b dv]
    have t8 : 2 * ((a * b * du) * (a2 * ni)) = 2 * a3 * b * ni * du := by
      simp only [a3, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm du a2, Int.mul_left_comm b a2, Int.mul_left_comm a a2]
      congr 1; congr 1; congr 1
      exact Int.mul_comm du ni
    have t9 : 2 * ((a * b * dv) * (a2 * ni)) = 2 * a3 * b * ni * dv := by
      simp only [a3, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm dv a2, Int.mul_left_comm b a2, Int.mul_left_comm a a2]
      congr 1; congr 1; congr 1
      exact Int.mul_comm dv ni
    have t10 : (a2 * ni) * (a2 * ni) = a4 * (ni * ni) := by
      simp only [a4, Int.mul_assoc]; rw [Int.mul_left_comm ni a2 ni]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  rw [sumFinInt_congr (fun u => sumFinInt_congr (fun v => hexp u v))]
  simp only [sumFinInt_add, sumFinInt_sub]
  -- Evaluate each of the 10 double sums:
  have s1 : sumFinInt n (fun u => sumFinInt n (fun v => ((G.codeg u v * G.codeg u v : Nat) : Int) * b4)) =
            (G.tracePow 4 : Int) * b4 := by
    rw [sumFinInt_congr (fun u => sumFinInt_mul_right n b4 _), sumFinInt_mul_right]
    rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat, G.tracePow_four_eq_sum_codeg_sq]
  have s2 : sumFinInt n (fun u => sumFinInt n (fun v => 2 * a * b3 * ((G.codeg u v * G.deg u : Nat) : Int))) =
            2 * a * b3 * (G.walkCount 3 : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_mul_left n (2 * a * b3) _), sumFinInt_mul_left]
    rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat, sum_codeg_mul_deg_left]
  have s3 : sumFinInt n (fun u => sumFinInt n (fun v => 2 * a * b3 * ((G.codeg u v * G.deg v : Nat) : Int))) =
            2 * a * b3 * (G.walkCount 3 : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_mul_left n (2 * a * b3) _), sumFinInt_mul_left]
    rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat, sum_codeg_mul_deg_right]
  have s4 : sumFinInt n (fun u => sumFinInt n (fun v => 2 * a2 * b2 * (n : Int) * (G.codeg u v : Int))) =
            2 * a2 * b2 * (n : Int) * (G.walkCount 2 : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_mul_left n (2 * a2 * b2 * (n : Int)) _), sumFinInt_mul_left]
    rw [sumFinInt_congr (fun u => sumFinInt_ofNat n _), sumFinInt_ofNat, G.sum_codeg_eq_walkCount_two]
  have s5 : sumFinInt n (fun u => sumFinInt n (fun _ => a2 * b2 * ((G.deg u * G.deg u : Nat) : Int))) =
            a2 * b2 * (n : Int) * (G.walkCount 2 : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_const n _)]
    have hc : ∀ u : Fin n, (n : Int) * (a2 * b2 * ((G.deg u * G.deg u : Nat) : Int)) =
                           a2 * b2 * (n : Int) * ((G.deg u * G.deg u : Nat) : Int) := by
      intro u; simp only [Int.mul_assoc]; rw [Int.mul_left_comm (n : Int) a2, Int.mul_left_comm (n : Int) b2]
    rw [sumFinInt_congr hc, sumFinInt_mul_left, sumFinInt_ofNat, G.walkCount_two]
  have s6 : sumFinInt n (fun _ => sumFinInt n (fun v => a2 * b2 * ((G.deg v * G.deg v : Nat) : Int))) =
            a2 * b2 * (n : Int) * (G.walkCount 2 : Int) := by
    rw [sumFinInt_const, sumFinInt_mul_left, sumFinInt_ofNat, G.walkCount_two]
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (n : Int) a2, Int.mul_left_comm (n : Int) b2]
  have s7 : sumFinInt n (fun u => sumFinInt n (fun v => 2 * a2 * b2 * ((G.deg u : Int) * (G.deg v : Int)))) =
            2 * a2 * b2 * ((G.twiceEdges * G.twiceEdges : Nat) : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_mul_left n (2 * a2 * b2) _), sumFinInt_mul_left]
    rw [← sumFinInt_mul_sumFinInt, sumFinInt_ofNat, Int.natCast_mul]; rfl
  have s8 : sumFinInt n (fun u => sumFinInt n (fun _ => 2 * a3 * b * (n : Int) * (G.deg u : Int))) =
            2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) := by
    rw [sumFinInt_congr (fun u => sumFinInt_const n _)]
    have hc : ∀ u : Fin n, (n : Int) * (2 * a3 * b * (n : Int) * (G.deg u : Int)) =
                           2 * a3 * b * ((n * n : Nat) : Int) * (G.deg u : Int) := by
      intro u
      simp only [Int.natCast_mul, Int.mul_assoc]
      rw [Int.mul_left_comm (n : Int) 2, Int.mul_left_comm (n : Int) a3, Int.mul_left_comm (n : Int) b]
    rw [sumFinInt_congr hc, sumFinInt_mul_left, sumFinInt_ofNat]; rfl
  have s9 : sumFinInt n (fun _ => sumFinInt n (fun v => 2 * a3 * b * (n : Int) * (G.deg v : Int))) =
            2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) := by
    rw [sumFinInt_const, sumFinInt_mul_left, sumFinInt_ofNat]
    simp only [Int.natCast_mul, Int.mul_assoc]
    rw [Int.mul_left_comm (n : Int) 2, Int.mul_left_comm (n : Int) a3, Int.mul_left_comm (n : Int) b]
    rfl
  have s10 : sumFinInt n (fun _ => sumFinInt n (fun _ => a4 * ((n * n : Nat) : Int))) =
             a4 * ((n ^ 4 : Nat) : Int) := by
    rw [sumFinInt_congr (fun _ => sumFinInt_const n _), sumFinInt_const]
    have hn4 : (n ^ 4 : Nat) = n * n * (n * n) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hn4]
    simp only [Int.natCast_mul, Int.mul_assoc]
    rw [Int.mul_left_comm (n : Int) a4, Int.mul_left_comm (n : Int) a4]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  have h4w3 : 4 * a * b3 * (G.walkCount 3 : Int) =
              2 * a * b3 * (G.walkCount 3 : Int) + 2 * a * b3 * (G.walkCount 3 : Int) := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, Int.add_mul, Int.add_mul, Int.add_mul]
  have h4w2 : 4 * a2 * b2 * (n : Int) * (G.walkCount 2 : Int) =
              2 * a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
              a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
              a2 * b2 * (n : Int) * (G.walkCount 2 : Int) := by
    have h4 : (4 : Int) = 2 + 1 + 1 := rfl
    rw [h4]; simp only [Int.add_mul, Int.one_mul]
  have h4e : 4 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) =
             2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) +
             2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4]; simp only [Int.add_mul]
  rw [h4w3, h4w2, h4e]
  change (G.tracePow 4 : Int) * b4 - 2 * a * b3 * (G.walkCount 3 : Int) - 2 * a * b3 * (G.walkCount 3 : Int) +
         2 * a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
         a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
         a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
         2 * a2 * b2 * ((G.twiceEdges * G.twiceEdges : Nat) : Int) -
         2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) -
         2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) +
         a4 * ((n ^ 4 : Nat) : Int) =
         (G.tracePow 4 : Int) * b4 -
         (2 * a * b3 * (G.walkCount 3 : Int) + 2 * a * b3 * (G.walkCount 3 : Int)) +
         (2 * a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
          a2 * b2 * (n : Int) * (G.walkCount 2 : Int) +
          a2 * b2 * (n : Int) * (G.walkCount 2 : Int)) +
         2 * a2 * b2 * ((G.twiceEdges * G.twiceEdges : Nat) : Int) -
         (2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int) +
          2 * a3 * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int)) +
         a4 * ((n ^ 4 : Nat) : Int)
  omega

/-- Helper: bridge `centeredAdjSq G p u v` to fixed denominator `p.den * p.den`. -/
private theorem centeredAdjSq_eq_mkPos {n : Nat} (G : SymGraph n) (p : Q) (u v : Fin n) :
    Q.Eq (centeredAdjSq G p u v)
         (Q.mkPos ((G.codeg u v : Int) * ((p.den : Int) * (p.den : Int)) -
                   p.num * (p.den : Int) * (G.deg u : Int) -
                   p.num * (p.den : Int) * (G.deg v : Int) +
                   (p.num * p.num) * (n : Int))
                  (p.den * p.den) (Nat.mul_pos p.den_pos p.den_pos)) := by
  unfold centeredAdjSq centeredAdj
  have hD := p.den_pos
  have hD2 := Nat.mul_pos hD hD
  have hterm : ∀ w : Fin n,
      Q.Eq (Q.mul (Q.sub (Q.ofInt (G.adjInt u w)) p) (Q.sub (Q.ofInt (G.adjInt w v)) p))
           (Q.mkPos ((G.adjInt u w * (p.den : Int) - p.num) * (G.adjInt w v * (p.den : Int) - p.num))
                    (p.den * p.den) hD2) := by
    intro w
    have h1 : Q.Eq (Q.sub (Q.ofInt (G.adjInt u w)) p)
                   (Q.mkPos (G.adjInt u w * (p.den : Int) - p.num) p.den hD) :=
      Q.eq_trans (Q.sub_congr (q_ofInt_eq_mkPos _ p.den hD) (Q.eq_refl p)) (q_mkPos_sub _ _ p.den hD)
    have h2 : Q.Eq (Q.sub (Q.ofInt (G.adjInt w v)) p)
                   (Q.mkPos (G.adjInt w v * (p.den : Int) - p.num) p.den hD) :=
      Q.eq_trans (Q.sub_congr (q_ofInt_eq_mkPos _ p.den hD) (Q.eq_refl p)) (q_mkPos_sub _ _ p.den hD)
    exact Q.eq_trans (Q.mul_congr h1 h2) (q_mkPos_mul _ _ p.den p.den hD hD)
  refine Q.eq_trans (Q.sumFinQ_congr hterm) ?_
  refine Q.eq_trans (q_sumFinQ_mkPos n _ (p.den * p.den) hD2) ?_
  exact (q_mkPos_eq_iff _ _ _ hD2).mpr (centeredAdjSq_int G p.num (p.den : Int) u v)

/-- **THEOREM 3D — Exact Centered Fourth-Moment Trace Expansion (`cgw_trace_B4_exact`):**
    For EVERY finite symmetric graph `G` on `Fin n` and EVERY rational `p : Q`,
    `tr((A - pJ)^4) = tr(A^4) - 4 p w_3 + 4 p^2 n w_2 + 2 p^2 (2|E|)^2 - 4 p^3 n^2 (2|E|) + p^4 n^4`. -/
theorem cgw_trace_B4_exact {n : Nat} (G : SymGraph n) (p : Q) :
    Q.Eq (traceB4 G p)
         (Q.add
           (Q.sub
             (Q.add
               (Q.add
                 (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.mul (Q.ofNat 4) p) (Q.ofNat (G.walkCount 3))))
                 (Q.mul (Q.mul (Q.ofNat (4 * n)) (Q.pow p 2)) (Q.ofNat (G.walkCount 2))))
               (Q.mul (Q.mul (Q.ofNat 2) (Q.pow p 2)) (Q.ofNat (G.twiceEdges * G.twiceEdges))))
             (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) (Q.ofNat G.twiceEdges)))
           (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))) := by
  let a := p.num
  let D := p.den
  let b : Int := (D : Int)
  have hD : 0 < D := p.den_pos
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have hD4 : 0 < (D * D) * (D * D) := Nat.mul_pos hD2 hD2
  have hLHS : Q.Eq (traceB4 G p)
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))))
        ((D * D) * (D * D)) hD4) := by
    unfold traceB4
    have hsq : ∀ u v : Fin n,
        Q.Eq (Q.mul (centeredAdjSq G p u v) (centeredAdjSq G p u v))
             (Q.mkPos (((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
                       ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))
                      ((D * D) * (D * D)) hD4) := by
      intro u v
      have h := centeredAdjSq_eq_mkPos G p u v
      exact Q.eq_trans (Q.mul_congr h h) (q_mkPos_mul _ _ _ _ hD2 hD2)
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hsq u v))) ?_
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ _ hD4)) ?_
    exact q_sumFinQ_mkPos n _ _ hD4
  -- Convert each of the 6 RHS terms to denominator D^4:
  have hT1 : Q.Eq (Q.ofNat (G.tracePow 4))
      (Q.mkPos ((G.tracePow 4 : Int) * ((b * b) * (b * b))) ((D * D) * (D * D)) hD4) := by
    have h := q_ofNat_eq_mkPos (G.tracePow 4) ((D * D) * (D * D)) hD4
    simpa [b, Int.natCast_mul] using h
  have hT2 : Q.Eq (Q.mul (Q.mul (Q.ofNat 4) p) (Q.ofNat (G.walkCount 3)))
      (Q.mkPos (4 * a * (b * b * b) * (G.walkCount 3 : Int)) ((D * D) * (D * D)) hD4) := by
    have hraw : Q.Eq (Q.mul (Q.mul (Q.ofNat 4) p) (Q.ofNat (G.walkCount 3)))
        (Q.mkPos (4 * a * (G.walkCount 3 : Int)) D hD) :=
      Q.eq_trans (Q.mul_congr (q_ofNat_mul_mkPos 4 a D hD) (Q.eq_refl _))
        (q_mkPos_mul_ofNat (4 * a) D (G.walkCount 3) hD)
    have hD3 : 0 < (D * D) * D := Nat.mul_pos hD2 hD
    refine Q.eq_trans hraw (Q.eq_trans (q_mkPos_scale _ D ((D * D) * D) hD hD3) ?_)
    refine Q.eq_trans (q_mkPos_den_eq _ (Nat.mul_pos hD hD3) hD4 (by simp only [Nat.mul_assoc])) ?_
    apply (q_mkPos_eq_iff _ _ _ hD4).mpr
    simp only [b, Int.natCast_mul, Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_comm (G.walkCount 3 : Int)]
    simp only [Int.mul_assoc]
  have hT3 : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * n)) (Q.pow p 2)) (Q.ofNat (G.walkCount 2)))
      (Q.mkPos (4 * (a * a) * (b * b) * (n : Int) * (G.walkCount 2 : Int)) ((D * D) * (D * D)) hD4) := by
    have hp2 : Q.Eq (Q.pow p 2) (Q.mkPos (a * a) (D * D) hD2) :=
      Q.eq_trans (q_pow_two_eq_mul p) (q_mkPos_mul a a D D hD hD)
    have hraw : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * n)) (Q.pow p 2)) (Q.ofNat (G.walkCount 2)))
        (Q.mkPos (4 * (n : Int) * (a * a) * (G.walkCount 2 : Int)) (D * D) hD2) := by
      have h1 : Q.Eq (Q.mul (Q.ofNat (4 * n)) (Q.pow p 2)) (Q.mkPos (4 * (n : Int) * (a * a)) (D * D) hD2) := by
        refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp2) ?_
        have h := q_ofNat_mul_mkPos (4 * n) (a * a) (D * D) hD2
        simpa [Int.natCast_mul] using h
      exact Q.eq_trans (Q.mul_congr h1 (Q.eq_refl _)) (q_mkPos_mul_ofNat _ (D * D) (G.walkCount 2) hD2)
    refine Q.eq_trans hraw (Q.eq_trans (q_mkPos_scale _ (D * D) (D * D) hD2 hD2) ?_)
    apply (q_mkPos_eq_iff _ _ _ hD4).mpr
    simp only [b, Int.natCast_mul, Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm (n : Int) a, Int.mul_left_comm (n : Int) a]
    congr 1; congr 1
    rw [Int.mul_left_comm (n : Int) (G.walkCount 2 : Int)]
    rw [Int.mul_comm (G.walkCount 2 : Int) ((n : Int) * ((D : Int) * (D : Int)))]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (n : Int) (D : Int), Int.mul_left_comm (n : Int) (D : Int)]
  have hT4 : Q.Eq (Q.mul (Q.mul (Q.ofNat 2) (Q.pow p 2)) (Q.ofNat (G.twiceEdges * G.twiceEdges)))
      (Q.mkPos (2 * (a * a) * (b * b) * ((G.twiceEdges * G.twiceEdges : Nat) : Int)) ((D * D) * (D * D)) hD4) := by
    have hp2 : Q.Eq (Q.pow p 2) (Q.mkPos (a * a) (D * D) hD2) :=
      Q.eq_trans (q_pow_two_eq_mul p) (q_mkPos_mul a a D D hD hD)
    have hraw : Q.Eq (Q.mul (Q.mul (Q.ofNat 2) (Q.pow p 2)) (Q.ofNat (G.twiceEdges * G.twiceEdges)))
        (Q.mkPos (2 * (a * a) * ((G.twiceEdges * G.twiceEdges : Nat) : Int)) (D * D) hD2) := by
      have h1 := Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp2) (q_ofNat_mul_mkPos 2 (a * a) (D * D) hD2)
      exact Q.eq_trans (Q.mul_congr h1 (Q.eq_refl _)) (q_mkPos_mul_ofNat _ (D * D) (G.twiceEdges * G.twiceEdges) hD2)
    refine Q.eq_trans hraw (Q.eq_trans (q_mkPos_scale _ (D * D) (D * D) hD2 hD2) ?_)
    apply (q_mkPos_eq_iff _ _ _ hD4).mpr
    simp only [b, Int.natCast_mul, Int.mul_assoc]
    congr 1; congr 1; congr 1
    rw [Int.mul_left_comm (G.twiceEdges : Int) (D : Int), Int.mul_left_comm (G.twiceEdges : Int) (D : Int)]
    congr 1
    rw [Int.mul_comm (G.twiceEdges : Int) (D : Int), Int.mul_left_comm (G.twiceEdges : Int) (D : Int)]
  have hT5 : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) (Q.ofNat G.twiceEdges))
      (Q.mkPos (4 * (a * a * a) * b * ((n * n : Nat) : Int) * (G.twiceEdges : Int)) ((D * D) * (D * D)) hD4) := by
    have hp2 : Q.Eq (Q.pow p 2) (Q.mkPos (a * a) (D * D) hD2) :=
      Q.eq_trans (q_pow_two_eq_mul p) (q_mkPos_mul a a D D hD hD)
    have hp3 : Q.Eq (Q.pow p 3) (Q.mkPos (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
      show Q.Eq (Q.mul (Q.pow p 2) p) _
      exact Q.eq_trans (Q.mul_congr hp2 (Q.eq_refl p)) (q_mkPos_mul (a * a) a (D * D) D hD2 hD)
    have hraw : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3)) (Q.ofNat G.twiceEdges))
        (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a) * (G.twiceEdges : Int)) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
      have h1 : Q.Eq (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                     (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a)) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
        refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp3) ?_
        have h := q_ofNat_mul_mkPos (4 * (n * n)) (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)
        simpa [Int.natCast_mul] using h
      exact Q.eq_trans (Q.mul_congr h1 (Q.eq_refl _)) (q_mkPos_mul_ofNat _ ((D * D) * D) G.twiceEdges (Nat.mul_pos hD2 hD))
    refine Q.eq_trans hraw (Q.eq_trans (q_mkPos_scale _ ((D * D) * D) D (Nat.mul_pos hD2 hD) hD) ?_)
    refine Q.eq_trans (q_mkPos_den_eq _ _ hD4 (Nat.mul_assoc (D * D) D D)) ?_
    apply (q_mkPos_eq_iff _ _ _ hD4).mpr
    simp only [b, Int.natCast_mul, Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm (n : Int) a, Int.mul_left_comm (n : Int) a, Int.mul_left_comm (n : Int) a]
    rw [Int.mul_left_comm (n : Int) a, Int.mul_left_comm (n : Int) a, Int.mul_left_comm (n : Int) a]
    congr 1; congr 1; congr 1
    rw [Int.mul_comm (G.twiceEdges : Int) (D : Int)]
    rw [Int.mul_left_comm (n : Int) (D : Int), Int.mul_left_comm (n : Int) (D : Int)]
  have hT6 : Q.Eq (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))
      (Q.mkPos (((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) ((D * D) * (D * D)) hD4) := by
    have hp4 : Q.Eq (Q.pow p 4) (Q.mkPos ((a * a) * (a * a)) ((D * D) * (D * D)) hD4) := by
      refine Q.eq_trans (q_pow_four_eq_sq_sq p) ?_
      exact Q.eq_trans (Q.mul_congr (q_mkPos_mul a a D D hD hD) (q_mkPos_mul a a D D hD hD))
        (q_mkPos_mul _ _ _ _ hD2 hD2)
    exact Q.eq_trans (Q.mul_congr hp4 (Q.eq_refl _)) (q_mkPos_mul_ofNat _ ((D * D) * (D * D)) (n ^ 4) hD4)
  -- Combine all 6 RHS terms over denominator D^4:
  have h12 := Q.eq_trans (Q.sub_congr hT1 hT2) (q_mkPos_sub _ _ _ hD4)
  have h123 := Q.eq_trans (Q.add_congr h12 hT3) (q_mkPos_add _ _ _ hD4)
  have h1234 := Q.eq_trans (Q.add_congr h123 hT4) (q_mkPos_add _ _ _ hD4)
  have h12345 := Q.eq_trans (Q.sub_congr h1234 hT5) (q_mkPos_sub _ _ _ hD4)
  have hRHS := Q.eq_trans (Q.add_congr h12345 hT6) (q_mkPos_add _ _ _ hD4)
  refine Q.eq_trans hLHS (Q.eq_trans ?_ (Q.eq_symm hRHS))
  exact (q_mkPos_eq_iff _ _ _ hD4).mpr (traceB4_exact_int G a b)

/-- Key unconditional inequality: `tr(B^4) ≤ 3 * (codegVar + 2 n p^2 degVar)`.
    Proof: `(B^2)_{uv} = (codeg(u,v) - p^2 n) - p(d(u) - pn) - p(d(v) - pn)` and `(x+y+z)^2 ≤ 3(x^2+y^2+z^2)`. -/
theorem traceB4_le_three_combined_variance {n : Nat} (G : SymGraph n) (p : Q) :
    Q.Le (traceB4 G p)
         (Q.mul (Q.ofNat 3) (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))) := by
  let a := p.num
  let D := p.den
  let b : Int := (D : Int)
  have hD : 0 < D := p.den_pos
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have hD4 : 0 < (D * D) * (D * D) := Nat.mul_pos hD2 hD2
  have h3sq : ∀ x y z : Int, (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
    intro x y z
    have hnn : 0 ≤ (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) :=
      Int.add_nonneg (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _)
    have hid : (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) =
               3 * (x * x + y * y + z * z) - (x + y + z) * (x + y + z) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      rw [Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm z x]
      omega
    omega
  -- Pointwise bound on (B^2)_{uv}^2:
  have hpt : ∀ u v : Fin n,
      ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
      ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) ≤
      3 * (((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
           ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) +
           (a * a) * (((G.deg u : Int) * b - a * (n : Int)) * ((G.deg u : Int) * b - a * (n : Int))) +
           (a * a) * (((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int)))) := by
    intro u v
    let x : Int := (G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)
    let y : Int := -(a * ((G.deg u : Int) * b - a * (n : Int)))
    let z : Int := -(a * ((G.deg v : Int) * b - a * (n : Int)))
    have hsplit : (G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int) =
                  x + y + z := by
      simp only [x, y, z, Int.mul_sub]
      have e1 : a * ((G.deg u : Int) * b) = a * b * (G.deg u : Int) := by
        rw [Int.mul_comm (G.deg u : Int) b, Int.mul_assoc]
      have e2 : a * ((G.deg v : Int) * b) = a * b * (G.deg v : Int) := by
        rw [Int.mul_comm (G.deg v : Int) b, Int.mul_assoc]
      have e3 : a * (a * (n : Int)) = (a * a) * (n : Int) := (Int.mul_assoc a a (n : Int)).symm
      rw [e1, e2, e3]; omega
    have hy2 : y * y = (a * a) * (((G.deg u : Int) * b - a * (n : Int)) * ((G.deg u : Int) * b - a * (n : Int))) := by
      simp only [y, Int.neg_mul_neg, Int.mul_assoc]
      rw [Int.mul_left_comm ((G.deg u : Int) * b - a * (n : Int)) a]
    have hz2 : z * z = (a * a) * (((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) := by
      simp only [z, Int.neg_mul_neg, Int.mul_assoc]
      rw [Int.mul_left_comm ((G.deg v : Int) * b - a * (n : Int)) a]
    rw [hsplit, ← hy2, ← hz2]
    exact h3sq x y z
  have hsum_int :
      sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))) ≤
      3 * (sumFinInt n (fun u => sumFinInt n (fun v =>
             ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
             ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)))) +
           2 * (n : Int) * (a * a) *
             sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int)))) := by
    have hle := sumFinInt_le (fun u => sumFinInt_le (fun v => hpt u v))
    rw [sumFinInt_congr (fun u => sumFinInt_mul_left n 3 _), sumFinInt_mul_left] at hle
    simp only [sumFinInt_add] at hle
    have hdu : sumFinInt n (fun u => sumFinInt n (fun _ =>
                 (a * a) * (((G.deg u : Int) * b - a * (n : Int)) * ((G.deg u : Int) * b - a * (n : Int))))) =
               (n : Int) * (a * a) * sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) := by
      rw [sumFinInt_congr (fun u => sumFinInt_const n _)]
      rw [sumFinInt_congr (fun u => (Int.mul_assoc (n : Int) (a * a) _).symm)]
      exact sumFinInt_mul_left n ((n : Int) * (a * a)) _
    have hdv : sumFinInt n (fun _ => sumFinInt n (fun v =>
                 (a * a) * (((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))))) =
               (n : Int) * (a * a) * sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) := by
      rw [sumFinInt_const, sumFinInt_mul_left, ← Int.mul_assoc]
    rw [hdu, hdv] at hle
    have h2n : 2 * (n : Int) * (a * a) *
                 sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) =
               (n : Int) * (a * a) *
                 sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) +
               (n : Int) * (a * a) *
                 sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))) := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2]; simp only [Int.add_mul, Int.one_mul]
    rw [h2n]
    omega
  -- Lift to Q using exact D^4 bridges:
  have hLHS : Q.Eq (traceB4 G p)
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))))
        ((D * D) * (D * D)) hD4) := by
    unfold traceB4
    have hsq : ∀ u v : Fin n,
        Q.Eq (Q.mul (centeredAdjSq G p u v) (centeredAdjSq G p u v))
             (Q.mkPos (((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)) *
                       ((G.codeg u v : Int) * (b * b) - a * b * (G.deg u : Int) - a * b * (G.deg v : Int) + (a * a) * (n : Int)))
                      ((D * D) * (D * D)) hD4) := by
      intro u v
      have h := centeredAdjSq_eq_mkPos G p u v
      exact Q.eq_trans (Q.mul_congr h h) (q_mkPos_mul _ _ _ _ hD2 hD2)
    exact Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hsq u v)))
      (Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ _ hD4)) (q_sumFinQ_mkPos n _ _ hD4))
  have hRHS : Q.Eq (Q.mul (Q.ofNat 3) (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p))))
      (Q.mkPos (3 * (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
        ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)))) +
        2 * (n : Int) * (a * a) *
          sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int)))))
        ((D * D) * (D * D)) hD4) := by
    have hcomb : Q.Eq (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))
        (Q.mkPos (((G.tracePow 4 : Int) * ((b * b) * (b * b)) - ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) +
                  4 * ((n * n : Nat) : Int) * (a * a * a) *
                    (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b))
          ((D * D) * (D * D)) hD4) := by
      refine Q.eq_trans (codegree_variance_exact G p) ?_
      have hp4 : Q.Eq (Q.pow p 4) (Q.mkPos ((a * a) * (a * a)) ((D * D) * (D * D)) hD4) := by
        refine Q.eq_trans (q_pow_four_eq_sq_sq p) ?_
        exact Q.eq_trans (Q.mul_congr (q_mkPos_mul a a D D hD hD) (q_mkPos_mul a a D D hD hD))
          (q_mkPos_mul _ _ _ _ hD2 hD2)
      have hp2 : Q.Eq (Q.pow p 2) (Q.mkPos (a * a) (D * D) hD2) :=
        Q.eq_trans (q_pow_two_eq_mul p) (q_mkPos_mul a a D D hD hD)
      have hp3 : Q.Eq (Q.pow p 3) (Q.mkPos (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
        show Q.Eq (Q.mul (Q.pow p 2) p) _
        exact Q.eq_trans (Q.mul_congr hp2 (Q.eq_refl p)) (q_mkPos_mul (a * a) a (D * D) D hD2 hD)
      have hR1 : Q.Eq (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
          (Q.mkPos ((G.tracePow 4 : Int) * ((b * b) * (b * b)) - ((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int))
            ((D * D) * (D * D)) hD4) := by
        have h1 : Q.Eq (Q.ofNat (G.tracePow 4)) (Q.mkPos ((G.tracePow 4 : Int) * ((b * b) * (b * b))) ((D * D) * (D * D)) hD4) := by
          have h := q_ofNat_eq_mkPos (G.tracePow 4) ((D * D) * (D * D)) hD4
          simpa [b, Int.natCast_mul] using h
        have h2 : Q.Eq (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))
                       (Q.mkPos (((a * a) * (a * a)) * ((n ^ 4 : Nat) : Int)) ((D * D) * (D * D)) hD4) :=
          Q.eq_trans (Q.mul_congr hp4 (Q.eq_refl _)) (q_mkPos_mul_ofNat _ ((D * D) * (D * D)) (n ^ 4) hD4)
        exact Q.eq_trans (Q.sub_congr h1 h2) (q_mkPos_sub _ _ _ hD4)
      have hR2 : Q.Eq (Q.mul (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                             (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)))
          (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a) * (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b))
            ((D * D) * (D * D)) hD4) := by
        have h3 : Q.Eq (Q.mul (Q.ofNat (4 * (n * n))) (Q.pow p 3))
                       (Q.mkPos (4 * ((n * n : Nat) : Int) * (a * a * a)) ((D * D) * D) (Nat.mul_pos hD2 hD)) := by
          refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) hp3) ?_
          have h := q_ofNat_mul_mkPos (4 * (n * n)) (a * a * a) ((D * D) * D) (Nat.mul_pos hD2 hD)
          simpa [Int.natCast_mul] using h
        have h4 : Q.Eq (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges))
                       (Q.mkPos (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b) D hD) := by
          have h4a : Q.Eq (Q.mul p (Q.ofNat (n * n))) (Q.mkPos (a * ((n * n : Nat) : Int)) D hD) :=
            q_mkPos_mul_ofNat a D (n * n) hD
          exact Q.eq_trans (Q.sub_congr h4a (q_ofNat_eq_mkPos G.twiceEdges D hD)) (q_mkPos_sub _ _ D hD)
        refine Q.eq_trans (Q.mul_congr h3 h4) ?_
        have hmul := q_mkPos_mul (4 * ((n * n : Nat) : Int) * (a * a * a))
          (a * ((n * n : Nat) : Int) - (G.twiceEdges : Int) * b) ((D * D) * D) D (Nat.mul_pos hD2 hD) hD
        exact Q.eq_trans hmul (q_mkPos_den_eq _ _ hD4 (Nat.mul_assoc (D * D) D D))
      exact Q.eq_trans (Q.add_congr hR1 hR2) (q_mkPos_add _ _ _ hD4)
    have hcomb2 : Q.Eq (Q.add (codegVar G p) (Q.mul (Q.mul (Q.ofNat (2 * n)) (Q.pow p 2)) (degVar G p)))
        (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
          ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)) *
          ((G.codeg u v : Int) * (b * b) - (a * a) * (n : Int)))) +
          2 * (n : Int) * (a * a) *
            sumFinInt n (fun v => ((G.deg v : Int) * b - a * (n : Int)) * ((G.deg v : Int) * b - a * (n : Int))))
          ((D * D) * (D * D)) hD4) :=
      Q.eq_trans hcomb ((q_mkPos_eq_iff _ _ _ hD4).mpr (codegree_variance_exact_int G a b).symm)
    exact Q.eq_trans (Q.mul_congr (Q.eq_refl _) hcomb2) (q_ofNat_mul_mkPos 3 _ ((D * D) * (D * D)) hD4)
  exact q_le_of_eq_left hLHS (q_le_of_eq_right ((q_mkPos_le_iff _ _ _ hD4).mpr hsum_int) (Q.eq_symm hRHS))

/-! ### 5. Eigenvalue-Free Schatten-4 to Discrepancy (`cgw_trace_B4_to_discrepancy`, `cgw_c4_to_bipartite_discrepancy`, `cgw_c4_to_discrepancy`) -/

/-- Exact indicator representation of `discBip`: `discBip G p S T = ∑_{u,v} 1_S(u) 1_T(v) B(u, v)`. -/
theorem discBip_eq_sum_centeredAdj {n : Nat} (G : SymGraph n) (p : Q) (S T : Fin n → Bool) :
    Q.Eq (discBip G p S T)
         (Q.sumFinQ n (fun u => Q.sumFinQ n (fun v =>
           if S u && T v then centeredAdj G p u v else Q.zero))) := by
  unfold discBip edgesBetween centeredAdj
  have hD := p.den_pos
  have h1 : Q.Eq (Q.ofNat (sumFinNat n (fun u => sumFinNat n (fun v => if S u && T v then G.adjNat u v else 0))))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        if S u && T v then G.adjInt u v * (p.den : Int) else 0))) p.den hD) := by
    refine Q.eq_trans (q_ofNat_eq_mkPos _ p.den hD) ?_
    apply (q_mkPos_eq_iff _ _ p.den hD).mpr
    rw [← sumFinInt_ofNat, sumFinInt_congr (fun u => (sumFinInt_ofNat n _).symm)]
    rw [← sumFinInt_mul_right, sumFinInt_congr (fun u => (sumFinInt_mul_right n (p.den : Int) _).symm)]
    refine sumFinInt_congr (fun u => sumFinInt_congr (fun v => ?_))
    cases hst : S u && T v with
    | false => simp
    | true =>
      simp only [ite_true]
      unfold SymGraph.adjInt SymGraph.adjNat
      cases G.adj u v <;> simp
  have h2 : Q.Eq (Q.mul p (Q.ofNat (countFin n S * countFin n T)))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v => if S u && T v then p.num else 0))) p.den hD) := by
    have hmul : Q.Eq (Q.mul p (Q.ofNat (countFin n S * countFin n T)))
                     (Q.mkPos (p.num * ((countFin n S * countFin n T : Nat) : Int)) p.den hD) :=
      q_mkPos_mul_ofNat p.num p.den (countFin n S * countFin n T) hD
    refine Q.eq_trans hmul ((q_mkPos_eq_iff _ _ p.den hD).mpr ?_)
    have hcnt : ((countFin n S * countFin n T : Nat) : Int) =
                sumFinInt n (fun u => sumFinInt n (fun v => if S u && T v then (1 : Int) else 0)) := by
      unfold countFin
      rw [Int.natCast_mul, ← sumFinInt_ofNat, ← sumFinInt_ofNat, sumFinInt_mul_sumFinInt]
      refine sumFinInt_congr (fun u => sumFinInt_congr (fun v => ?_))
      cases S u <;> cases T v <;> simp
    rw [hcnt, ← sumFinInt_mul_left]
    refine sumFinInt_congr (fun u => ?_)
    rw [← sumFinInt_mul_left]
    refine sumFinInt_congr (fun v => ?_)
    cases S u && T v <;> simp
  have hLHS : Q.Eq (Q.sub (Q.ofNat (sumFinNat n (fun u => sumFinNat n (fun v => if S u && T v then G.adjNat u v else 0))))
                          (Q.mul p (Q.ofNat (countFin n S * countFin n T))))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        if S u && T v then G.adjInt u v * (p.den : Int) - p.num else 0))) p.den hD) := by
    refine Q.eq_trans (Q.sub_congr h1 h2) (Q.eq_trans (q_mkPos_sub _ _ p.den hD) ?_)
    apply (q_mkPos_eq_iff _ _ p.den hD).mpr
    rw [← sumFinInt_sub]
    refine sumFinInt_congr (fun u => ?_)
    rw [← sumFinInt_sub]
    refine sumFinInt_congr (fun v => ?_)
    cases S u && T v <;> simp
  have hRHS : Q.Eq (Q.sumFinQ n (fun u => Q.sumFinQ n (fun v =>
        if S u && T v then Q.sub (Q.ofInt (G.adjInt u v)) p else Q.zero)))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        if S u && T v then G.adjInt u v * (p.den : Int) - p.num else 0))) p.den hD) := by
    have hpt : ∀ u v : Fin n,
        Q.Eq (if S u && T v then Q.sub (Q.ofInt (G.adjInt u v)) p else Q.zero)
             (Q.mkPos (if S u && T v then G.adjInt u v * (p.den : Int) - p.num else 0) p.den hD) := by
      intro u v
      cases hst : S u && T v with
      | false => unfold Q.Eq Q.zero Q.ofInt Q.mkPos; simp
      | true =>
        simp only [ite_true]
        exact Q.eq_trans (Q.sub_congr (q_ofInt_eq_mkPos _ p.den hD) (Q.eq_refl p)) (q_mkPos_sub _ _ p.den hD)
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hpt u v))) ?_
    exact Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ p.den hD)) (q_sumFinQ_mkPos n _ p.den hD)
  exact Q.eq_trans hLHS (Q.eq_symm hRHS)

/-- **THEOREM 3E — Eigenvalue-Free Schatten-4 to Bilinear Discrepancy (`cgw_trace_B4_to_discrepancy`):**
    For EVERY finite symmetric graph `G`, EVERY rational `p : Q`, and ALL vertex subsets `S, T`:
    `(e(S, T) - p |S| |T|)^4 ≤ |S|^2 |T|^2 tr((A - pJ)^4)`.
    Proof uses ONLY two finite Cauchy–Schwarz steps (ZERO eigenvalues, ZERO reals!). -/
theorem cgw_trace_B4_to_discrepancy {n : Nat} (G : SymGraph n) (p : Q) (S T : Fin n → Bool) :
    Q.Le (Q.pow (discBip G p S T) 4)
         (Q.mul (Q.ofNat ((countFin n S * countFin n S) * (countFin n T * countFin n T))) (traceB4 G p)) := by
  let a := p.num
  let D := p.den
  let b : Int := (D : Int)
  have hD : 0 < D := p.den_pos
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have hD4 : 0 < (D * D) * (D * D) := Nat.mul_pos hD2 hD2
  let M : Fin n → Fin n → Int := fun u v => G.adjInt u v * b - a
  let M2 : Fin n → Fin n → Int := fun u v => sumFinInt n (fun w => M u w * M w v)
  let iS : Fin n → Int := fun u => if S u then 1 else 0
  let iT : Fin n → Int := fun v => if T v then 1 else 0
  have hMsym : ∀ u v, M u v = M v u := by
    intro u v; simp only [M, SymGraph.adjInt]; rw [G.symm u v]
  let discInt : Int := sumFinInt n (fun u => sumFinInt n (fun v => iS u * (iT v * M u v)))
  -- Step 1: Cauchy-Schwarz over u ∈ Fin n:
  -- discInt^2 ≤ |S| * ∑_u (∑_v iT v * M u v)^2 = |S| * ∑_{v,w} iT v * iT w * M2 v w
  have hstep1 : discInt * discInt ≤
      (countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) := by
    have hcs1 := cauchy_schwarz_int n iS (fun u => sumFinInt n (fun v => iT v * M u v))
    have hL : sumFinInt n (fun u => iS u * sumFinInt n (fun v => iT v * M u v)) = discInt := by
      unfold discInt
      exact sumFinInt_congr (fun u => (sumFinInt_mul_left n (iS u) _).symm)
    have hS : sumFinInt n (fun u => iS u * iS u) = (countFin n S : Int) := by
      unfold countFin
      rw [← sumFinInt_ofNat]
      refine sumFinInt_congr (fun u => ?_)
      simp only [iS]; cases S u <;> rfl
    have hR : sumFinInt n (fun u =>
                sumFinInt n (fun v => iT v * M u v) * sumFinInt n (fun w => iT w * M u w)) =
              sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) := by
      rw [sumFinInt_congr (fun u => sumFinInt_mul_sumFinInt n n (fun v => iT v * M u v) (fun w => iT w * M u w))]
      rw [sumFinInt_comm]
      refine sumFinInt_congr (fun v => ?_)
      rw [sumFinInt_comm]
      refine sumFinInt_congr (fun w => ?_)
      unfold M2
      rw [← sumFinInt_mul_left]
      refine sumFinInt_congr (fun u => ?_)
      rw [hMsym u v]
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm (M v u) (iT w) (M u w)]
    rw [hL, hS, hR] at hcs1
    exact hcs1
  -- Step 2: Cauchy-Schwarz over (v, w) ∈ Fin n × Fin n:
  -- (∑_{v,w} (iT v * iT w) * M2 v w)^2 ≤ |T|^2 * ∑_{v,w} M2 v w^2
  have hstep2 :
      sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) *
      sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) ≤
      ((countFin n T * countFin n T : Nat) : Int) *
      sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w)) := by
    have hcs2 := cauchy_schwarz_int2 n (fun v w => iT v * iT w) M2
    have hT2 : sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * (iT v * iT w))) =
               ((countFin n T * countFin n T : Nat) : Int) := by
      have hterm : ∀ v w : Fin n, (iT v * iT w) * (iT v * iT w) = iT v * iT w := by
        intro v w; simp only [iT]; cases T v <;> cases T w <;> rfl
      rw [sumFinInt_congr (fun v => sumFinInt_congr (fun w => hterm v w))]
      rw [← sumFinInt_mul_sumFinInt]
      have hT : sumFinInt n iT = (countFin n T : Int) := by
        unfold countFin; rw [← sumFinInt_ofNat]
        exact sumFinInt_congr (fun v => by simp only [iT]; cases T v <;> rfl)
      rw [hT, Int.natCast_mul]
    rw [hT2] at hcs2
    exact hcs2
  -- Combine Steps 1 and 2: discInt^4 ≤ |S|^2 * |T|^2 * ∑ M2^2
  have hcomb : (discInt * discInt) * (discInt * discInt) ≤
      (((countFin n S * countFin n S) * (countFin n T * countFin n T) : Nat) : Int) *
      sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w)) := by
    have hnn_d2 : 0 ≤ discInt * discInt := int_sq_nonneg discInt
    have hnn_r1 : 0 ≤ (countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) :=
      Int.le_trans hnn_d2 hstep1
    have hsq1 : (discInt * discInt) * (discInt * discInt) ≤
        ((countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w))) *
        ((countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w))) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hstep1 hnn_d2)
                   (Int.mul_le_mul_of_nonneg_right hstep1 hnn_r1)
    have hrearr : ((countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w))) *
                  ((countFin n S : Int) * sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w))) =
                  ((countFin n S * countFin n S : Nat) : Int) *
                  (sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w)) *
                   sumFinInt n (fun v => sumFinInt n (fun w => (iT v * iT w) * M2 v w))) := by
      simp only [Int.natCast_mul, Int.mul_assoc]
      congr 1
      rw [Int.mul_left_comm _ (countFin n S : Int)]
    rw [hrearr] at hsq1
    have hnn_S2 : 0 ≤ ((countFin n S * countFin n S : Nat) : Int) := Int.natCast_nonneg _
    have hmul2 := Int.mul_le_mul_of_nonneg_left hstep2 hnn_S2
    have hrhs2 : ((countFin n S * countFin n S : Nat) : Int) *
                 (((countFin n T * countFin n T : Nat) : Int) *
                  sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w))) =
                 (((countFin n S * countFin n S) * (countFin n T * countFin n T) : Nat) : Int) *
                 sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w)) := by
      rw [← Int.mul_assoc, ← Int.natCast_mul]
    rw [hrhs2] at hmul2
    exact Int.le_trans hsq1 hmul2
  -- Bridge LHS and RHS to Q over denominator D^4:
  have hdisc_mk : Q.Eq (discBip G p S T) (Q.mkPos discInt D hD) := by
    refine Q.eq_trans (discBip_eq_sum_centeredAdj G p S T) ?_
    have hpt : ∀ u v : Fin n,
        Q.Eq (if S u && T v then centeredAdj G p u v else Q.zero)
             (Q.mkPos (iS u * (iT v * M u v)) D hD) := by
      intro u v
      simp only [iS, iT, M, centeredAdj]
      cases hSu : S u <;> cases hTv : T v <;> simp
      · unfold Q.Eq Q.zero Q.ofInt Q.mkPos; simp
      · unfold Q.Eq Q.zero Q.ofInt Q.mkPos; simp
      · unfold Q.Eq Q.zero Q.ofInt Q.mkPos; simp
      · exact Q.eq_trans (Q.sub_congr (q_ofInt_eq_mkPos _ D hD) (Q.eq_refl p)) (q_mkPos_sub _ _ D hD)
    refine Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hpt u v))) ?_
    exact Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ D hD)) (q_sumFinQ_mkPos n _ D hD)
  have hLHS : Q.Eq (Q.pow (discBip G p S T) 4) (Q.mkPos ((discInt * discInt) * (discInt * discInt)) ((D * D) * (D * D)) hD4) := by
    refine Q.eq_trans (q_pow_four_eq_sq_sq _) ?_
    have hsq : Q.Eq (Q.mul (discBip G p S T) (discBip G p S T)) (Q.mkPos (discInt * discInt) (D * D) hD2) :=
      Q.eq_trans (Q.mul_congr hdisc_mk hdisc_mk) (q_mkPos_mul _ _ D D hD hD)
    exact Q.eq_trans (Q.mul_congr hsq hsq) (q_mkPos_mul _ _ _ _ hD2 hD2)
  have htr_mk : Q.Eq (traceB4 G p)
      (Q.mkPos (sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w))) ((D * D) * (D * D)) hD4) := by
    unfold traceB4
    have hsq : ∀ v w : Fin n,
        Q.Eq (Q.mul (centeredAdjSq G p v w) (centeredAdjSq G p v w))
             (Q.mkPos (M2 v w * M2 v w) ((D * D) * (D * D)) hD4) := by
      intro v w
      have h1 : Q.Eq (centeredAdjSq G p v w) (Q.mkPos (M2 v w) (D * D) hD2) := by
        refine Q.eq_trans (centeredAdjSq_eq_mkPos G p v w) ?_
        exact (q_mkPos_eq_iff _ _ _ hD2).mpr (centeredAdjSq_int G a b v w).symm
      exact Q.eq_trans (Q.mul_congr h1 h1) (q_mkPos_mul _ _ _ _ hD2 hD2)
    exact Q.eq_trans (Q.sumFinQ_congr (fun v => Q.sumFinQ_congr (fun w => hsq v w)))
      (Q.eq_trans (Q.sumFinQ_congr (fun v => q_sumFinQ_mkPos n _ _ hD4)) (q_sumFinQ_mkPos n _ _ hD4))
  have hRHS : Q.Eq (Q.mul (Q.ofNat ((countFin n S * countFin n S) * (countFin n T * countFin n T))) (traceB4 G p))
      (Q.mkPos ((((countFin n S * countFin n S) * (countFin n T * countFin n T) : Nat) : Int) *
                sumFinInt n (fun v => sumFinInt n (fun w => M2 v w * M2 v w)))
               ((D * D) * (D * D)) hD4) :=
    Q.eq_trans (Q.mul_congr (Q.eq_refl _) htr_mk) (q_ofNat_mul_mkPos _ _ ((D * D) * (D * D)) hD4)
  exact q_le_of_eq_left hLHS (q_le_of_eq_right ((q_mkPos_le_iff _ _ _ hD4).mpr hcomb) (Q.eq_symm hRHS))

/-- **THEOREM 3F — CGW `P_2 ⇒ P_4^{bip}` (`cgw_c4_to_bipartite_discrepancy`):**
    If `0 ≤ p`, `p n^2 - 2|E| ≤ δ n^2`, and `tr(A^4) ≤ (p^4 + ε) n^4`, then for ALL `S, T`:
    `(e(S, T) - p |S| |T|)^4 ≤ 3 (ε + 4 p^3 δ) |S|^2 |T|^2 n^4`. -/
theorem cgw_c4_to_bipartite_discrepancy {n : Nat} (G : SymGraph n) (p ε δ : Q)
    (hp : Q.Le Q.zero p)
    (he : Q.Le (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)) (Q.mul δ (Q.ofNat (n * n))))
    (hc4 : Q.Le (Q.ofNat (G.tracePow 4)) (Q.mul (Q.add (Q.pow p 4) ε) (Q.ofNat (n ^ 4))))
    (S T : Fin n → Bool) :
    Q.Le (Q.pow (discBip G p S T) 4)
         (Q.mul (Q.ofNat ((countFin n S * countFin n S) * (countFin n T * countFin n T)))
                (Q.mul (Q.mul (Q.ofNat 3) (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ)))
                       (Q.ofNat (n ^ 4)))) := by
  have hB4 := cgw_trace_B4_to_discrepancy G p S T
  have htr : Q.Le (traceB4 G p)
      (Q.mul (Q.mul (Q.ofNat 3) (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ))) (Q.ofNat (n ^ 4))) := by
    have h1 := traceB4_le_three_combined_variance G p
    have h2 := Q.mul_le_mul_of_nonneg_left (q_ofNat_nonneg 3) (cgw_c4_to_combined_variance G p ε δ hp he hc4)
    exact Q.le_trans h1 (q_le_of_eq_right h2 (Q.eq_symm (Q.mul_assoc (Q.ofNat 3) _ (Q.ofNat (n ^ 4)))))
  exact Q.le_trans hB4 (Q.mul_le_mul_of_nonneg_left (q_ofNat_nonneg _) htr)

/-- **THEOREM 3G — CGW `P_2 ⇒ P_4` (`cgw_c4_to_discrepancy`):**
    If `0 ≤ p`, `p n^2 - 2|E| ≤ δ n^2`, and `tr(A^4) ≤ (p^4 + ε) n^4`, then for ALL `S`:
    `(e(S, S) - p |S|^2)^4 ≤ 3 (ε + 4 p^3 δ) |S|^4 n^4`. -/
theorem cgw_c4_to_discrepancy {n : Nat} (G : SymGraph n) (p ε δ : Q)
    (hp : Q.Le Q.zero p)
    (he : Q.Le (Q.sub (Q.mul p (Q.ofNat (n * n))) (Q.ofNat G.twiceEdges)) (Q.mul δ (Q.ofNat (n * n))))
    (hc4 : Q.Le (Q.ofNat (G.tracePow 4)) (Q.mul (Q.add (Q.pow p 4) ε) (Q.ofNat (n ^ 4))))
    (S : Fin n → Bool) :
    Q.Le (Q.pow (discSub G p S) 4)
         (Q.mul (Q.ofNat ((countFin n S * countFin n S) * (countFin n S * countFin n S)))
                (Q.mul (Q.mul (Q.ofNat 3) (Q.add ε (Q.mul (Q.mul (Q.ofNat 4) (Q.pow p 3)) δ)))
                       (Q.ofNat (n ^ 4)))) :=
  cgw_c4_to_bipartite_discrepancy G p ε δ hp he hc4 S S

/-! ### 6. Converse CGW: Discrepancy `P_4^{bip} ⇒ P_2` and `P_4 ⇒ P_2` (`cgw_bipartite_discrepancy_to_c4`, `cgw_discrepancy_to_c4`) -/

/-- Exact sign-split `L^1` row-sum bound from bipartite discrepancy (100% decidable, zero choice!). -/
private theorem sumFinQ_abs_row_le_of_discBip {n : Nat} (G : SymGraph n) (p η : Q)
    (hdisc : ∀ S T : Fin n → Bool, Q.Le (Q.abs (discBip G p S T)) (Q.mul η (Q.ofNat (n * n))))
    (T : Fin n → Bool) :
    Q.Le (Q.sumFinQ n (fun u => Q.abs (Q.sumFinQ n (fun v => if T v then centeredAdj G p u v else Q.zero))))
         (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))) := by
  let row : Fin n → Q := fun u => Q.sumFinQ n (fun v => if T v then centeredAdj G p u v else Q.zero)
  let Spos : Fin n → Bool := fun u => Q.leBool Q.zero (row u)
  let Sneg : Fin n → Bool := fun u => !(Q.leBool Q.zero (row u))
  have hsplit : ∀ u : Fin n,
      Q.Eq (Q.abs (row u))
           (Q.sub (if Spos u then row u else Q.zero) (if Sneg u then row u else Q.zero)) := by
    intro u
    cases hle : Q.leBool Q.zero (row u) with
    | true =>
      have hge : Q.Le Q.zero (row u) := by
        unfold Q.leBool at hle; unfold Q.Le; exact of_decide_eq_true hle
      simp only [Spos, Sneg, hle, Bool.not_true, ite_true]
      refine Q.eq_trans (q_abs_eq_self hge) ?_
      have h0 : Q.Eq (Q.neg Q.zero) Q.zero := by unfold Q.Eq Q.neg Q.zero Q.ofInt; simp
      exact Q.eq_symm (Q.eq_trans (Q.add_congr (Q.eq_refl _) h0) (Q.add_zero _))
    | false =>
      have hlt : Q.Le (row u) Q.zero := by
        unfold Q.leBool at hle
        have hnot : ¬ (Q.zero.num * ((row u).den : Int) ≤ (row u).num * (Q.zero.den : Int)) := by
          intro hc; rw [decide_eq_true hc] at hle; cases hle
        unfold Q.Le; omega
      simp only [Spos, Sneg, hle, Bool.not_false, ite_true]
      exact Q.eq_trans (q_abs_eq_neg hlt) (Q.eq_symm (Q.zero_add _))
  have hsum_eq : Q.Eq (Q.sumFinQ n (fun u => Q.abs (row u)))
                      (Q.sub (discBip G p Spos T) (discBip G p Sneg T)) := by
    refine Q.eq_trans (Q.sumFinQ_congr hsplit) (Q.eq_trans (q_sumFinQ_sub n _ _) ?_)
    have hdisc_row : ∀ S : Fin n → Bool,
        Q.Eq (Q.sumFinQ n (fun u => if S u then row u else Q.zero)) (discBip G p S T) := by
      intro S
      refine Q.eq_trans ?_ (Q.eq_symm (discBip_eq_sum_centeredAdj G p S T))
      refine Q.sumFinQ_congr (fun u => ?_)
      cases hSu : S u with
      | false =>
        simp only [Bool.false_and]
        exact Q.eq_symm (Q.eq_trans (Q.sumFinQ_const n Q.zero) (q_mul_zero _))
      | true =>
        simp only [Bool.true_and, ite_true]
        exact Q.eq_refl _
    exact Q.sub_congr (hdisc_row Spos) (hdisc_row Sneg)
  have hpos_le : Q.Le (discBip G p Spos T) (Q.mul η (Q.ofNat (n * n))) :=
    (q_abs_le_iff.mp (hdisc Spos T)).2
  have hneg_le : Q.Le (Q.neg (discBip G p Sneg T)) (Q.mul η (Q.ofNat (n * n))) :=
    Q.le_trans (q_neg_le_abs _) (hdisc Sneg T)
  have hadd := Q.add_le_add hpos_le hneg_le
  have h2x : Q.Eq (Q.add (Q.mul η (Q.ofNat (n * n))) (Q.mul η (Q.ofNat (n * n))))
                  (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))) := by
    have h11 : Q.Eq (Q.ofNat 2) (Q.add Q.one Q.one) := Q.eq_symm (Q.ofNat_add 1 1)
    refine Q.eq_symm (Q.eq_trans (Q.mul_congr h11 (Q.eq_refl _)) ?_)
    exact Q.eq_trans (q_add_mul Q.one Q.one _) (Q.add_congr (Q.one_mul _) (Q.one_mul _))
  exact q_le_of_eq_left hsum_eq (q_le_of_eq_right hadd h2x)

/-- Exact degree row-sum identity: `∑_v (A(u,v) - p) = d(u) - p n`. -/
private theorem rowSum_all_eq_deg {n : Nat} (G : SymGraph n) (p : Q) (u : Fin n) :
    Q.Eq (Q.sumFinQ n (fun v => if (fun _ => true) v then centeredAdj G p u v else Q.zero))
         (Q.sub (Q.ofNat (G.deg u)) (Q.mul p (Q.ofNat n))) := by
  have h1 : Q.Eq (Q.sumFinQ n (fun v => centeredAdj G p u v))
                 (Q.sub (Q.sumFinQ n (fun v => Q.ofInt (G.adjInt u v))) (Q.sumFinQ n (fun _ => p))) :=
    q_sumFinQ_sub n (fun v => Q.ofInt (G.adjInt u v)) (fun _ => p)
  have h2 : Q.Eq (Q.sumFinQ n (fun v => Q.ofInt (G.adjInt u v))) (Q.ofNat (G.deg u)) := by
    have hconv : ∀ v, Q.Eq (Q.ofInt (G.adjInt u v)) (Q.ofNat (G.adjNat u v)) := by
      intro v; unfold SymGraph.adjInt SymGraph.adjNat; cases G.adj u v <;> exact Q.eq_refl _
    exact Q.eq_trans (Q.sumFinQ_congr hconv) (Q.sumFinQ_ofNat n (fun v => G.adjNat u v))
  have h3 : Q.Eq (Q.sumFinQ n (fun _ => p)) (Q.mul p (Q.ofNat n)) :=
    Q.eq_trans (Q.sumFinQ_const n p) (Q.mul_comm (Q.ofNat n) p)
  exact Q.eq_trans (Q.sumFinQ_congr (fun v => by simp; exact Q.eq_refl _))
    (Q.eq_trans h1 (Q.sub_congr h2 h3))

/-- Exact neighborhood row-sum identity: `∑_{v ∈ N(x)} (A(u,v) - p) = codeg(x, u) - p d(x)`. -/
private theorem rowSum_nbhd_eq_codeg {n : Nat} (G : SymGraph n) (p : Q) (x u : Fin n) :
    Q.Eq (Q.sumFinQ n (fun v => if G.adj x v then centeredAdj G p u v else Q.zero))
         (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x)))) := by
  have hsplit : ∀ v : Fin n,
      Q.Eq (if G.adj x v then centeredAdj G p u v else Q.zero)
           (Q.sub (Q.ofNat (G.adjNat x v * G.adjNat v u))
                  (Q.mul p (Q.ofNat (G.adjNat x v)))) := by
    intro v
    cases hadj : G.adj x v with
    | false =>
      have h0 : G.adjNat x v = 0 := by unfold SymGraph.adjNat; simp [hadj]
      rw [h0, Nat.zero_mul]
      exact Q.eq_symm (Q.eq_trans (Q.sub_congr (Q.eq_refl _) (q_mul_zero p)) (q_sub_self Q.zero))
    | true =>
      simp only [ite_true]
      have h1 : G.adjNat x v = 1 := by unfold SymGraph.adjNat; simp [hadj]
      rw [h1, Nat.one_mul]
      have ha : Q.Eq (Q.ofInt (G.adjInt u v)) (Q.ofNat (G.adjNat v u)) := by
        unfold SymGraph.adjInt SymGraph.adjNat
        rw [G.symm u v]
        cases G.adj v u <;> exact Q.eq_refl _
      exact Q.sub_congr ha (Q.eq_symm (Q.mul_one p))
  refine Q.eq_trans (Q.sumFinQ_congr hsplit) (Q.eq_trans (q_sumFinQ_sub n _ _) ?_)
  have hA : Q.Eq (Q.sumFinQ n (fun v => Q.ofNat (G.adjNat x v * G.adjNat v u))) (Q.ofNat (G.codeg x u)) := by
    rw [G.codeg_eq_sum_mul x u]
    exact Q.sumFinQ_ofNat n (fun v => G.adjNat x v * G.adjNat v u)
  have hB : Q.Eq (Q.sumFinQ n (fun v => Q.mul p (Q.ofNat (G.adjNat x v)))) (Q.mul p (Q.ofNat (G.deg x))) := by
    refine Q.eq_trans (Q.sumFinQ_mul_left n p (fun v => Q.ofNat (G.adjNat x v))) ?_
    exact Q.mul_congr (Q.eq_refl p) (Q.sumFinQ_ofNat n (fun v => G.adjNat x v))
  exact Q.sub_congr hA hB

/-- **THEOREM 3H — CGW Converse `P_4^{bip} ⇒ P_2` (`cgw_bipartite_discrepancy_to_c4`):**
    If `0 ≤ p ≤ 1` and `|e(S, T) - p |S| |T|| ≤ η n^2` for ALL `S, T : Fin n → Bool`, then:
    `|tr(A^4) - p^4 n^4| ≤ 2 (1 + p) (1 + p^2) η n^4` (and `≤ 8 η n^4`). -/
theorem cgw_bipartite_discrepancy_to_c4 {n : Nat} (G : SymGraph n) (p η : Q)
    (hp0 : Q.Le Q.zero p) (hp1 : Q.Le p Q.one)
    (hdisc : ∀ S T : Fin n → Bool, Q.Le (Q.abs (discBip G p S T)) (Q.mul η (Q.ofNat (n * n)))) :
    Q.Le (Q.abs (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))))
         (Q.mul (Q.mul (Q.ofNat 2) (Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))))
                (Q.mul η (Q.ofNat (n ^ 4)))) := by
  have hdeg_L1 : Q.Le (Q.sumFinQ n (fun x => Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n)))))
                      (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))) := by
    have h := sumFinQ_abs_row_le_of_discBip G p η hdisc (fun _ => true)
    have hcongr : Q.Eq (Q.sumFinQ n (fun x => Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n)))))
                       (Q.sumFinQ n (fun x => Q.abs (Q.sumFinQ n (fun v => if (fun _ => true) v then centeredAdj G p x v else Q.zero)))) :=
      Q.sumFinQ_congr (fun x => q_abs_congr (Q.eq_symm (rowSum_all_eq_deg G p x)))
    exact q_le_of_eq_left hcongr h
  have hcodeg_deg_L1 : ∀ x : Fin n,
      Q.Le (Q.sumFinQ n (fun u => Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x))))))
           (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))) := by
    intro x
    have h := sumFinQ_abs_row_le_of_discBip G p η hdisc (fun v => G.adj x v)
    have hcongr : Q.Eq (Q.sumFinQ n (fun u => Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x))))))
                       (Q.sumFinQ n (fun u => Q.abs (Q.sumFinQ n (fun v => if G.adj x v then centeredAdj G p u v else Q.zero)))) :=
      Q.sumFinQ_congr (fun u => q_abs_congr (Q.eq_symm (rowSum_nbhd_eq_codeg G p x u)))
    exact q_le_of_eq_left hcongr h
  -- Triangle inequality on codeg(x, u) - p^2 n = (codeg(x, u) - p d(x)) + p (d(x) - p n):
  have htri : ∀ x u : Fin n,
      Q.Le (Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n))))
           (Q.add (Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x)))))
                  (Q.mul p (Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n)))))) := by
    intro x u
    have hid : Q.Eq (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n)))
                    (Q.add (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x))))
                           (Q.mul p (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n))))) := by
      have hp2n : Q.Eq (Q.mul p (Q.mul p (Q.ofNat n))) (Q.mul (Q.pow p 2) (Q.ofNat n)) :=
        Q.eq_trans (Q.eq_symm (Q.mul_assoc p p (Q.ofNat n)))
          (Q.mul_congr (Q.eq_symm (q_pow_two_eq_mul p)) (Q.eq_refl _))
      refine Q.eq_symm ?_
      refine Q.eq_trans (Q.add_congr (Q.eq_refl _) (q_mul_sub p (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n)))) ?_
      refine Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) hp2n)) ?_
      -- (A - B) + (B - C) = A - C
      have hcancel : ∀ A B C : Q, Q.Eq (Q.add (Q.sub A B) (Q.sub B C)) (Q.sub A C) := by
        intro A B C
        refine Q.eq_trans (Q.add_assoc A (Q.neg B) (Q.add B (Q.neg C))) ?_
        refine Q.eq_trans (Q.add_congr (Q.eq_refl A) (Q.eq_symm (Q.add_assoc (Q.neg B) B (Q.neg C)))) ?_
        refine Q.eq_trans (Q.add_congr (Q.eq_refl A)
          (Q.add_congr (Q.eq_trans (Q.add_comm (Q.neg B) B) (q_add_neg_self B)) (Q.eq_refl _))) ?_
        exact Q.add_congr (Q.eq_refl A) (Q.zero_add (Q.neg C))
      exact hcancel _ _ _
    exact q_le_of_eq_left (q_abs_congr hid)
      (q_le_of_eq_right (q_abs_add_le _ _) (Q.add_congr (Q.eq_refl _) (q_abs_mul_nonneg_left hp0 _)))
  -- Sum htri over all x, u ∈ Fin n:
  -- ∑_{x,u} |codeg(x,u) - p^2 n| ≤ 2 (1 + p) η n^3
  have hcodeg_L1 :
      Q.Le (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
              Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n))))))
           (Q.mul (Q.mul (Q.ofNat 2) (Q.add Q.one p)) (Q.mul η (Q.ofNat (n * (n * n))))) := by
    have hsum1 := Q.sumFinQ_le (fun x => Q.sumFinQ_le (fun u => htri x u))
    have hsplit : Q.Eq
        (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
          Q.add (Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x)))))
                (Q.mul p (Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n))))))))
        (Q.add
          (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
            Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x)))))))
          (Q.mul (Q.mul (Q.ofNat n) p)
                 (Q.sumFinQ n (fun x => Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n))))))) := by
      refine Q.eq_trans (Q.sumFinQ_congr (fun x => Q.sumFinQ_add n _ _)) (Q.eq_trans (Q.sumFinQ_add n _ _) ?_)
      refine Q.add_congr (Q.eq_refl _) ?_
      refine Q.eq_trans (Q.sumFinQ_congr (fun x => Q.sumFinQ_const n _)) ?_
      refine Q.eq_trans (Q.sumFinQ_congr (fun x => Q.eq_symm (Q.mul_assoc (Q.ofNat n) p _))) ?_
      exact Q.sumFinQ_mul_left n (Q.mul (Q.ofNat n) p) _
    have hA : Q.Le (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul p (Q.ofNat (G.deg x)))))))
                   (Q.mul (Q.ofNat n) (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n))))) :=
      q_le_of_eq_right (Q.sumFinQ_le hcodeg_deg_L1) (Q.sumFinQ_const n _)
    have hB : Q.Le (Q.mul (Q.mul (Q.ofNat n) p)
                          (Q.sumFinQ n (fun x => Q.abs (Q.sub (Q.ofNat (G.deg x)) (Q.mul p (Q.ofNat n))))))
                   (Q.mul (Q.mul (Q.ofNat n) p) (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n))))) :=
      Q.mul_le_mul_of_nonneg_left (q_mul_nonneg (q_ofNat_nonneg n) hp0) hdeg_L1
    have hAB := Q.add_le_add hA hB
    have hcomb_eq : Q.Eq (Q.add (Q.mul (Q.ofNat n) (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))))
                                (Q.mul (Q.mul (Q.ofNat n) p) (Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n))))))
                         (Q.mul (Q.mul (Q.ofNat 2) (Q.add Q.one p)) (Q.mul η (Q.ofNat (n * (n * n))))) := by
      let Y := Q.mul (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))
      have h1 : Q.Eq (Q.mul (Q.ofNat n) Y) (Q.mul (Q.mul (Q.ofNat n) Q.one) Y) :=
        Q.mul_congr (Q.eq_symm (Q.mul_one (Q.ofNat n))) (Q.eq_refl Y)
      have h2 : Q.Eq (Q.add (Q.mul (Q.mul (Q.ofNat n) Q.one) Y) (Q.mul (Q.mul (Q.ofNat n) p) Y))
                     (Q.mul (Q.mul (Q.ofNat n) (Q.add Q.one p)) Y) :=
        Q.eq_trans (Q.eq_symm (q_add_mul _ _ Y))
          (Q.mul_congr (Q.eq_symm (Q.mul_add (Q.ofNat n) Q.one p)) (Q.eq_refl Y))
      refine Q.eq_trans (Q.add_congr h1 (Q.eq_refl _)) (Q.eq_trans h2 ?_)
      -- (n * (1 + p)) * (2 * (η * n^2)) = (2 * (1 + p)) * (η * n^3)
      refine Q.eq_trans (Q.mul_four_swap (Q.ofNat n) (Q.add Q.one p) (Q.ofNat 2) (Q.mul η (Q.ofNat (n * n)))) ?_
      refine Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat n) (Q.ofNat 2)) (Q.eq_refl _)) ?_
      refine Q.eq_trans (Q.mul_four_swap (Q.ofNat 2) (Q.ofNat n) (Q.add Q.one p) (Q.mul η (Q.ofNat (n * n)))) ?_
      refine Q.mul_congr (Q.eq_refl _) ?_
      refine Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat n) η (Q.ofNat (n * n)))) ?_
      refine Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat n) η) (Q.eq_refl _)) ?_
      refine Q.eq_trans (Q.mul_assoc η (Q.ofNat n) (Q.ofNat (n * n))) ?_
      exact Q.mul_congr (Q.eq_refl η) (Q.ofNat_mul n (n * n))
    exact Q.le_trans (q_le_of_eq_right hsum1 hsplit) (q_le_of_eq_right hAB hcomb_eq)
  -- Now bound |codeg(x,u)^2 - (p^2 n)^2| ≤ (1 + p^2) n * |codeg(x,u) - p^2 n|!
  have hsq_pt : ∀ x u : Fin n,
      Q.Le (Q.abs (Q.sub (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.pow (Q.mul (Q.pow p 2) (Q.ofNat n)) 2)))
           (Q.mul (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n))
                  (Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n))))) := by
    intro x u
    let c := Q.ofNat (G.codeg x u)
    let q := Q.mul (Q.pow p 2) (Q.ofNat n)
    have hdiff : Q.Eq (Q.sub (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.pow q 2))
                      (Q.mul (Q.add c q) (Q.sub c q)) := by
      have hc2 : Q.Eq (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.mul c c) := Q.eq_symm (Q.ofNat_mul _ _)
      have hq2 : Q.Eq (Q.pow q 2) (Q.mul q q) := q_pow_two_eq_mul q
      refine Q.eq_trans (Q.sub_congr hc2 hq2) (Q.eq_symm ?_)
      refine Q.eq_trans (q_add_mul c q (Q.sub c q)) ?_
      refine Q.eq_trans (Q.add_congr (q_mul_sub c c q) (q_mul_sub q c q)) ?_
      have hmid : Q.Eq (Q.mul q c) (Q.mul c q) := Q.mul_comm q c
      refine Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.sub_congr hmid (Q.eq_refl _))) ?_
      -- (c*c - c*q) + (c*q - q*q) = c*c - q*q
      have hcancel : ∀ A B C : Q, Q.Eq (Q.add (Q.sub A B) (Q.sub B C)) (Q.sub A C) := by
        intro A B C
        refine Q.eq_trans (Q.add_assoc A (Q.neg B) (Q.add B (Q.neg C))) ?_
        refine Q.eq_trans (Q.add_congr (Q.eq_refl A) (Q.eq_symm (Q.add_assoc (Q.neg B) B (Q.neg C)))) ?_
        refine Q.eq_trans (Q.add_congr (Q.eq_refl A)
          (Q.add_congr (Q.eq_trans (Q.add_comm (Q.neg B) B) (q_add_neg_self B)) (Q.eq_refl _))) ?_
        exact Q.add_congr (Q.eq_refl A) (Q.zero_add (Q.neg C))
      exact hcancel _ _ _
    have hcq_nn : Q.Le Q.zero (Q.add c q) :=
      q_add_nonneg (q_ofNat_nonneg _) (q_mul_nonneg (q_pow_two_nonneg p) (q_ofNat_nonneg n))
    have hc_le : Q.Le c (Q.ofNat n) := by
      unfold c Q.Le Q.ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one]
      exact Int.ofNat_le.mpr (countFin_le n _)
    have hcq_le : Q.Le (Q.add c q) (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n)) := by
      have h1 : Q.Le (Q.add c q) (Q.add (Q.ofNat n) q) := Q.add_le_add hc_le (Q.le_refl q)
      have h2 : Q.Eq (Q.add (Q.ofNat n) q) (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n)) := by
        refine Q.eq_symm (Q.eq_trans (q_add_mul Q.one (Q.pow p 2) (Q.ofNat n)) ?_)
        exact Q.add_congr (Q.one_mul (Q.ofNat n)) (Q.eq_refl q)
      exact q_le_of_eq_right h1 h2
    refine q_le_of_eq_left (Q.eq_trans (q_abs_congr hdiff) (q_abs_mul_nonneg_left hcq_nn (Q.sub c q))) ?_
    exact Q.mul_le_mul_of_nonneg_right (q_abs_nonneg _) hcq_le
  -- Express tr(A^4) - p^4 n^4 as double sum of (codeg(x,u)^2 - (p^2 n)^2):
  have htr_sum : Q.Eq (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4))))
                      (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                        Q.sub (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.pow (Q.mul (Q.pow p 2) (Q.ofNat n)) 2)))) := by
    refine Q.eq_symm (Q.eq_trans (Q.sumFinQ_congr (fun x => q_sumFinQ_sub n _ _)) (Q.eq_trans (q_sumFinQ_sub n _ _) ?_))
    refine Q.sub_congr ?_ ?_
    · rw [G.tracePow_four_eq_sum_codeg_sq]
      exact Q.eq_trans (Q.sumFinQ_congr (fun x => Q.sumFinQ_ofNat n _)) (Q.sumFinQ_ofNat n _)
    · refine Q.eq_trans (Q.sumFinQ_congr (fun _ => Q.sumFinQ_const n _)) (Q.eq_trans (Q.sumFinQ_const n _) ?_)
      refine Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat n) (Q.ofNat n) _)) ?_
      refine Q.eq_trans (Q.mul_congr (Q.ofNat_mul n n) (Q.pow_mul_distrib (Q.pow p 2) (Q.ofNat n) 2)) ?_
      have hp4 : Q.Eq (Q.pow (Q.pow p 2) 2) (Q.pow p 4) := by
        refine Q.eq_trans (q_pow_two_eq_mul (Q.pow p 2)) ?_
        exact Q.eq_symm (Q.pow_add_exp p 2 2)
      have hn2 : Q.Eq (Q.pow (Q.ofNat n) 2) (Q.ofNat (n * n)) :=
        Q.eq_trans (q_pow_two_eq_mul (Q.ofNat n)) (Q.ofNat_mul n n)
      refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_congr hp4 hn2)) ?_
      refine Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat (n * n)) (Q.pow p 4) (Q.ofNat (n * n)))) ?_
      refine Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat (n * n)) (Q.pow p 4)) (Q.eq_refl _)) ?_
      refine Q.eq_trans (Q.mul_assoc (Q.pow p 4) (Q.ofNat (n * n)) (Q.ofNat (n * n))) ?_
      have hn4 : (n * n) * (n * n) = n ^ 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      exact Q.mul_congr (Q.eq_refl _) (Q.eq_trans (Q.ofNat_mul (n * n) (n * n)) (by rw [hn4]; exact Q.eq_refl _))
  -- Apply triangle inequality over double sum, hsq_pt, and hcodeg_L1!
  have h1 : Q.Le (Q.abs (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))))
                 (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                   Q.abs (Q.sub (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.pow (Q.mul (Q.pow p 2) (Q.ofNat n)) 2))))) := by
    refine q_le_of_eq_left (q_abs_congr htr_sum) ?_
    exact Q.le_trans (q_abs_sumFinQ_le n _) (Q.sumFinQ_le (fun x => q_abs_sumFinQ_le n _))
  have h2 : Q.Le (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                    Q.abs (Q.sub (Q.ofNat (G.codeg x u * G.codeg x u)) (Q.pow (Q.mul (Q.pow p 2) (Q.ofNat n)) 2)))))
                 (Q.mul (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n))
                        (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                          Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n))))))) := by
    have hle := Q.sumFinQ_le (fun x => Q.sumFinQ_le (fun u => hsq_pt x u))
    have hfac : Q.Eq (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                        Q.mul (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n))
                              (Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n)))))))
                     (Q.mul (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n))
                            (Q.sumFinQ n (fun x => Q.sumFinQ n (fun u =>
                              Q.abs (Q.sub (Q.ofNat (G.codeg x u)) (Q.mul (Q.pow p 2) (Q.ofNat n))))))) :=
      Q.eq_trans (Q.sumFinQ_congr (fun x => Q.sumFinQ_mul_left n _ _)) (Q.sumFinQ_mul_left n _ _)
    exact q_le_of_eq_right hle hfac
  have hcoeff_nn : Q.Le Q.zero (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n)) :=
    q_mul_nonneg (q_add_nonneg (q_ofNat_nonneg 1) (q_pow_two_nonneg p)) (q_ofNat_nonneg n)
  have h3 := Q.mul_le_mul_of_nonneg_left hcoeff_nn hcodeg_L1
  -- Final algebraic rearrangement:
  -- ((1 + p^2) * n) * ((2 * (1 + p)) * (η * n^3)) = (2 * ((1 + p) * (1 + p^2))) * (η * n^4)
  have hfinal_eq :
      Q.Eq (Q.mul (Q.mul (Q.add Q.one (Q.pow p 2)) (Q.ofNat n))
                  (Q.mul (Q.mul (Q.ofNat 2) (Q.add Q.one p)) (Q.mul η (Q.ofNat (n * (n * n))))))
           (Q.mul (Q.mul (Q.ofNat 2) (Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))))
                  (Q.mul η (Q.ofNat (n ^ 4)))) := by
    have _ := hp1
    refine Q.eq_trans (Q.mul_four_swap (Q.add Q.one (Q.pow p 2)) (Q.ofNat n)
                         (Q.mul (Q.ofNat 2) (Q.add Q.one p)) (Q.mul η (Q.ofNat (n * (n * n))))) ?_
    refine Q.mul_congr ?_ ?_
    · refine Q.eq_trans (Q.mul_comm _ _) ?_
      exact Q.mul_assoc (Q.ofNat 2) (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))
    · refine Q.eq_trans (Q.eq_symm (Q.mul_assoc (Q.ofNat n) η (Q.ofNat (n * (n * n))))) ?_
      refine Q.eq_trans (Q.mul_congr (Q.mul_comm (Q.ofNat n) η) (Q.eq_refl _)) ?_
      refine Q.eq_trans (Q.mul_assoc η (Q.ofNat n) (Q.ofNat (n * (n * n)))) ?_
      have hn4 : n * (n * (n * n)) = n ^ 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      exact Q.mul_congr (Q.eq_refl η) (Q.eq_trans (Q.ofNat_mul n (n * (n * n))) (by rw [hn4]; exact Q.eq_refl _))
  exact Q.le_trans h1 (Q.le_trans h2 (q_le_of_eq_right h3 hfinal_eq))

/-- Exact 4-subset polarization identity for symmetric graphs:
    `2 * discBip(S, T) = discSub(S ∪ T) + discSub(S ∩ T) - discSub(S \ T) - discSub(T \ S)`. -/
theorem disc_polarization_exact {n : Nat} (G : SymGraph n) (p : Q) (S T : Fin n → Bool) :
    Q.Eq (Q.mul (Q.ofNat 2) (discBip G p S T))
         (Q.sub (Q.sub (Q.add (discSub G p (fun u => S u || T u))
                              (discSub G p (fun u => S u && T u)))
                       (discSub G p (fun u => S u && !T u)))
                (discSub G p (fun u => T u && !S u))) := by
  let U : Fin n → Bool := fun u => S u || T u
  let I : Fin n → Bool := fun u => S u && T u
  let D1 : Fin n → Bool := fun u => S u && !T u
  let D2 : Fin n → Bool := fun u => T u && !S u
  have hD := p.den_pos
  have hdisc_int : ∀ A B : Fin n → Bool,
      Q.Eq (discBip G p A B)
           (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
             (if A u && B v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num))))
             p.den hD) := by
    intro A B
    refine Q.eq_trans (discBip_eq_sum_centeredAdj G p A B) ?_
    have hpt : ∀ u v : Fin n,
        Q.Eq (if A u && B v then centeredAdj G p u v else Q.zero)
             (Q.mkPos ((if A u && B v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num)) p.den hD) := by
      intro u v
      cases hAB : A u && B v with
      | false => unfold Q.Eq Q.zero Q.ofInt Q.mkPos; simp
      | true =>
        simp only [ite_true, Int.one_mul, centeredAdj]
        exact Q.eq_trans (Q.sub_congr (q_ofInt_eq_mkPos _ p.den hD) (Q.eq_refl p)) (q_mkPos_sub _ _ p.den hD)
    exact Q.eq_trans (Q.sumFinQ_congr (fun u => Q.sumFinQ_congr (fun v => hpt u v)))
      (Q.eq_trans (Q.sumFinQ_congr (fun u => q_sumFinQ_mkPos n _ p.den hD)) (q_sumFinQ_mkPos n _ p.den hD))
  -- Symmetrized LHS: 2 * discBip(S, T) = ∑_{u,v} (1_S(u)1_T(v) + 1_T(u)1_S(v)) * B(u, v)
  have hLHS : Q.Eq (Q.mul (Q.ofNat 2) (discBip G p S T))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((if S u && T v then (1 : Int) else 0) + (if T u && S v then (1 : Int) else 0)) *
        (G.adjInt u v * (p.den : Int) - p.num)))) p.den hD) := by
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) (hdisc_int S T)) ?_
    refine Q.eq_trans (q_ofNat_mul_mkPos 2 _ p.den hD) ((q_mkPos_eq_iff _ _ p.den hD).mpr ?_)
    have hsym : sumFinInt n (fun u => sumFinInt n (fun v =>
                  (if T u && S v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num))) =
                sumFinInt n (fun u => sumFinInt n (fun v =>
                  (if S u && T v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num))) := by
      rw [sumFinInt_comm]
      refine sumFinInt_congr (fun u => sumFinInt_congr (fun v => ?_))
      have hcomm : (T v && S u) = (S u && T v) := Bool.and_comm (T v) (S u)
      have ha : G.adjInt v u = G.adjInt u v := by unfold SymGraph.adjInt; rw [G.symm v u]
      rw [hcomm, ha]
    have hadd : sumFinInt n (fun u => sumFinInt n (fun v =>
                  ((if S u && T v then (1 : Int) else 0) + (if T u && S v then (1 : Int) else 0)) *
                  (G.adjInt u v * (p.den : Int) - p.num))) =
                sumFinInt n (fun u => sumFinInt n (fun v =>
                  (if S u && T v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num))) +
                sumFinInt n (fun u => sumFinInt n (fun v =>
                  (if T u && S v then (1 : Int) else 0) * (G.adjInt u v * (p.den : Int) - p.num))) := by
      rw [sumFinInt_congr (fun u => sumFinInt_congr (fun v => Int.add_mul _ _ _))]
      simp only [sumFinInt_add]
    rw [hadd, hsym]; omega
  -- RHS over denominator p.den:
  have hRHS : Q.Eq (Q.sub (Q.sub (Q.add (discSub G p U) (discSub G p I)) (discSub G p D1)) (discSub G p D2))
      (Q.mkPos (sumFinInt n (fun u => sumFinInt n (fun v =>
        ((if U u && U v then (1 : Int) else 0) + (if I u && I v then (1 : Int) else 0) -
         (if D1 u && D1 v then (1 : Int) else 0) - (if D2 u && D2 v then (1 : Int) else 0)) *
        (G.adjInt u v * (p.den : Int) - p.num)))) p.den hD) := by
    unfold discSub
    have hUI := Q.eq_trans (Q.add_congr (hdisc_int U U) (hdisc_int I I)) (q_mkPos_add _ _ p.den hD)
    have hUID1 := Q.eq_trans (Q.sub_congr hUI (hdisc_int D1 D1)) (q_mkPos_sub _ _ p.den hD)
    have hAll := Q.eq_trans (Q.sub_congr hUID1 (hdisc_int D2 D2)) (q_mkPos_sub _ _ p.den hD)
    refine Q.eq_trans hAll ((q_mkPos_eq_iff _ _ p.den hD).mpr ?_)
    symm
    rw [sumFinInt_congr (fun u => sumFinInt_congr (fun v => by
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul]))]
    simp only [sumFinInt_sub, sumFinInt_add]
  -- Pointwise 16-case Boolean polarization check!
  have hbool : ∀ a b c d : Bool,
      ((if a && d then (1 : Int) else 0) + (if b && c then (1 : Int) else 0)) =
      ((if (a || b) && (c || d) then (1 : Int) else 0) +
       (if (a && b) && (c && d) then (1 : Int) else 0) -
       (if (a && !b) && (c && !d) then (1 : Int) else 0) -
       (if (b && !a) && (d && !c) then (1 : Int) else 0)) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  refine Q.eq_trans hLHS (Q.eq_trans ((q_mkPos_eq_iff _ _ p.den hD).mpr ?_) (Q.eq_symm hRHS))
  refine sumFinInt_congr (fun u => sumFinInt_congr (fun v => ?_))
  congr 1
  exact hbool (S u) (T u) (S v) (T v)

/-- **THEOREM 3I — CGW Converse `P_4 ⇒ P_2` (`cgw_discrepancy_to_c4`):**
    If `0 ≤ p ≤ 1` and `|e(S, S) - p |S|^2| ≤ η n^2` for ALL `S : Fin n → Bool`, then:
    `|tr(A^4) - p^4 n^4| ≤ 4 (1 + p) (1 + p^2) η n^4` (and `≤ 16 η n^4`). -/
theorem cgw_discrepancy_to_c4 {n : Nat} (G : SymGraph n) (p η : Q)
    (hp0 : Q.Le Q.zero p) (hp1 : Q.Le p Q.one)
    (hdisc : ∀ S : Fin n → Bool, Q.Le (Q.abs (discSub G p S)) (Q.mul η (Q.ofNat (n * n)))) :
    Q.Le (Q.abs (Q.sub (Q.ofNat (G.tracePow 4)) (Q.mul (Q.pow p 4) (Q.ofNat (n ^ 4)))))
         (Q.mul (Q.mul (Q.ofNat 4) (Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))))
                (Q.mul η (Q.ofNat (n ^ 4)))) := by
  have hbip : ∀ S T : Fin n → Bool,
      Q.Le (Q.abs (discBip G p S T)) (Q.mul (Q.mul (Q.ofNat 2) η) (Q.ofNat (n * n))) := by
    intro S T
    let M := Q.mul η (Q.ofNat (n * n))
    have h4 : Q.Le (Q.abs (Q.mul (Q.ofNat 2) (discBip G p S T))) (Q.mul (Q.ofNat 4) M) := by
      have hpol := disc_polarization_exact G p S T
      have t1 := q_abs_sub_le
        (Q.sub (Q.add (discSub G p (fun u => S u || T u)) (discSub G p (fun u => S u && T u)))
               (discSub G p (fun u => S u && !T u)))
        (discSub G p (fun u => T u && !S u))
      have t2 := q_abs_sub_le
        (Q.add (discSub G p (fun u => S u || T u)) (discSub G p (fun u => S u && T u)))
        (discSub G p (fun u => S u && !T u))
      have t3 := q_abs_add_le
        (discSub G p (fun u => S u || T u)) (discSub G p (fun u => S u && T u))
      have hsum4 : Q.Le (Q.abs (Q.mul (Q.ofNat 2) (discBip G p S T)))
                        (Q.add (Q.add (Q.add M M) M) M) := by
        refine q_le_of_eq_left (q_abs_congr hpol) ?_
        refine Q.le_trans t1 (Q.add_le_add ?_ (hdisc _))
        refine Q.le_trans t2 (Q.add_le_add ?_ (hdisc _))
        exact Q.le_trans t3 (Q.add_le_add (hdisc _) (hdisc _))
      have h4M : Q.Eq (Q.add (Q.add (Q.add M M) M) M) (Q.mul (Q.ofNat 4) M) := by
        have h11 : Q.Eq (Q.add M M) (Q.mul (Q.ofNat 2) M) := by
          refine Q.eq_symm (Q.eq_trans (Q.mul_congr (Q.eq_symm (Q.ofNat_add 1 1)) (Q.eq_refl M)) ?_)
          exact Q.eq_trans (q_add_mul Q.one Q.one M) (Q.add_congr (Q.one_mul M) (Q.one_mul M))
        have h3M : Q.Eq (Q.add (Q.add M M) M) (Q.mul (Q.ofNat 3) M) := by
          refine Q.eq_trans (Q.add_congr h11 (Q.eq_symm (Q.one_mul M))) ?_
          exact Q.eq_trans (Q.eq_symm (q_add_mul (Q.ofNat 2) Q.one M)) (Q.mul_congr (Q.ofNat_add 2 1) (Q.eq_refl M))
        refine Q.eq_trans (Q.add_congr h3M (Q.eq_symm (Q.one_mul M))) ?_
        exact Q.eq_trans (Q.eq_symm (q_add_mul (Q.ofNat 3) Q.one M)) (Q.mul_congr (Q.ofNat_add 3 1) (Q.eq_refl M))
      exact q_le_of_eq_right hsum4 h4M
    -- Cancel factor 2 > 0: 2 * |discBip| ≤ 4 * M = 2 * (2 * M)
    have h2abs : Q.Le (Q.mul (Q.ofNat 2) (Q.abs (discBip G p S T)))
                      (Q.mul (Q.ofNat 2) (Q.mul (Q.mul (Q.ofNat 2) η) (Q.ofNat (n * n)))) := by
      have hl : Q.Eq (Q.mul (Q.ofNat 2) (Q.abs (discBip G p S T)))
                     (Q.abs (Q.mul (Q.ofNat 2) (discBip G p S T))) :=
        Q.eq_symm (q_abs_mul_nonneg_left (q_ofNat_nonneg 2) (discBip G p S T))
      have hr : Q.Eq (Q.mul (Q.ofNat 4) M)
                     (Q.mul (Q.ofNat 2) (Q.mul (Q.mul (Q.ofNat 2) η) (Q.ofNat (n * n)))) := by
        have h22 : Q.Eq (Q.ofNat 4) (Q.mul (Q.ofNat 2) (Q.ofNat 2)) := Q.eq_symm (Q.ofNat_mul 2 2)
        refine Q.eq_trans (Q.mul_congr h22 (Q.eq_refl M)) ?_
        refine Q.eq_trans (Q.mul_assoc (Q.ofNat 2) (Q.ofNat 2) M) ?_
        exact Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc (Q.ofNat 2) η (Q.ofNat (n * n))))
      exact q_le_of_eq_left hl (q_le_of_eq_right h4 hr)
    exact q_le_of_mul_two_le h2abs
  have hmain := cgw_bipartite_discrepancy_to_c4 G p (Q.mul (Q.ofNat 2) η) hp0 hp1 hbip
  -- Rearrange 2 * (1 + p) * (1 + p^2) * ((2 * η) * n^4) = 4 * (1 + p) * (1 + p^2) * (η * n^4)
  have heq : Q.Eq
      (Q.mul (Q.mul (Q.ofNat 2) (Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))))
             (Q.mul (Q.mul (Q.ofNat 2) η) (Q.ofNat (n ^ 4))))
      (Q.mul (Q.mul (Q.ofNat 4) (Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))))
             (Q.mul η (Q.ofNat (n ^ 4)))) := by
    let P := Q.mul (Q.add Q.one p) (Q.add Q.one (Q.pow p 2))
    refine Q.eq_trans (Q.mul_congr (Q.eq_refl _) (Q.mul_assoc (Q.ofNat 2) η (Q.ofNat (n ^ 4)))) ?_
    refine Q.eq_trans (Q.mul_four_swap (Q.ofNat 2) P (Q.ofNat 2) (Q.mul η (Q.ofNat (n ^ 4)))) ?_
    refine Q.eq_trans (Q.mul_congr (Q.ofNat_mul 2 2) (Q.eq_refl _)) ?_
    exact Q.eq_symm (Q.mul_assoc (Q.ofNat 4) P (Q.mul η (Q.ofNat (n ^ 4))))
  exact q_le_of_eq_right hmain heq

end ExtremalQuasirandom
