-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Pure-Integer Quadratic Form Signature, Sylvester Inertia, and S-Equivalence Engine

Self-contained, zero-Mathlib (`Init`-only), choice-free, `native_decide`-free Lean 4 (`v4.34.1`)
algebraic engine for symmetric integer quadratic forms of arbitrary dimension `n`:

1. Constructive pure-integer Lagrange diagonalization (`lagrangeDiag`) for every symmetric
   `n × n` integer matrix, yielding an explicit computable signature `matSig` / `intSig`.
2. Sylvester's Law of Inertia proved via pure-integer Gaussian elimination
   (`integer_dependency_exists` + `inertia_exchange_bound`), showing `matPosIndex`, `matNegIndex`,
   and `matSig` are independent of the diagonalization.
3. **Theorem 1 (Congruence Invariance for all `n`)**: invariance under any row-independent
   integer matrix, any quasi-invertible integer matrix, any unimodular matrix (`GL_n(ℤ)`), and
   any rational invertible matrix (`GL_n(ℚ)`).
4. **Theorem 2 (Direct-Sum Additivity for all `m, n`)**: `σ(A ⊕ B) = σ(A) + σ(B)`.
5. **Theorem 3 (Hyperbolic S-Equivalence Stabilization for all `n`)**: invariance under
   hyperbolic Seifert stabilization `[[M, v, 0], [vᵀ, a, s], [0, s, 0]]` (`s ≠ 0`), Seifert
   row/column enlargements, and arbitrary S-equivalence chains.
6. **Theorem 4 (Rank-1, Rank-2, Cauchy Bordering & Murasugi Crossing-Change Bounds for all `n`)**:
   exact inertia interlacing for codimension-`k` agreement, rank-1 perturbations `α u uᵀ`
   (`|Δσ| ≤ 2`, with sharp one-sided bounds), indefinite/hyperbolic rank-2 perturbations
   (`|Δσ| ≤ 2`), 1-bordering (`|Δσ| ≤ 1`), 2-bordering (`|Δσ| ≤ 2`), Murasugi common-submatrix
   crossing changes (`|Δσ| ≤ 2`), and single row/column replacement (`|Δσ| ≤ 2`).
7. **Theorem 5 (Direct Plug-In to `7_1`)**: `intSig M71 = -6`, `intSig Mbar71 = 6`,
   `intSig (M71 ⊕ Mbar71) = 0`, and no sequence of arbitrarily many S-equivalences and `≤ 2`
   crossing-change perturbations can ever reach a signature-`0` matrix (`k ≥ 3`).
-/

namespace SylvesterSEquiv

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

/-! ## Section 1: Finite Sums, Matrix Primitives, and Quadratic Forms -/

def sumTo : Nat → Vec → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr (f g : Vec) : ∀ n, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n f + f n = sumTo n g + g n
    rw [sumTo_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (f g : Vec) : ∀ n, sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun i => f i + g i) + (f n + g n) = (sumTo n f + f n) + (sumTo n g + g n)
    rw [sumTo_add f g n]
    omega

theorem sumTo_sub (f g : Vec) : ∀ n, sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun i => f i - g i) + (f n - g n) = (sumTo n f + f n) - (sumTo n g + g n)
    rw [sumTo_sub f g n]
    omega

theorem sumTo_mul_left (c : Int) (f : Vec) : ∀ n, sumTo n (fun i => c * f i) = c * sumTo n f
  | 0 => (Int.mul_zero c).symm
  | n + 1 => by
    show sumTo n (fun i => c * f i) + c * f n = c * (sumTo n f + f n)
    rw [sumTo_mul_left c f n, Int.mul_add]

theorem sumTo_mul_right (c : Int) (f : Vec) (n : Nat) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  rw [sumTo_congr (fun i => f i * c) (fun i => c * f i) n (fun i _ => Int.mul_comm _ _),
    sumTo_mul_left, Int.mul_comm]

theorem sumTo_neg (f : Vec) (n : Nat) : sumTo n (fun i => -f i) = -sumTo n f := by
  rw [sumTo_congr (fun i => -f i) (fun i => (-1) * f i) n (fun i _ => (Int.neg_one_mul _).symm),
    sumTo_mul_left, Int.neg_one_mul]

theorem sumTo_zero : ∀ n, sumTo n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun _ => 0) + 0 = 0
    rw [sumTo_zero n]
    rfl

theorem sumTo_const_one : ∀ n : Nat, sumTo n (fun _ => 1) = (n : Int)
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun _ => 1) + 1 = ((n + 1 : Nat) : Int)
    rw [sumTo_const_one n]
    omega

theorem sumTo_split (f : Vec) (k : Nat) :
    ∀ l, sumTo (k + l) f = sumTo k f + sumTo l (fun i => f (k + i))
  | 0 => by
    show sumTo k f = sumTo k f + 0
    exact (Int.add_zero _).symm
  | l + 1 => by
    show sumTo (k + l) f + f (k + l) = sumTo k f + (sumTo l (fun i => f (k + i)) + f (k + l))
    rw [sumTo_split f k l]
    omega

theorem sumTo_comm (f : Mat) (m : Nat) : ∀ n,
    sumTo n (fun i => sumTo m (fun j => f i j)) = sumTo m (fun j => sumTo n (fun i => f i j))
  | 0 => by
    show (0 : Int) = sumTo m (fun _ => 0)
    rw [sumTo_zero m]
  | n + 1 => by
    show sumTo n (fun i => sumTo m (fun j => f i j)) + sumTo m (fun j => f n j) =
      sumTo m (fun j => sumTo n (fun i => f i j) + f n j)
    rw [sumTo_comm f m n, sumTo_add (fun j => sumTo n (fun i => f i j)) (fun j => f n j) m]

theorem sum_swap (n m : Nat) (a : Vec) (g : Mat) (b : Vec) :
    sumTo n (fun i => a i * sumTo m (fun j => g i j * b j)) =
      sumTo m (fun j => sumTo n (fun i => a i * g i j) * b j) := by
  rw [sumTo_congr (fun i => a i * sumTo m (fun j => g i j * b j))
      (fun i => sumTo m (fun j => a i * g i j * b j)) n
      (fun i _ => by
        rw [← sumTo_mul_left]
        exact sumTo_congr _ _ m (fun j _ => (Int.mul_assoc _ _ _).symm)),
    sumTo_comm (fun i j => a i * g i j * b j) m n]
  exact sumTo_congr _ _ m (fun j _ => sumTo_mul_right (b j) (fun i => a i * g i j) n)

def delta (k : Nat) : Vec := fun i => if k = i then 1 else 0

theorem sumTo_delta_zero (f : Vec) (k : Nat) :
    ∀ n, n ≤ k → sumTo n (fun i => delta k i * f i) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n (fun i => delta k i * f i) + delta k n * f n = 0
    rw [sumTo_delta_zero f k n (Nat.le_of_succ_le h)]
    have hne : k ≠ n := by omega
    show 0 + (if k = n then (1 : Int) else 0) * f n = 0
    rw [ite_eq_right hne, Int.zero_mul]
    rfl

theorem sumTo_delta (f : Vec) (k : Nat) :
    ∀ n, k < n → sumTo n (fun i => delta k i * f i) = f k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    show sumTo n (fun i => delta k i * f i) + delta k n * f n = f k
    by_cases hk : k = n
    · subst hk
      rw [sumTo_delta_zero f k k (Nat.le_refl k)]
      show 0 + (if k = k then (1 : Int) else 0) * f k = f k
      rw [ite_eq_left rfl, Int.one_mul, Int.zero_add]
    · rw [sumTo_delta f k n (by omega)]
      show f k + (if k = n then (1 : Int) else 0) * f n = f k
      rw [ite_eq_right hk, Int.zero_mul, Int.add_zero]

theorem sumTo_single (p : Nat) : ∀ m, p < m → sumTo m (fun i => if i = p then (1 : Int) else 0) = 1
  | 0, h => absurd h (Nat.not_lt_zero p)
  | m + 1, h => by
    have hpt : ∀ i, i < m + 1 → (if i = p then (1 : Int) else 0) = delta p i * 1 := by
      intro i _
      unfold delta
      by_cases e : i = p
      · subst e; rw [ite_eq_left rfl, Int.one_mul]
      · rw [ite_eq_right e, ite_eq_right (fun h' => e h'.symm), Int.zero_mul]
    rw [sumTo_congr _ _ (m + 1) hpt, sumTo_delta (fun _ => 1) p (m + 1) h]

theorem zero_or_witness (f : Vec) :
    ∀ n, (∀ i, i < n → f i = 0) ∨ ∃ i, i < n ∧ f i ≠ 0
  | 0 => Or.inl (fun i h => absurd h (Nat.not_lt_zero i))
  | n + 1 => by
    rcases zero_or_witness f n with hz | ⟨i, hi, hf⟩
    · by_cases hn : f n = 0
      · refine Or.inl (fun i hi => ?_)
        rcases Nat.lt_or_ge i n with h1 | h1
        · exact hz i h1
        · have : i = n := by omega
          rw [this]; exact hn
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hn⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hf⟩

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rw [Int.neg_mul_neg] at this
    exact this

theorem sq_pos (a : Int) (h : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_gt_of_ne h with h1 | h1
  · have := Int.mul_pos (Int.neg_pos_of_neg h1) (Int.neg_pos_of_neg h1)
    rw [Int.neg_mul_neg] at this
    exact this
  · exact Int.mul_pos h1 h1

theorem int_cancel_zero (a b : Int) (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  rcases Int.mul_eq_zero.mp hab with h | h
  · exact absurd h ha
  · exact h

theorem sumTo_nonneg (f : Vec) : ∀ n, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumTo n f
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    show 0 ≤ sumTo n f + f n
    have h1 := sumTo_nonneg f n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumTo_nonpos (f : Vec) : ∀ n, (∀ i, i < n → f i ≤ 0) → sumTo n f ≤ 0
  | 0, _ => Int.le_refl 0
  | n + 1, h => by
    show sumTo n f + f n ≤ 0
    have h1 := sumTo_nonpos f n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumTo_neg_strict (f : Vec) :
    ∀ n, (∀ i, i < n → f i ≤ 0) → (∃ i, i < n ∧ f i < 0) → sumTo n f < 0
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, ⟨i, hi, hf⟩ => by
    show sumTo n f + f n < 0
    have h2 := h n (Nat.lt_succ_self n)
    rcases Nat.lt_or_ge i n with h3 | h3
    · have h1 := sumTo_neg_strict f n (fun j hj => h j (Nat.lt_succ_of_lt hj)) ⟨i, h3, hf⟩
      omega
    · have hin : i = n := by omega
      subst hin
      have h1 := sumTo_nonpos f i (fun j hj => h j (Nat.lt_succ_of_lt hj))
      omega

/-! ### Matrix Operations and Quadratic Forms -/

def mk (rows : List (List Int)) : Mat := fun i j => (rows.getD i []).getD j 0

def dot (n : Nat) (x y : Vec) : Int := sumTo n (fun i => x i * y i)

def comb (n : Nat) (c : Vec) (V : Mat) : Vec :=
  fun r => sumTo n (fun i => c i * V i r)

def mv (n : Nat) (A : Mat) (z : Vec) : Vec :=
  fun i => sumTo n (fun j => A i j * z j)

def mmul (n : Nat) (A B : Mat) : Mat :=
  fun i j => sumTo n (fun k => A i k * B k j)

def tr (A : Mat) : Mat := fun i j => A j i

def cong (n : Nat) (P A : Mat) : Mat := mmul n P (mmul n A (tr P))

def bil (n : Nat) (A : Mat) (x y : Vec) : Int := sumTo n (fun i => x i * mv n A y i)

def quad (n : Nat) (A : Mat) (x : Vec) : Int := bil n A x x

def negM (A : Mat) : Mat := fun i j => -(A i j)

def scaleM (s : Int) (A : Mat) : Mat := fun i j => s * A i j

def symForm (V : Mat) : Mat := fun i j => V i j + V j i

def Sym (n : Nat) (A : Mat) : Prop := ∀ i, i < n → ∀ j, j < n → A i j = A j i

def ScalarId (n : Nat) (c : Int) (B : Mat) : Prop :=
  ∀ i, i < n → ∀ j, j < n → B i j = if i = j then c else 0

def QuasiInv (n : Nat) (P Q : Mat) (c : Int) : Prop :=
  c ≠ 0 ∧ ScalarId n c (mmul n Q P) ∧ ScalarId n c (mmul n P Q)

def Unimodular (n : Nat) (P Q : Mat) : Prop := QuasiInv n P Q 1

def RowIndep (n : Nat) (P : Mat) : Prop :=
  ∀ c : Vec, (∃ i, i < n ∧ c i ≠ 0) → ∃ r, r < n ∧ comb n c P r ≠ 0

def DiagForm (n : Nat) (A P : Mat) (d : Vec) : Prop :=
  ∀ y : Vec, quad n A (comb n y P) = sumTo n (fun i => d i * (y i * y i))

def Diagonalizes (n : Nat) (A P : Mat) (d : Vec) : Prop :=
  ∀ i, i < n → ∀ j, j < n → cong n P A i j = if i = j then d i else 0

theorem symForm_sym (n : Nat) (V : Mat) : Sym n (symForm V) := by
  intro i _ j _
  show V i j + V j i = V j i + V i j
  omega

theorem negM_sym (n : Nat) (A : Mat) (h : Sym n A) : Sym n (negM A) := by
  intro i hi j hj
  show -(A i j) = -(A j i)
  rw [h i hi j hj]

theorem scaleM_sym (n : Nat) (s : Int) (A : Mat) (h : Sym n A) : Sym n (scaleM s A) := by
  intro i hi j hj
  show s * A i j = s * A j i
  rw [h i hi j hj]

theorem mv_congr (n : Nat) (A : Mat) (z z' : Vec) (h : ∀ k, k < n → z k = z' k) (i : Nat) :
    mv n A z i = mv n A z' i :=
  sumTo_congr _ _ n (fun k hk => by show A i k * z k = A i k * z' k; rw [h k hk])

theorem bil_congr_vec (n : Nat) (A : Mat) (x x' z z' : Vec)
    (hx : ∀ k, k < n → x k = x' k) (hz : ∀ k, k < n → z k = z' k) :
    bil n A x z = bil n A x' z' :=
  sumTo_congr _ _ n (fun k hk => by
    show x k * mv n A z k = x' k * mv n A z' k
    rw [hx k hk, mv_congr n A z z' hz k])

theorem quad_congr_vec (n : Nat) (A : Mat) (x y : Vec) (h : ∀ k, k < n → x k = y k) :
    quad n A x = quad n A y :=
  bil_congr_vec n A x y x y h h

theorem bil_congr_mat (n : Nat) (A B : Mat) (h : ∀ i, i < n → ∀ j, j < n → A i j = B i j)
    (x y : Vec) : bil n A x y = bil n B x y :=
  sumTo_congr _ _ n (fun i hi => by
    show x i * sumTo n (fun j => A i j * y j) = x i * sumTo n (fun j => B i j * y j)
    rw [sumTo_congr (fun j => A i j * y j) (fun j => B i j * y j) n (fun j hj => by rw [h i hi j hj])])

theorem quad_congr_mat (n : Nat) (A B : Mat) (h : ∀ i, i < n → ∀ j, j < n → A i j = B i j)
    (x : Vec) : quad n A x = quad n B x :=
  bil_congr_mat n A B h x x

theorem mv_comb (n : Nat) (A P : Mat) (w : Vec) (i : Nat) :
    mv n A (comb n w P) i = mv n (mmul n A (tr P)) w i := by
  have h := sum_swap n n (fun j => A i j) (fun j b => P b j) w
  have h2 : mv n A (comb n w P) i = sumTo n (fun j => A i j * sumTo n (fun b => P b j * w b)) :=
    sumTo_congr _ _ n (fun j _ => by
      show A i j * sumTo n (fun b => w b * P b j) = A i j * sumTo n (fun b => P b j * w b)
      rw [sumTo_congr (fun b => w b * P b j) (fun b => P b j * w b) n (fun b _ => Int.mul_comm _ _)])
  rw [h2, h]
  rfl

theorem mv_mv (n : Nat) (P B : Mat) (w : Vec) (i : Nat) :
    mv n P (mv n B w) i = mv n (mmul n P B) w i :=
  sum_swap n n (fun k => P i k) B w

theorem bil_cong (n : Nat) (A P : Mat) (y w : Vec) :
    bil n A (comb n y P) (comb n w P) = bil n (cong n P A) y w := by
  unfold bil
  rw [sumTo_congr (fun i => comb n y P i * mv n A (comb n w P) i)
      (fun i => comb n y P i * mv n (mmul n A (tr P)) w i) n (fun i _ => by rw [mv_comb])]
  rw [show sumTo n (fun i => comb n y P i * mv n (mmul n A (tr P)) w i) =
      sumTo n (fun i => y i * mv n P (mv n (mmul n A (tr P)) w) i) from
      (sum_swap n n y P (mv n (mmul n A (tr P)) w)).symm]
  exact sumTo_congr _ _ n (fun i _ => by rw [mv_mv]; rfl)

theorem quad_cong (n : Nat) (A P : Mat) (y : Vec) :
    quad n A (comb n y P) = quad n (cong n P A) y :=
  bil_cong n A P y y

theorem bil_delta (n : Nat) (B : Mat) (i j : Nat) (hi : i < n) (hj : j < n) :
    bil n B (delta i) (delta j) = B i j := by
  have e2 : bil n B (delta i) (delta j) = mv n B (delta j) i :=
    sumTo_delta (fun l => mv n B (delta j) l) i n hi
  rw [e2]
  show sumTo n (fun m => B i m * delta j m) = B i j
  rw [sumTo_congr _ (fun m => delta j m * B i m) n (fun m _ => Int.mul_comm _ _)]
  exact sumTo_delta (fun m => B i m) j n hj

theorem bil_sym (n : Nat) (A : Mat) (hA : Sym n A) (x y : Vec) :
    bil n A x y = bil n A y x := by
  unfold bil mv
  rw [sum_swap n n x A y]
  exact sumTo_congr _ _ n (fun j hj => by
    rw [Int.mul_comm]
    show y j * sumTo n (fun i => x i * A i j) = y j * sumTo n (fun i => A j i * x i)
    rw [sumTo_congr (fun i => x i * A i j) (fun i => A j i * x i) n (fun i hi => by
      rw [hA i hi j hj, Int.mul_comm])])

theorem comb_delta (n : Nat) (P : Mat) (i : Nat) (hi : i < n) (k : Nat) :
    comb n (delta i) P k = P i k :=
  sumTo_delta (fun l => P l k) i n hi

theorem cong_entry (n : Nat) (A P : Mat) (i j : Nat) (hi : i < n) (hj : j < n) :
    cong n P A i j = bil n A (P i) (P j) := by
  rw [bil_congr_vec n A (P i) (comb n (delta i) P) (P j) (comb n (delta j) P)
      (fun k _ => (comb_delta n P i hi k).symm) (fun k _ => (comb_delta n P j hj k).symm),
    bil_cong, bil_delta n (cong n P A) i j hi hj]

theorem cong_sym (n : Nat) (P A : Mat) (hA : Sym n A) : Sym n (cong n P A) := by
  intro i hi j hj
  rw [cong_entry n A P i j hi hj, cong_entry n A P j i hj hi, bil_sym n A hA]

theorem comb_assoc (n : Nat) (x : Vec) (Q P : Mat) (j : Nat) :
    comb n (comb n x Q) P j = comb n x (mmul n Q P) j :=
  (sum_swap n n x Q (fun k => P k j)).symm

theorem mmul_assoc (n : Nat) (A B C : Mat) (i j : Nat) :
    mmul n (mmul n A B) C i j = mmul n A (mmul n B C) i j :=
  (sum_swap n n (fun l => A i l) B (fun k => C k j)).symm

theorem mmul_congr_right (n : Nat) (A B B' : Mat)
    (h : ∀ k, k < n → ∀ j, j < n → B k j = B' k j) (i j : Nat) (hj : j < n) :
    mmul n A B i j = mmul n A B' i j :=
  sumTo_congr _ _ n (fun k hk => by show A i k * B k j = A i k * B' k j; rw [h k hk j hj])

theorem mmul_scalar_left (n : Nat) (S B : Mat) (c : Int) (hS : ScalarId n c S)
    (i : Nat) (hi : i < n) (j : Nat) : mmul n S B i j = c * B i j := by
  show sumTo n (fun k => S i k * B k j) = c * B i j
  rw [sumTo_congr (fun k => S i k * B k j) (fun k => delta i k * (c * B k j)) n (fun k hk => by
    rw [hS i hi k hk]
    unfold delta
    by_cases e : i = k
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul]
    · rw [ite_eq_right e, ite_eq_right e, Int.zero_mul, Int.zero_mul])]
  exact sumTo_delta (fun k => c * B k j) i n hi

theorem mmul_smul_right (n : Nat) (A B : Mat) (c : Int) (i j : Nat) :
    mmul n A (fun k l => c * B k l) i j = c * mmul n A B i j := by
  show sumTo n (fun k => A i k * (c * B k j)) = c * sumTo n (fun k => A i k * B k j)
  rw [← sumTo_mul_left]
  exact sumTo_congr _ _ n (fun k _ => Int.mul_left_comm _ _ _)

theorem scalarId_sandwich (n : Nat) (X Y U W : Mat) (a b : Int)
    (hU : ScalarId n a (mmul n Y U)) (hW : ScalarId n b (mmul n X W)) :
    ScalarId n (a * b) (mmul n (mmul n X Y) (mmul n U W)) := by
  intro i hi j hj
  rw [mmul_assoc]
  have h1 : ∀ k, k < n → ∀ l, l < n → mmul n Y (mmul n U W) k l = a * W k l := by
    intro k hk l _
    rw [← mmul_assoc]
    exact mmul_scalar_left n (mmul n Y U) W a hU k hk l
  rw [mmul_congr_right n X (mmul n Y (mmul n U W)) (fun k l => a * W k l) h1 i j hj,
    mmul_smul_right, hW i hi j hj]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e, Int.mul_zero]

theorem quasiInv_mul (n : Nat) (P Qp R Qr : Mat) (cp cr : Int)
    (hP : QuasiInv n P Qp cp) (hR : QuasiInv n R Qr cr) :
    QuasiInv n (mmul n P R) (mmul n Qr Qp) (cr * cp) := by
  refine ⟨fun e => ?_, ?_, ?_⟩
  · rcases Int.mul_eq_zero.mp e with h | h
    · exact hR.1 h
    · exact hP.1 h
  · have := scalarId_sandwich n Qr Qp P R cp cr hP.2.1 hR.2.1
    rw [Int.mul_comm] at this
    exact this
  · exact scalarId_sandwich n P R Qr Qp cr cp hR.2.2 hP.2.2

theorem comb_scalar (n : Nat) (x : Vec) (B : Mat) (c : Int) (hB : ScalarId n c B)
    (j : Nat) (hj : j < n) : comb n x B j = c * x j := by
  show sumTo n (fun i => x i * B i j) = c * x j
  rw [sumTo_congr (fun i => x i * B i j) (fun i => delta j i * (c * x i)) n (fun i hi => by
    rw [hB i hi j hj]
    unfold delta
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul, Int.mul_comm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm), Int.mul_zero, Int.zero_mul])]
  exact sumTo_delta (fun i => c * x i) j n hj

theorem quasiInv_rowIndep (n : Nat) (P Q : Mat) (c : Int) (h : QuasiInv n P Q c) : RowIndep n P := by
  intro v ⟨i0, hi0, hv0⟩
  rcases zero_or_witness (comb n v P) n with hz | hw
  · have h0 : comb n (comb n v P) Q i0 = 0 := by
      show sumTo n (fun r => comb n v P r * Q r i0) = 0
      rw [sumTo_congr _ (fun _ => 0) n (fun r hr => by rw [hz r hr, Int.zero_mul]), sumTo_zero]
    rw [comb_assoc, comb_scalar n v (mmul n P Q) c h.2.2 i0 hi0] at h0
    exact absurd (int_cancel_zero c (v i0) h.1 h0) hv0
  · exact hw

theorem rowIndep_mmul (n : Nat) (R P : Mat) (hR : RowIndep n R) (hP : RowIndep n P) :
    RowIndep n (mmul n R P) := by
  intro v hv
  obtain ⟨r, hr, hvr⟩ := hR v hv
  obtain ⟨s, hs, hvs⟩ := hP (comb n v R) ⟨r, hr, hvr⟩
  refine ⟨s, hs, ?_⟩
  rw [← comb_assoc n v R P s]
  exact hvs

theorem diagForm_of_cong (n : Nat) (A P R : Mat) (d : Vec)
    (hd : DiagForm n (cong n P A) R d) : DiagForm n A (mmul n R P) d := by
  intro y
  rw [quad_congr_vec n A (comb n y (mmul n R P)) (comb n (comb n y R) P)
      (fun j _ => (comb_assoc n y R P j).symm),
    quad_cong n A P (comb n y R)]
  exact hd y

theorem diagForm_of_diagonalizes (n : Nat) (A P : Mat) (d : Vec)
    (hd : Diagonalizes n A P d) : DiagForm n A P d := by
  intro y
  rw [quad_cong n A P y]
  unfold quad bil mv
  exact sumTo_congr _ _ n (fun i hi => by
    show y i * sumTo n (fun j => cong n P A i j * y j) = d i * (y i * y i)
    rw [sumTo_congr (fun j => cong n P A i j * y j) (fun j => delta i j * (d i * y j)) n
        (fun j hj => by
          rw [hd i hi j hj]
          unfold delta
          by_cases e : i = j
          · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul]
          · rw [ite_eq_right e, ite_eq_right e, Int.zero_mul, Int.zero_mul]),
      sumTo_delta (fun j => d i * y j) i n hi, Int.mul_left_comm])

theorem quad_negM (n : Nat) (A : Mat) (x : Vec) : quad n (negM A) x = -quad n A x := by
  unfold quad bil mv
  rw [← sumTo_neg]
  exact sumTo_congr _ _ n (fun i _ => by
    show x i * sumTo n (fun j => -(A i j) * x j) = -(x i * sumTo n (fun j => A i j * x j))
    rw [sumTo_congr (fun j => -(A i j) * x j) (fun j => -(A i j * x j)) n (fun j _ => Int.neg_mul _ _),
      sumTo_neg, Int.mul_neg])

theorem quad_scaleM (n : Nat) (s : Int) (A : Mat) (x : Vec) :
    quad n (scaleM s A) x = s * quad n A x := by
  unfold quad bil mv
  rw [← sumTo_mul_left]
  exact sumTo_congr _ _ n (fun i _ => by
    show x i * sumTo n (fun j => (s * A i j) * x j) = s * (x i * sumTo n (fun j => A i j * x j))
    rw [sumTo_congr (fun j => (s * A i j) * x j) (fun j => s * (A i j * x j)) n
        (fun j _ => Int.mul_assoc _ _ _),
      sumTo_mul_left, Int.mul_left_comm])

theorem quad_scale_vec (n : Nat) (A : Mat) (c : Int) (x : Vec) :
    quad n A (fun i => c * x i) = c * c * quad n A x := by
  unfold quad bil mv
  rw [← sumTo_mul_left]
  exact sumTo_congr _ _ n (fun i _ => by
    show c * x i * sumTo n (fun j => A i j * (c * x j)) =
      c * c * (x i * sumTo n (fun j => A i j * x j))
    rw [sumTo_congr (fun j => A i j * (c * x j)) (fun j => c * (A i j * x j)) n
        (fun j _ => Int.mul_left_comm _ _ _),
      sumTo_mul_left, Int.mul_assoc, Int.mul_left_comm (x i), ← Int.mul_assoc])

theorem quad_add_mat (n : Nat) (A B : Mat) (x : Vec) :
    quad n (fun i j => A i j + B i j) x = quad n A x + quad n B x := by
  unfold quad bil mv
  rw [← sumTo_add]
  exact sumTo_congr _ _ n (fun i _ => by
    show x i * sumTo n (fun j => (A i j + B i j) * x j) =
      x i * sumTo n (fun j => A i j * x j) + x i * sumTo n (fun j => B i j * x j)
    rw [sumTo_congr (fun j => (A i j + B i j) * x j) (fun j => A i j * x j + B i j * x j) n
        (fun j _ => Int.add_mul _ _ _),
      sumTo_add, Int.mul_add])

theorem diagForm_negM (n : Nat) (A P : Mat) (d : Vec) (h : DiagForm n A P d) :
    DiagForm n (negM A) P (fun i => -d i) := by
  intro y
  rw [quad_negM, h y, ← sumTo_neg]
  exact sumTo_congr _ _ n (fun i _ => (Int.neg_mul _ _).symm)

theorem diagForm_scaleM (n : Nat) (s : Int) (A P : Mat) (d : Vec) (h : DiagForm n A P d) :
    DiagForm n (scaleM s A) P (fun i => s * d i) := by
  intro y
  rw [quad_scaleM, h y, ← sumTo_mul_left]
  exact sumTo_congr _ _ n (fun i _ => (Int.mul_assoc _ _ _).symm)

theorem quad_succ_sym (n : Nat) (A : Mat) (hA : Sym (n + 1) A) (z : Vec) :
    quad (n + 1) A z =
      quad n A z + 2 * z n * sumTo n (fun i => z i * A i n) + A n n * (z n * z n) := by
  unfold quad bil mv
  show sumTo n (fun i => z i * (sumTo n (fun j => A i j * z j) + A i n * z n)) +
      z n * (sumTo n (fun j => A n j * z j) + A n n * z n) = _
  have h1 : sumTo n (fun i => z i * (sumTo n (fun j => A i j * z j) + A i n * z n)) =
      sumTo n (fun i => z i * sumTo n (fun j => A i j * z j)) +
      sumTo n (fun i => z i * A i n) * z n := by
    rw [sumTo_congr _ (fun i => z i * sumTo n (fun j => A i j * z j) + z i * A i n * z n) n
        (fun i _ => by rw [Int.mul_add, Int.mul_assoc]),
      sumTo_add, sumTo_mul_right]
  have h2 : sumTo n (fun j => A n j * z j) = sumTo n (fun i => z i * A i n) :=
    sumTo_congr _ _ n (fun j hj => by
      rw [hA n (Nat.lt_succ_self n) j (Nat.lt_succ_of_lt hj), Int.mul_comm])
  rw [h1, h2, Int.mul_add]
  have s_comm : sumTo n (fun i => z i * A i n) * z n = z n * sumTo n (fun i => z i * A i n) :=
    Int.mul_comm _ _
  have t_eq : z n * (A n n * z n) = A n n * (z n * z n) := by
    rw [Int.mul_left_comm]
  rw [s_comm, t_eq]
  have htwo : 2 * z n * sumTo n (fun i => z i * A i n) =
      z n * sumTo n (fun i => z i * A i n) + z n * sumTo n (fun i => z i * A i n) := by
    rw [show (2 : Int) * z n = z n + z n by omega, Int.add_mul]
  rw [htwo]
  omega

/-! ## Section 2: Constructive Integer Linear Dependence & Sylvester Inertia Exchange -/

def boolInd (b : Bool) : Int := if b then 1 else 0

def cntTo (m : Nat) (S : Nat → Bool) : Int := sumTo m (fun i => boolInd (S i))

def Supp (m : Nat) (S : Nat → Bool) (c : Vec) : Prop :=
  ∀ i, i < m → S i = false → c i = 0

def dropB (S : Nat → Bool) (p : Nat) : Nat → Bool :=
  fun i => if i = p then false else S i

def catV (k : Nat) (V W : Mat) : Mat :=
  fun i => if i < k then V i else W (i - k)

def catB (k : Nat) (S T : Nat → Bool) : Nat → Bool :=
  fun i => if i < k then S i else T (i - k)

theorem cnt_pos_witness (S : Nat → Bool) :
    ∀ m : Nat, 0 < cntTo m S → ∃ i, i < m ∧ S i = true
  | 0, h => absurd h (Int.lt_irrefl 0)
  | m + 1, h => by
    cases hs : S m with
    | true => exact ⟨m, Nat.lt_succ_self m, hs⟩
    | false =>
      have e : cntTo (m + 1) S = cntTo m S := by
        show sumTo m (fun i => boolInd (S i)) + boolInd (S m) = sumTo m (fun i => boolInd (S i))
        rw [hs]
        exact Int.add_zero _
      rw [e] at h
      obtain ⟨i, hi, hsi⟩ := cnt_pos_witness S m h
      exact ⟨i, Nat.lt_succ_of_lt hi, hsi⟩

theorem cnt_drop (S : Nat → Bool) (p m : Nat) (hp : p < m) (hs : S p = true) :
    cntTo m S = cntTo m (dropB S p) + 1 := by
  have hpt : ∀ i, i < m → boolInd (S i) = boolInd (dropB S p i) + (if i = p then 1 else 0) := by
    intro i _
    by_cases h : i = p
    · subst h
      unfold dropB
      rw [ite_eq_left rfl, ite_eq_left rfl, hs]
      rfl
    · unfold dropB
      rw [ite_eq_right h, ite_eq_right h]
      exact (Int.add_zero _).symm
  unfold cntTo
  rw [sumTo_congr _ (fun i => boolInd (dropB S p i) + (if i = p then 1 else 0)) m hpt,
    sumTo_add, sumTo_single p m hp]

theorem cnt_cat (k l : Nat) (S T : Nat → Bool) :
    cntTo (k + l) (catB k S T) = cntTo k S + cntTo l T := by
  unfold cntTo
  rw [sumTo_split]
  have h1 : sumTo k (fun i => boolInd (catB k S T i)) = sumTo k (fun i => boolInd (S i)) :=
    sumTo_congr _ _ k (fun i hi => by unfold catB; rw [ite_eq_left hi])
  have h2 : sumTo l (fun i => boolInd (catB k S T (k + i))) = sumTo l (fun i => boolInd (T i)) :=
    sumTo_congr _ _ l (fun i _ => by
      unfold catB
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k i)), Nat.add_sub_cancel_left])
  rw [h1, h2]

theorem comb_cat (k l : Nat) (e : Vec) (V W : Mat) (r : Nat) :
    comb (k + l) e (catV k V W) r = comb k e V r + comb l (fun i => e (k + i)) W r := by
  unfold comb
  rw [sumTo_split]
  have h1 : sumTo k (fun i => e i * catV k V W i r) = sumTo k (fun i => e i * V i r) :=
    sumTo_congr _ _ k (fun i hi => by unfold catV; rw [ite_eq_left hi])
  have h2 : sumTo l (fun i => e (k + i) * catV k V W (k + i) r) =
      sumTo l (fun i => e (k + i) * W i r) :=
    sumTo_congr _ _ l (fun i _ => by
      unfold catV
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k i)), Nat.add_sub_cancel_left])
  rw [h1, h2]

theorem comb_neg (l : Nat) (d : Vec) (W : Mat) (r : Nat) :
    comb l (fun i => -d i) W r = -comb l d W r := by
  unfold comb
  rw [sumTo_congr _ (fun i => -(d i * W i r)) l (fun i _ => Int.neg_mul _ _), sumTo_neg]

theorem comb_zero_coeffs (k : Nat) (c : Vec) (V : Mat) (h : ∀ i, i < k → c i = 0) (r : Nat) :
    comb k c V r = 0 := by
  unfold comb
  rw [sumTo_congr _ (fun _ => 0) k (fun i hi => by rw [h i hi, Int.zero_mul]), sumTo_zero]

private theorem pivot_split (m : Nat) (V : Mat) (c : Vec) (p : Nat) (hp : p < m) (r : Nat) :
    sumTo m (fun i => (V p 0 * c i - sumTo m (fun j => c j * V j 0) * delta p i) * V i r) =
      V p 0 * sumTo m (fun i => c i * V i r) - sumTo m (fun j => c j * V j 0) * V p r := by
  rw [sumTo_congr _
      (fun i => V p 0 * (c i * V i r) - sumTo m (fun j => c j * V j 0) * (delta p i * V i r)) m
      (fun i _ => by rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]),
    sumTo_sub, sumTo_mul_left, sumTo_mul_left, sumTo_delta (fun k => V k r) p m hp]

private theorem eliminated_split (m : Nat) (V : Mat) (c : Vec) (p r : Nat) :
    sumTo m (fun i => c i * (V p 0 * V i (r + 1) - V i 0 * V p (r + 1))) =
      V p 0 * sumTo m (fun i => c i * V i (r + 1)) - sumTo m (fun j => c j * V j 0) * V p (r + 1) := by
  rw [sumTo_congr _
      (fun i => V p 0 * (c i * V i (r + 1)) - (c i * V i 0) * V p (r + 1)) m
      (fun i _ => by rw [Int.mul_sub, Int.mul_left_comm (c i), Int.mul_assoc]),
    sumTo_sub, sumTo_mul_left, sumTo_mul_right]

theorem integer_dependency_exists : ∀ (n m : Nat) (V : Mat) (S : Nat → Bool),
    (n : Int) < cntTo m S →
      ∃ c : Vec, Supp m S c ∧ (∃ i, i < m ∧ c i ≠ 0) ∧ ∀ r, r < n → comb m c V r = 0
  | 0, m, V, S, h => by
    obtain ⟨i, hi, hs⟩ := cnt_pos_witness S m h
    refine ⟨fun j => if j = i then 1 else 0, ?_, ⟨i, hi, ?_⟩, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    · intro j _ hj
      show (if j = i then (1 : Int) else 0) = 0
      by_cases e : j = i
      · subst e; rw [hs] at hj; exact absurd hj Bool.noConfusion
      · rw [ite_eq_right e]
    · show (if i = i then (1 : Int) else 0) ≠ 0
      rw [ite_eq_left rfl]
      decide
  | n + 1, m, V, S, h => by
    rcases zero_or_witness (fun j => if S j = true then V j 0 else 0) m with hz | ⟨p, hp, hv⟩
    · have h' : (n : Int) < cntTo m S := by omega
      obtain ⟨c, hsupp, hnz, hc⟩ := integer_dependency_exists n m (fun i r => V i (r + 1)) S h'
      refine ⟨c, hsupp, hnz, fun r hr => ?_⟩
      cases r with
      | zero =>
        have hz0 : ∀ i, i < m → c i * V i 0 = 0 := by
          intro i hi
          cases hsi : S i with
          | true =>
            have e : (if S i = true then V i 0 else 0) = 0 := hz i hi
            rw [hsi, ite_eq_left rfl] at e
            rw [e, Int.mul_zero]
          | false => rw [hsupp i hi hsi, Int.zero_mul]
        show sumTo m (fun i => c i * V i 0) = 0
        rw [sumTo_congr _ (fun _ => 0) m hz0, sumTo_zero]
      | succ r => exact hc r (Nat.lt_of_succ_lt_succ hr)
    · have hsp : S p = true := by
        cases e : S p with
        | true => rfl
        | false =>
          exact absurd (show (if S p = true then V p 0 else 0) = 0 by
            rw [e, ite_eq_right Bool.false_ne_true]) hv
      have ha : V p 0 ≠ 0 := by
        intro e0
        apply hv
        show (if S p = true then V p 0 else 0) = 0
        rw [ite_eq_left hsp]
        exact e0
      have hcnt : (n : Int) < cntTo m (dropB S p) := by
        have e := cnt_drop S p m hp hsp
        omega
      obtain ⟨c, hsupp, ⟨i0, hi0, hci0⟩, hc⟩ :=
        integer_dependency_exists n m
          (fun i r => V p 0 * V i (r + 1) - V i 0 * V p (r + 1)) (dropB S p) hcnt
      have hcp : c p = 0 := hsupp p hp (by unfold dropB; rw [ite_eq_left rfl])
      have hip0 : i0 ≠ p := fun e => hci0 (by rw [e]; exact hcp)
      refine ⟨fun i => V p 0 * c i - sumTo m (fun j => c j * V j 0) * delta p i,
        ?_, ⟨i0, hi0, ?_⟩, ?_⟩
      · intro i hi hs
        by_cases hip : i = p
        · subst hip; rw [hsp] at hs; exact absurd hs Bool.noConfusion
        · have hci : c i = 0 := hsupp i hi (by unfold dropB; rw [ite_eq_right hip]; exact hs)
          show V p 0 * c i - sumTo m (fun j => c j * V j 0) * (if p = i then 1 else 0) = 0
          rw [hci, ite_eq_right (fun e => hip e.symm), Int.mul_zero, Int.mul_zero]
          rfl
      · show V p 0 * c i0 - sumTo m (fun j => c j * V j 0) * (if p = i0 then 1 else 0) ≠ 0
        rw [ite_eq_right (fun e => hip0 e.symm), Int.mul_zero, Int.sub_zero]
        intro h0
        exact hci0 (int_cancel_zero _ _ ha h0)
      · intro r hr
        show sumTo m (fun i => (V p 0 * c i - sumTo m (fun j => c j * V j 0) * delta p i) * V i r) = 0
        rw [pivot_split m V c p hp r]
        cases r with
        | zero =>
          rw [Int.mul_comm (V p 0), Int.sub_self]
        | succ r =>
          have e : sumTo m (fun i => c i * (V p 0 * V i (r + 1) - V i 0 * V p (r + 1))) = 0 :=
            hc r (Nat.lt_of_succ_lt_succ hr)
          rw [eliminated_split] at e
          exact e

theorem inertia_exchange_bound (n k l : Nat) (A V W : Mat) (S T : Nat → Bool)
    (hneg : ∀ c, Supp k S c → (∃ i, i < k ∧ c i ≠ 0) → quad n A (comb k c V) < 0)
    (hnn : ∀ d, Supp l T d → 0 ≤ quad n A (comb l d W))
    (hind : ∀ d, (∃ i, i < l ∧ d i ≠ 0) → ∃ r, r < n ∧ comb l d W r ≠ 0) :
    cntTo k S + cntTo l T ≤ n := by
  by_cases hlt : (n : Int) < cntTo k S + cntTo l T
  · rw [← cnt_cat] at hlt
    obtain ⟨e, hsupp, ⟨i0, hi0, he0⟩, hc⟩ :=
      integer_dependency_exists n (k + l) (catV k V W) (catB k S T) hlt
    have hrel : ∀ r, r < n → comb k e V r = comb l (fun i => -e (k + i)) W r := by
      intro r hr
      have h0 := hc r hr
      rw [comb_cat] at h0
      rw [comb_neg]
      omega
    have hsS : Supp k S e := fun i hi hs =>
      hsupp i (Nat.lt_of_lt_of_le hi (Nat.le_add_right k l)) (by unfold catB; rw [ite_eq_left hi]; exact hs)
    have hsT : Supp l T (fun i => -e (k + i)) := by
      intro i hi hs
      have h0 : e (k + i) = 0 := hsupp (k + i) (Nat.add_lt_add_left hi k) (by
        unfold catB
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k i)), Nat.add_sub_cancel_left]
        exact hs)
      show -e (k + i) = 0
      rw [h0]; rfl
    rcases zero_or_witness e k with hz | hw
    · have hge : k ≤ i0 := by
        rcases Nat.lt_or_ge i0 k with h1 | h1
        · exact absurd (hz i0 h1) he0
        · exact h1
      have hd : ∃ i, i < l ∧ (fun i => e (k + i)) i ≠ 0 :=
        ⟨i0 - k, Nat.sub_lt_left_of_lt_add hge hi0,
          by show e (k + (i0 - k)) ≠ 0; rw [Nat.add_sub_of_le hge]; exact he0⟩
      obtain ⟨r, hr, hne⟩ := hind _ hd
      have h0 := hc r hr
      rw [comb_cat, comb_zero_coeffs k e V hz r, Int.zero_add] at h0
      exact absurd h0 hne
    · have q1 := hneg e hsS hw
      have q2 := hnn _ hsT
      rw [quad_congr_vec n A _ _ hrel] at q1
      exact absurd (Int.lt_of_le_of_lt q2 q1) (Int.lt_irrefl 0)
  · exact Int.not_lt.mp hlt

/-! ### Signature and Inertia Indices -/

def negB (d : Vec) : Nat → Bool := fun i => decide (d i < 0)
def nnB (d : Vec) : Nat → Bool := fun i => decide (0 ≤ d i)
def posB (d : Vec) : Nat → Bool := fun i => decide (0 < d i)
def sgn (a : Int) : Int := if a < 0 then -1 else if 0 < a then 1 else 0

def negCount (n : Nat) (d : Vec) : Int := cntTo n (negB d)
def posCount (n : Nat) (d : Vec) : Int := cntTo n (posB d)
def sigOf (n : Nat) (d : Vec) : Int := posCount n d - negCount n d

theorem neg_count_plus_nonneg_count (n : Nat) (d : Vec) :
    cntTo n (negB d) + cntTo n (nnB d) = n := by
  unfold cntTo
  rw [← sumTo_add, sumTo_congr _ (fun _ => 1) n (fun i _ => by
    unfold negB nnB boolInd
    by_cases h : d i < 0
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl), sumTo_const_one]

theorem posCount_eq_negCount_neg (n : Nat) (d : Vec) :
    posCount n d = negCount n (fun i => -d i) := by
  unfold posCount negCount cntTo
  exact sumTo_congr _ _ n (fun i _ => by
    unfold posB negB boolInd
    by_cases h : 0 < d i
    · rw [decide_eq_true h, decide_eq_true (show -d i < 0 by omega)]
    · rw [decide_eq_false h, decide_eq_false (show ¬ (-d i < 0) by omega)])

theorem negCount_eq_posCount_neg (n : Nat) (d : Vec) :
    negCount n d = posCount n (fun i => -d i) := by
  unfold posCount negCount cntTo
  exact sumTo_congr _ _ n (fun i _ => by
    unfold posB negB boolInd
    by_cases h : d i < 0
    · rw [decide_eq_true h, decide_eq_true (show 0 < -d i by omega)]
    · rw [decide_eq_false h, decide_eq_false (show ¬ (0 < -d i) by omega)])

theorem sigOf_eq_sum_sgn (n : Nat) (d : Vec) :
    sigOf n d = sumTo n (fun i => sgn (d i)) := by
  unfold sigOf posCount negCount cntTo
  rw [← sumTo_sub]
  exact sumTo_congr _ _ n (fun i _ => by
    unfold posB negB boolInd sgn
    by_cases hneg : d i < 0
    · rw [ite_eq_left hneg, decide_eq_true hneg, decide_eq_false (by omega)]; rfl
    · by_cases hpos : 0 < d i
      · rw [ite_eq_right hneg, ite_eq_left hpos, decide_eq_false hneg, decide_eq_true hpos]; rfl
      · rw [ite_eq_right hneg, ite_eq_right hpos, decide_eq_false hneg, decide_eq_false hpos]; rfl)

theorem diag_negative_on_negB (n : Nat) (A P : Mat) (d : Vec) (hd : DiagForm n A P d) :
    ∀ c, Supp n (negB d) c → (∃ i, i < n ∧ c i ≠ 0) → quad n A (comb n c P) < 0 := by
  intro c hs ⟨i0, hi0, hc0⟩
  rw [hd c]
  apply sumTo_neg_strict
  · intro i hi
    cases hb : negB d i with
    | false =>
      rw [hs i hi hb]
      show d i * (0 * 0) ≤ 0
      rw [Int.mul_zero, Int.mul_zero]
      exact Int.le_refl 0
    | true =>
      have hneg : d i < 0 := of_decide_eq_true hb
      have := Int.mul_nonneg (show 0 ≤ -d i by omega) (sq_nonneg (c i))
      rw [Int.neg_mul] at this
      omega
  · refine ⟨i0, hi0, ?_⟩
    cases hb : negB d i0 with
    | false => exact absurd (hs i0 hi0 hb) hc0
    | true =>
      have hneg : d i0 < 0 := of_decide_eq_true hb
      have := Int.mul_pos (show 0 < -d i0 by omega) (sq_pos (c i0) hc0)
      rw [Int.neg_mul] at this
      omega

theorem diag_nonneg_on_nnB (n : Nat) (A P : Mat) (d : Vec) (hd : DiagForm n A P d) :
    ∀ c, Supp n (nnB d) c → 0 ≤ quad n A (comb n c P) := by
  intro c hs
  rw [hd c]
  apply sumTo_nonneg
  intro i hi
  cases hb : nnB d i with
  | false =>
    rw [hs i hi hb]
    show 0 ≤ d i * (0 * 0)
    rw [Int.mul_zero, Int.mul_zero]
    exact Int.le_refl 0
  | true => exact Int.mul_nonneg (of_decide_eq_true hb) (sq_nonneg (c i))

theorem negCount_le_of_diag (n : Nat) (A P Q : Mat) (d e : Vec)
    (hQ : RowIndep n Q) (hdP : DiagForm n A P d) (hdQ : DiagForm n A Q e) :
    negCount n d ≤ negCount n e := by
  have hb := inertia_exchange_bound n n n A P Q (negB d) (nnB e)
    (diag_negative_on_negB n A P d hdP) (diag_nonneg_on_nnB n A Q e hdQ) hQ
  have hc := neg_count_plus_nonneg_count n e
  unfold negCount
  omega

theorem sylvester_neg_invariant (n : Nat) (A P Q : Mat) (d e : Vec)
    (hP : RowIndep n P) (hQ : RowIndep n Q) (hdP : DiagForm n A P d) (hdQ : DiagForm n A Q e) :
    negCount n d = negCount n e := by
  have h1 := negCount_le_of_diag n A P Q d e hQ hdP hdQ
  have h2 := negCount_le_of_diag n A Q P e d hP hdQ hdP
  omega

theorem sylvester_pos_invariant (n : Nat) (A P Q : Mat) (d e : Vec)
    (hP : RowIndep n P) (hQ : RowIndep n Q) (hdP : DiagForm n A P d) (hdQ : DiagForm n A Q e) :
    posCount n d = posCount n e := by
  rw [posCount_eq_negCount_neg, posCount_eq_negCount_neg]
  exact sylvester_neg_invariant n (negM A) P Q _ _ hP hQ
    (diagForm_negM n A P d hdP) (diagForm_negM n A Q e hdQ)

theorem sylvester_sig_invariant (n : Nat) (A P Q : Mat) (d e : Vec)
    (hP : RowIndep n P) (hQ : RowIndep n Q) (hdP : DiagForm n A P d) (hdQ : DiagForm n A Q e) :
    sigOf n d = sigOf n e := by
  unfold sigOf
  rw [sylvester_pos_invariant n A P Q d e hP hQ hdP hdQ,
    sylvester_neg_invariant n A P Q d e hP hQ hdP hdQ]

/-! ## Section 3: Constructive Pure-Integer Lagrange Diagonalization & `matSig` / `intSig` -/

def findNonzero : Nat → Vec → Option Nat
  | 0, _ => none
  | n + 1, f => if f n ≠ 0 then some n else findNonzero n f

theorem findNonzero_none (f : Vec) :
    ∀ n, findNonzero n f = none → ∀ i, i < n → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    unfold findNonzero at h
    by_cases hn : f n ≠ 0
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      rcases Nat.lt_or_ge i n with hlt | hge
      · exact findNonzero_none f n h i hlt
      · have : i = n := by omega
        rw [this]
        exact Decidable.of_not_not hn

theorem findNonzero_some (f : Vec) :
    ∀ n k, findNonzero n f = some k → k < n ∧ f k ≠ 0
  | 0, _, h => by cases h
  | n + 1, k, h => by
    unfold findNonzero at h
    by_cases hn : f n ≠ 0
    · rw [ite_eq_left hn] at h
      cases h
      exact ⟨Nat.lt_succ_self n, hn⟩
    · rw [ite_eq_right hn] at h
      obtain ⟨hk, hfk⟩ := findNonzero_some f n k h
      exact ⟨Nat.lt_succ_of_lt hk, hfk⟩

def liftP (n : Nat) (P : Mat) : Mat :=
  fun i j => if i < n ∧ j < n then P i j else if i = n ∧ j = n then 1 else 0

def liftQ (n : Nat) (Q : Mat) (c : Int) : Mat :=
  fun i j => if i < n ∧ j < n then Q i j else if i = n ∧ j = n then c else 0

theorem comb_liftP_lt (n : Nat) (P : Mat) (y : Vec) (r : Nat) (hr : r < n) :
    comb (n + 1) y (liftP n P) r = comb n y P r := by
  show sumTo n (fun i => y i * liftP n P i r) + y n * liftP n P n r = sumTo n (fun i => y i * P i r)
  have h1 : sumTo n (fun i => y i * liftP n P i r) = sumTo n (fun i => y i * P i r) :=
    sumTo_congr _ _ n (fun i hi => by unfold liftP; rw [ite_eq_left ⟨hi, hr⟩])
  have h2 : liftP n P n r = 0 := by
    unfold liftP
    rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_right (fun h => by omega)]
  rw [h1, h2, Int.mul_zero, Int.add_zero]

theorem comb_liftP_last (n : Nat) (P : Mat) (y : Vec) :
    comb (n + 1) y (liftP n P) n = y n := by
  show sumTo n (fun i => y i * liftP n P i n) + y n * liftP n P n n = y n
  have h1 : sumTo n (fun i => y i * liftP n P i n) = 0 := by
    rw [sumTo_congr _ (fun _ => 0) n (fun i hi => by
      unfold liftP
      rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_right (fun h => by omega), Int.mul_zero]),
      sumTo_zero]
  have h2 : liftP n P n n = 1 := by
    unfold liftP
    rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_left ⟨rfl, rfl⟩]
  rw [h1, h2, Int.mul_one, Int.zero_add]

theorem lift_quasiInv (n : Nat) (P Q : Mat) (c : Int) (h : QuasiInv n P Q c) :
    QuasiInv (n + 1) (liftP n P) (liftQ n Q c) c := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i hi j hj
    show sumTo n (fun k => liftQ n Q c i k * liftP n P k j) + liftQ n Q c i n * liftP n P n j = _
    rcases Nat.lt_or_ge i n with hin | hin
    · rcases Nat.lt_or_ge j n with hjn | hjn
      · have h1 : sumTo n (fun k => liftQ n Q c i k * liftP n P k j) = mmul n Q P i j :=
          sumTo_congr _ _ n (fun k hk => by unfold liftQ liftP; rw [ite_eq_left ⟨hin, hk⟩, ite_eq_left ⟨hk, hjn⟩])
        have h2 : liftP n P n j = 0 := by
          unfold liftP; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_right (fun h => by omega)]
        rw [h1, h2, Int.mul_zero, Int.add_zero, h.2.1 i hin j hjn]
      · have hjEq : j = n := by omega
        subst j
        have h1 : sumTo n (fun k => liftQ n Q c i k * liftP n P k n) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
            unfold liftP; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_right (fun h => by omega), Int.mul_zero]),
            sumTo_zero]
        have h2 : liftQ n Q c i n = 0 := by
          unfold liftQ; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_right (fun h => by omega)]
        rw [h1, h2, Int.zero_mul, Int.add_zero, ite_eq_right (by omega)]
    · have hiEq : i = n := by omega
      subst i
      have h1 : sumTo n (fun k => liftQ n Q c n k * liftP n P k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold liftQ; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_right (fun h => by omega), Int.zero_mul]),
          sumTo_zero]
      rw [h1, Int.zero_add]
      by_cases hji : n = j
      · subst j
        unfold liftQ liftP
        simp only [Nat.lt_irrefl, ↓reduceIte, and_self, Int.mul_one]
      · have h2 : liftP n P n j = 0 := by
          unfold liftP
          simp only [Nat.lt_irrefl, false_and, ↓reduceIte, true_and, Ne.symm hji]
        rw [h2, Int.mul_zero, ite_eq_right hji]
  · intro i hi j hj
    show sumTo n (fun k => liftP n P i k * liftQ n Q c k j) + liftP n P i n * liftQ n Q c n j = _
    rcases Nat.lt_or_ge i n with hin | hin
    · rcases Nat.lt_or_ge j n with hjn | hjn
      · have h1 : sumTo n (fun k => liftP n P i k * liftQ n Q c k j) = mmul n P Q i j :=
          sumTo_congr _ _ n (fun k hk => by unfold liftP liftQ; rw [ite_eq_left ⟨hin, hk⟩, ite_eq_left ⟨hk, hjn⟩])
        have h2 : liftQ n Q c n j = 0 := by
          unfold liftQ; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_right (fun h => by omega)]
        rw [h1, h2, Int.mul_zero, Int.add_zero, h.2.2 i hin j hjn]
      · have hjEq : j = n := by omega
        subst j
        have h1 : sumTo n (fun k => liftP n P i k * liftQ n Q c k n) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
            unfold liftQ; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_right (fun h => by omega), Int.mul_zero]),
            sumTo_zero]
        have h2 : liftP n P i n = 0 := by
          unfold liftP; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_right (fun h => by omega)]
        rw [h1, h2, Int.zero_mul, Int.add_zero, ite_eq_right (by omega)]
    · have hiEq : i = n := by omega
      subst i
      have h1 : sumTo n (fun k => liftP n P n k * liftQ n Q c k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold liftP; rw [ite_eq_right (fun h => Nat.lt_irrefl n h.1), ite_eq_right (fun h => by omega), Int.zero_mul]),
          sumTo_zero]
      rw [h1, Int.zero_add]
      by_cases hji : n = j
      · subst j
        unfold liftP liftQ
        simp only [Nat.lt_irrefl, ↓reduceIte, and_self, Int.one_mul]
      · have h2 : liftQ n Q c n j = 0 := by
          unfold liftQ
          simp only [Nat.lt_irrefl, false_and, ↓reduceIte, true_and, Ne.symm hji]
        rw [h2, Int.mul_zero, ite_eq_right hji]

/-- Elimination congruence for non-zero pivot `a = A n n ≠ 0`. -/
def elimE (n : Nat) (A : Mat) : Mat :=
  fun i j =>
    if i < n then (if j = i then A n n else if j = n then -(A i n) else 0)
    else if j = n then 1 else 0

def elimF (n : Nat) (A : Mat) : Mat :=
  fun i j =>
    if i < n then (if j = i then 1 else if j = n then A i n else 0)
    else if j = n then A n n else 0

def schurMat (n : Nat) (A : Mat) : Mat :=
  fun i j => A n n * (A n n * A i j - A i n * A j n)

theorem schurMat_sym (n : Nat) (A : Mat) (hA : Sym (n + 1) A) : Sym n (schurMat n A) := by
  intro i hi j hj
  unfold schurMat
  rw [hA i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj), Int.mul_comm (A i n) (A j n)]

theorem elimE_quasiInv (n : Nat) (A : Mat) (ha : A n n ≠ 0) :
    QuasiInv (n + 1) (elimE n A) (elimF n A) (A n n) := by
  refine ⟨ha, ?_, ?_⟩
  · intro i hi j hj
    show sumTo n (fun k => elimF n A i k * elimE n A k j) + elimF n A i n * elimE n A n j = _
    rcases Nat.lt_or_ge i n with hin | hin
    · have h1 : sumTo n (fun k => elimF n A i k * elimE n A k j) =
          if j = i then A n n else if j = n then -(A i n) else 0 := by
        rw [sumTo_congr _ (fun k => delta i k * (if j = k then A n n else if j = n then -(A k n) else 0)) n
            (fun k hk => by
              unfold elimF elimE delta
              by_cases e : k = i
              · subst k; simp [hin]
              · have hne : i ≠ k := fun h => e h.symm
                have hkn : k ≠ n := Nat.ne_of_lt hk
                simp [hin, hk, e, hne, hkn]),
          sumTo_delta _ i n hin]
      have h2 : elimF n A i n * elimE n A n j = if j = n then A i n else 0 := by
        unfold elimF elimE
        have hni : n ≠ i := Nat.ne_of_gt hin
        by_cases hjn : j = n <;> simp [hin, hni, hjn]
      rw [h1, h2]
      by_cases hij : i = j
      · subst j; have : i ≠ n := Nat.ne_of_lt hin; simp [this]
      · have hji : j ≠ i := fun h => hij h.symm
        by_cases hjn : j = n <;> simp [hij, hji, hjn]
        omega
    · have hiEq : i = n := by omega
      subst i
      have h1 : sumTo n (fun k => elimF n A n k * elimE n A k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold elimF; have : k ≠ n := Nat.ne_of_lt hk; simp [this]), sumTo_zero]
      rw [h1, Int.zero_add]
      unfold elimF elimE
      by_cases hij : n = j
      · subst j; simp
      · have hjn : j ≠ n := fun h => hij h.symm; simp [hij, hjn]
  · intro i hi j hj
    show sumTo n (fun k => elimE n A i k * elimF n A k j) + elimE n A i n * elimF n A n j = _
    rcases Nat.lt_or_ge i n with hin | hin
    · have h1 : sumTo n (fun k => elimE n A i k * elimF n A k j) =
          A n n * (if j = i then 1 else if j = n then A i n else 0) := by
        rw [sumTo_congr _ (fun k => delta i k * (A n n * (if j = k then 1 else if j = n then A k n else 0))) n
            (fun k hk => by
              unfold elimE elimF delta
              by_cases e : k = i
              · subst k; simp [hin]
              · have hne : i ≠ k := fun h => e h.symm
                have hkn : k ≠ n := Nat.ne_of_lt hk
                simp [hin, hk, e, hne, hkn]),
          sumTo_delta _ i n hin]
      have h2 : elimE n A i n * elimF n A n j = -(A i n) * (if j = n then A n n else 0) := by
        unfold elimE elimF
        have hni : n ≠ i := Nat.ne_of_gt hin
        simp [hin, hni]
      rw [h1, h2]
      by_cases hij : i = j
      · subst j; have : i ≠ n := Nat.ne_of_lt hin; simp [this]
      · have hji : j ≠ i := fun h => hij h.symm
        by_cases hjn : j = n
        · subst j
          have h1' : i ≠ n := Nat.ne_of_lt hin
          have h2' : n ≠ i := Nat.ne_of_gt hin
          simp [h1', h2', Int.neg_mul, Int.mul_comm (A i n) (A n n)]; omega
        · simp [hij, hji, hjn]
    · have hiEq : i = n := by omega
      subst i
      have h1 : sumTo n (fun k => elimE n A n k * elimF n A k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold elimE; have : k ≠ n := Nat.ne_of_lt hk; simp [this]), sumTo_zero]
      rw [h1, Int.zero_add]
      unfold elimE elimF
      by_cases hij : n = j
      · subst j; simp
      · have hjn : j ≠ n := fun h => hij h.symm; simp [hij, hjn]

theorem comb_elimE_lt (n : Nat) (A : Mat) (u : Vec) (r : Nat) (hr : r < n) :
    comb (n + 1) u (elimE n A) r = A n n * u r := by
  show sumTo n (fun i => u i * elimE n A i r) + u n * elimE n A n r = A n n * u r
  have h1 : sumTo n (fun i => u i * elimE n A i r) = A n n * u r := by
    rw [sumTo_congr _ (fun i => delta r i * (A n n * u i)) n (fun i hi => by
      unfold elimE delta
      rw [ite_eq_left hi]
      by_cases e : r = i
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul, Int.mul_comm]
      · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right e, Int.mul_zero, Int.zero_mul]),
      sumTo_delta (fun i => A n n * u i) r n hr]
  have h2 : elimE n A n r = 0 := by
    unfold elimE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_right (by omega)]
  rw [h1, h2, Int.mul_zero, Int.add_zero]

theorem comb_elimE_last (n : Nat) (A : Mat) (u : Vec) :
    comb (n + 1) u (elimE n A) n = u n - sumTo n (fun i => u i * A i n) := by
  show sumTo n (fun i => u i * elimE n A i n) + u n * elimE n A n n = _
  have h1 : sumTo n (fun i => u i * elimE n A i n) = -sumTo n (fun i => u i * A i n) := by
    rw [← sumTo_neg]
    exact sumTo_congr _ _ n (fun i hi => by
      unfold elimE
      rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left rfl, Int.mul_neg])
  have h2 : elimE n A n n = 1 := by
    unfold elimE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  rw [h1, h2, Int.mul_one]
  omega

theorem quad_schur_identity (n : Nat) (A : Mat) (hA : Sym (n + 1) A) (u : Vec) :
    quad (n + 1) A (comb (n + 1) u (elimE n A)) =
      quad n (schurMat n A) u + A n n * (u n * u n) := by
  let a := A n n
  let S := sumTo n (fun i => u i * A i n)
  rw [quad_succ_sym n A hA]
  have hzlt : ∀ r, r < n → comb (n + 1) u (elimE n A) r = a * u r := comb_elimE_lt n A u
  have hzn : comb (n + 1) u (elimE n A) n = u n - S := comb_elimE_last n A u
  have hq0 : quad n A (comb (n + 1) u (elimE n A)) = a * a * quad n A u := by
    rw [quad_congr_vec n A _ (fun r => a * u r) hzlt, quad_scale_vec]
  have hlin : sumTo n (fun i => comb (n + 1) u (elimE n A) i * A i n) = a * S := by
    rw [sumTo_congr _ (fun i => a * (u i * A i n)) n (fun i hi => by
      rw [hzlt i hi, Int.mul_assoc]), sumTo_mul_left]
  have hschur : quad n (schurMat n A) u = a * a * quad n A u - a * (S * S) := by
    unfold quad bil mv schurMat
    have hstep : ∀ i, i < n →
        u i * sumTo n (fun j => a * (a * A i j - A i n * A j n) * u j) =
        a * a * (u i * sumTo n (fun j => A i j * u j)) - a * (u i * A i n * S) := by
      intro i _
      rw [sumTo_congr _ (fun j => a * a * (A i j * u j) - a * A i n * (u j * A j n)) n
          (fun j _ => by
            rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc a a (A i j), Int.mul_assoc (a * a),
              ← Int.mul_assoc a (A i n) (A j n), Int.mul_assoc (a * A i n), Int.mul_comm (A j n) (u j)]),
        sumTo_sub, sumTo_mul_left, sumTo_mul_left, Int.mul_sub,
        Int.mul_left_comm (u i) (a * a),
        show u i * (a * A i n * S) = a * (u i * A i n * S) by
          rw [Int.mul_assoc a (A i n) S, Int.mul_left_comm (u i) a, ← Int.mul_assoc (u i) (A i n) S]]
    rw [sumTo_congr _ _ n hstep, sumTo_sub, sumTo_mul_left, sumTo_mul_left, sumTo_mul_right]
  rw [hq0, hlin, hzn, hschur]
  have halg : 2 * (u n - S) * (a * S) + a * ((u n - S) * (u n - S)) =
      a * (u n * u n) - a * (S * S) := by
    have e1 : (u n - S) * (u n - S) = u n * u n - 2 * u n * S + S * S := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (u n)]
      have : 2 * u n * S = u n * S + u n * S := by
        rw [show (2 : Int) * u n = u n + u n by omega, Int.add_mul]
      omega
    have e2 : 2 * (u n - S) * (a * S) = a * (2 * u n * S) - a * (2 * (S * S)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_left_comm (2 * u n) a S,
        Int.mul_left_comm (2 * S) a S, Int.mul_assoc 2 S S]
    have e3 : a * (2 * (S * S)) = a * (S * S) + a * (S * S) := by
      rw [show (2 : Int) * (S * S) = S * S + S * S by omega, Int.mul_add]
    rw [e1, e2, Int.mul_add, Int.mul_sub, e3]
    omega
  dsimp only [a, S] at halg ⊢
  omega

/-- Swap congruence exchanging indices `k` and `n` (`k < n`). -/
def swapIdx (k n i : Nat) : Nat :=
  if i = k then n else if i = n then k else i

def swapMat (k n : Nat) : Mat :=
  fun i j => if j = swapIdx k n i then 1 else 0

theorem swapIdx_lt (k n i : Nat) (hk : k < n) (hi : i < n + 1) : swapIdx k n i < n + 1 := by
  unfold swapIdx
  by_cases e1 : i = k
  · rw [ite_eq_left e1]; exact Nat.lt_succ_self n
  · by_cases e2 : i = n
    · rw [ite_eq_right e1, ite_eq_left e2]; exact Nat.lt_succ_of_lt hk
    · rw [ite_eq_right e1, ite_eq_right e2]; exact hi

theorem swapIdx_involutive (k n i : Nat) (hk : k < n) : swapIdx k n (swapIdx k n i) = i := by
  unfold swapIdx
  by_cases e1 : i = k
  · subst i; rw [ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hk), ite_eq_left rfl]
  · by_cases e2 : i = n
    · subst i; rw [ite_eq_right e1, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e1, ite_eq_right e2]

theorem swapMat_quasiInv (k n : Nat) (hk : k < n) :
    QuasiInv (n + 1) (swapMat k n) (swapMat k n) 1 := by
  have hsq : ScalarId (n + 1) 1 (mmul (n + 1) (swapMat k n) (swapMat k n)) := by
    intro i hi j hj
    show sumTo (n + 1) (fun l => swapMat k n i l * swapMat k n l j) = if i = j then 1 else 0
    rw [sumTo_congr _ (fun l => delta (swapIdx k n i) l * swapMat k n l j) (n + 1) (fun l _ => by
      unfold swapMat delta
      by_cases e : swapIdx k n i = l
      · rw [ite_eq_left e.symm, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]),
      sumTo_delta (fun l => swapMat k n l j) (swapIdx k n i) (n + 1) (swapIdx_lt k n i hk hi)]
    unfold swapMat
    rw [swapIdx_involutive k n i hk]
    by_cases e : i = j
    · rw [ite_eq_left e.symm, ite_eq_left e]
    · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
  exact ⟨by decide, hsq, hsq⟩

theorem swapMat_diag_last (k n : Nat) (hk : k < n) (A : Mat) :
    cong (n + 1) (swapMat k n) A n n = A k k := by
  rw [cong_entry (n + 1) A (swapMat k n) n n (Nat.lt_succ_self n) (Nat.lt_succ_self n)]
  have hidx : swapIdx k n n = k := by
    unfold swapIdx; rw [ite_eq_right (Nat.ne_of_gt hk), ite_eq_left rfl]
  have hrow : ∀ j, j < n + 1 → swapMat k n n j = delta k j := by
    intro j _
    unfold swapMat delta
    rw [hidx]
    by_cases e : k = j
    · rw [ite_eq_left e.symm, ite_eq_left e]
    · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
  rw [bil_congr_vec (n + 1) A (swapMat k n n) (delta k) (swapMat k n n) (delta k) hrow hrow,
    bil_delta (n + 1) A k k (Nat.lt_succ_of_lt hk) (Nat.lt_succ_of_lt hk)]

/-- Shear congruence adding row `k` to row `n` (`k < n`). -/
def shearMat (k n : Nat) : Mat :=
  fun i j => (if i = j then 1 else 0) + (if i = n ∧ j = k then 1 else 0)

def unshearMat (k n : Nat) : Mat :=
  fun i j => (if i = j then 1 else 0) - (if i = n ∧ j = k then 1 else 0)

theorem shearMat_quasiInv (k n : Nat) (hk : k < n) :
    QuasiInv (n + 1) (shearMat k n) (unshearMat k n) 1 := by
  have hkn : k ≠ n := Nat.ne_of_lt hk
  have hnk : n ≠ k := Nat.ne_of_gt hk
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi j hj
    show sumTo (n + 1) (fun l => unshearMat k n i l * shearMat k n l j) = if i = j then 1 else 0
    have hsplit : ∀ l, l < n + 1 →
        unshearMat k n i l * shearMat k n l j =
          delta i l * shearMat k n l j - (if i = n then delta k l * shearMat k n l j else 0) := by
      intro l _
      unfold unshearMat delta
      by_cases hin : i = n
      · subst i
        by_cases e : k = l
        · subst l; simp [hnk]
        · have hlk : l ≠ k := fun h => e h.symm; simp [e, hlk]
      · simp [hin]
    rw [sumTo_congr _ _ (n + 1) hsplit, sumTo_sub,
      sumTo_delta (fun l => shearMat k n l j) i (n + 1) hi]
    by_cases hin : i = n
    · subst i
      rw [sumTo_congr _ (fun l => delta k l * shearMat k n l j) (n + 1) (fun l _ => ite_eq_left rfl),
        sumTo_delta (fun l => shearMat k n l j) k (n + 1) (Nat.lt_succ_of_lt hk)]
      unfold shearMat
      by_cases hkj : j = k
      · subst j; simp [hkn, hnk]
      · have hjk : k ≠ j := fun h => hkj h.symm; simp [hkn, hkj, hjk]
    · rw [sumTo_congr _ (fun _ => 0) (n + 1) (fun l _ => ite_eq_right hin), sumTo_zero, Int.sub_zero]
      unfold shearMat
      simp [hin]
  · intro i hi j hj
    show sumTo (n + 1) (fun l => shearMat k n i l * unshearMat k n l j) = if i = j then 1 else 0
    have hsplit : ∀ l, l < n + 1 →
        shearMat k n i l * unshearMat k n l j =
          delta i l * unshearMat k n l j + (if i = n then delta k l * unshearMat k n l j else 0) := by
      intro l _
      unfold shearMat delta
      by_cases hin : i = n
      · subst i
        by_cases e : k = l
        · subst l; simp [hnk]
        · have hlk : l ≠ k := fun h => e h.symm; simp [e, hlk]
      · simp [hin]
    rw [sumTo_congr _ _ (n + 1) hsplit, sumTo_add,
      sumTo_delta (fun l => unshearMat k n l j) i (n + 1) hi]
    by_cases hin : i = n
    · subst i
      rw [sumTo_congr _ (fun l => delta k l * unshearMat k n l j) (n + 1) (fun l _ => ite_eq_left rfl),
        sumTo_delta (fun l => unshearMat k n l j) k (n + 1) (Nat.lt_succ_of_lt hk)]
      unfold unshearMat
      by_cases hkj : j = k
      · subst j; simp [hkn, hnk]
      · have hjk : k ≠ j := fun h => hkj h.symm; simp [hkn, hkj, hjk]
    · rw [sumTo_congr _ (fun _ => 0) (n + 1) (fun l _ => ite_eq_right hin), sumTo_zero, Int.add_zero]
      unfold unshearMat
      simp [hin]

theorem shearMat_diag_last (k n : Nat) (hk : k < n) (A : Mat) (hA : Sym (n + 1) A) :
    cong (n + 1) (shearMat k n) A n n = A n n + 2 * A k n + A k k := by
  rw [cong_entry (n + 1) A (shearMat k n) n n (Nat.lt_succ_self n) (Nat.lt_succ_self n)]
  have hrow : ∀ j, j < n + 1 → shearMat k n n j = delta n j + delta k j := by
    intro j _
    unfold shearMat delta
    by_cases e2 : k = j
    · subst j; simp
    · have hjk : j ≠ k := fun h => e2 h.symm; simp [e2, hjk]
  rw [bil_congr_vec (n + 1) A (shearMat k n n) (fun j => delta n j + delta k j)
      (shearMat k n n) (fun j => delta n j + delta k j) hrow hrow]
  unfold bil mv
  have hmv : ∀ i, i < n + 1 →
      sumTo (n + 1) (fun j => A i j * (delta n j + delta k j)) = A i n + A i k := by
    intro i _
    rw [sumTo_congr _ (fun j => delta n j * A i j + delta k j * A i j) (n + 1) (fun j _ => by
          rw [Int.mul_add, Int.mul_comm (A i j), Int.mul_comm (A i j)]),
      sumTo_add,
      sumTo_delta (fun j => A i j) n (n + 1) (Nat.lt_succ_self n),
      sumTo_delta (fun j => A i j) k (n + 1) (Nat.lt_succ_of_lt hk)]
  rw [sumTo_congr _ (fun i => delta n i * (A i n + A i k) + delta k i * (A i n + A i k)) (n + 1)
      (fun i hi => by rw [hmv i hi, Int.add_mul]),
    sumTo_add,
    sumTo_delta (fun i => A i n + A i k) n (n + 1) (Nat.lt_succ_self n),
    sumTo_delta (fun i => A i n + A i k) k (n + 1) (Nat.lt_succ_of_lt hk),
    hA n (Nat.lt_succ_self n) k (Nat.lt_succ_of_lt hk)]
  omega

/-- Constructive pure-integer Lagrange diagonalization for every symmetric `n × n` matrix. -/
def lagrangeDiag : Nat → Mat → Mat × Mat × Int × Vec
  | 0, _ => (fun _ _ => 0, fun _ _ => 0, 1, fun _ => 0)
  | n + 1, A =>
    let runElim (B : Mat) : Mat × Mat × Int × Vec :=
      let (P', Q', c', d') := lagrangeDiag n (schurMat n B)
      (mmul (n + 1) (liftP n P') (elimE n B),
       mmul (n + 1) (elimF n B) (liftQ n Q' c'),
       B n n * c',
       fun i => if i < n then d' i else B n n)
    if A n n ≠ 0 then
      runElim A
    else
      match findNonzero n (fun k => A k n) with
      | none =>
        let (P', Q', c', d') := lagrangeDiag n A
        (liftP n P', liftQ n Q' c', c', fun i => if i < n then d' i else 0)
      | some k =>
        let (R, Qr) := if A k k ≠ 0 then (swapMat k n, swapMat k n) else (shearMat k n, unshearMat k n)
        let (P1, Q1, c1, d1) := runElim (cong (n + 1) R A)
        (mmul (n + 1) P1 R, mmul (n + 1) Qr Q1, 1 * c1, d1)

theorem lagrangeDiag_spec :
    ∀ (n : Nat) (A : Mat), Sym n A →
      let res := lagrangeDiag n A
      QuasiInv n res.1 res.2.1 res.2.2.1 ∧ DiagForm n A res.1 res.2.2.2
  | 0, A, _ => by
    refine ⟨⟨show (1 : Int) ≠ 0 by decide, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun _ => rfl⟩
  | n + 1, A, hA => by
    have hElim : ∀ (B : Mat), Sym (n + 1) B → B n n ≠ 0 →
        let (P', Q', c', d') := lagrangeDiag n (schurMat n B)
        QuasiInv (n + 1) (mmul (n + 1) (liftP n P') (elimE n B))
          (mmul (n + 1) (elimF n B) (liftQ n Q' c')) (B n n * c') ∧
        DiagForm (n + 1) B (mmul (n + 1) (liftP n P') (elimE n B))
          (fun i => if i < n then d' i else B n n) := by
      intro B hB hBnn
      have ih := lagrangeDiag_spec n (schurMat n B) (schurMat_sym n B hB)
      rcases hld : lagrangeDiag n (schurMat n B) with ⟨P', Q', c', d'⟩
      rw [hld] at ih
      refine ⟨quasiInv_mul (n + 1) (liftP n P') (liftQ n Q' c') (elimE n B) (elimF n B) c' (B n n)
          (lift_quasiInv n P' Q' c' ih.1) (elimE_quasiInv n B hBnn), ?_⟩
      intro y
      rw [quad_congr_vec (n + 1) B (comb (n + 1) y (mmul (n + 1) (liftP n P') (elimE n B)))
          (comb (n + 1) (comb (n + 1) y (liftP n P')) (elimE n B))
          (fun j _ => (comb_assoc (n + 1) y (liftP n P') (elimE n B) j).symm),
        quad_schur_identity n B hB,
        quad_congr_vec n (schurMat n B) (comb (n + 1) y (liftP n P')) (comb n y P')
          (fun r hr => comb_liftP_lt n P' y r hr),
        comb_liftP_last n P' y, ih.2 y]
      show sumTo n (fun i => d' i * (y i * y i)) + B n n * (y n * y n) =
        sumTo n (fun i => (if i < n then d' i else B n n) * (y i * y i)) +
          (if n < n then d' n else B n n) * (y n * y n)
      rw [ite_eq_right (Nat.lt_irrefl n)]
      have hsum : sumTo n (fun i => d' i * (y i * y i)) =
          sumTo n (fun i => (if i < n then d' i else B n n) * (y i * y i)) :=
        sumTo_congr _ _ n (fun i hi => by rw [ite_eq_left hi])
      rw [hsum]
    unfold lagrangeDiag
    dsimp only
    by_cases hAnn : A n n ≠ 0
    · rw [ite_eq_left hAnn]
      exact hElim A hA hAnn
    · rw [ite_eq_right hAnn]
      have hAnn0 : A n n = 0 := Decidable.of_not_not hAnn
      cases hfn : findNonzero n (fun k => A k n) with
      | none =>
        have hcol0 : ∀ i, i < n → A i n = 0 := findNonzero_none (fun k => A k n) n hfn
        have hAsym : Sym n A := fun i hi j hj =>
          hA i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
        have ih := lagrangeDiag_spec n A hAsym
        rcases hld : lagrangeDiag n A with ⟨P', Q', c', d'⟩
        rw [hld] at ih
        refine ⟨lift_quasiInv n P' Q' c' ih.1, ?_⟩
        intro y
        rw [quad_succ_sym n A hA]
        have hlin : sumTo n (fun i => comb (n + 1) y (liftP n P') i * A i n) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) n (fun i hi => by rw [hcol0 i hi, Int.mul_zero]), sumTo_zero]
        rw [hlin, hAnn0, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.add_zero,
          quad_congr_vec n A (comb (n + 1) y (liftP n P')) (comb n y P')
            (fun r hr => comb_liftP_lt n P' y r hr),
          ih.2 y]
        show sumTo n (fun i => d' i * (y i * y i)) =
          sumTo n (fun i => (if i < n then d' i else 0) * (y i * y i)) +
            (if n < n then d' n else 0) * (y n * y n)
        rw [ite_eq_right (Nat.lt_irrefl n), Int.zero_mul, Int.add_zero]
        exact sumTo_congr _ _ n (fun i hi => by rw [ite_eq_left hi])
      | some k =>
        dsimp only
        obtain ⟨hk, hAkn⟩ := findNonzero_some (fun k => A k n) n k hfn
        by_cases hAkk : A k k ≠ 0
        · rw [ite_eq_left hAkk]
          have hR : QuasiInv (n + 1) (swapMat k n) (swapMat k n) 1 := swapMat_quasiInv k n hk
          have hBsym : Sym (n + 1) (cong (n + 1) (swapMat k n) A) := cong_sym (n + 1) _ A hA
          have hBnn : cong (n + 1) (swapMat k n) A n n ≠ 0 := by
            rw [swapMat_diag_last k n hk A]; exact hAkk
          have hstep := hElim (cong (n + 1) (swapMat k n) A) hBsym hBnn
          rcases hld : lagrangeDiag n (schurMat n (cong (n + 1) (swapMat k n) A)) with ⟨P', Q', c', d'⟩
          rw [hld] at hstep
          exact ⟨quasiInv_mul (n + 1) _ _ _ _ _ _ hstep.1 hR, diagForm_of_cong (n + 1) A _ _ _ hstep.2⟩
        · rw [ite_eq_right hAkk]
          have hAkk0 : A k k = 0 := Decidable.of_not_not hAkk
          have hR : QuasiInv (n + 1) (shearMat k n) (unshearMat k n) 1 := shearMat_quasiInv k n hk
          have hBsym : Sym (n + 1) (cong (n + 1) (shearMat k n) A) := cong_sym (n + 1) _ A hA
          have hBnn : cong (n + 1) (shearMat k n) A n n ≠ 0 := by
            rw [shearMat_diag_last k n hk A hA, hAnn0, hAkk0]
            omega
          have hstep := hElim (cong (n + 1) (shearMat k n) A) hBsym hBnn
          rcases hld : lagrangeDiag n (schurMat n (cong (n + 1) (shearMat k n) A)) with ⟨P', Q', c', d'⟩
          rw [hld] at hstep
          exact ⟨quasiInv_mul (n + 1) _ _ _ _ _ _ hstep.1 hR, diagForm_of_cong (n + 1) A _ _ _ hstep.2⟩

/-- Computable diagonal entries, positive/negative Sylvester indices, and signature. -/
def matDiag (n : Nat) (A : Mat) : Vec := (lagrangeDiag n A).2.2.2
def matPosIndex (n : Nat) (A : Mat) : Int := posCount n (matDiag n A)
def matNegIndex (n : Nat) (A : Mat) : Int := negCount n (matDiag n A)
def matSig (n : Nat) (A : Mat) : Int := sigOf n (matDiag n A)

/-- Computable integer quadratic-form signature on `List (List Int)`. -/
def intSig (M : List (List Int)) : Int := matSig M.length (mk M)

theorem matNegIndex_eq_of_diagForm (n : Nat) (A P : Mat) (d : Vec)
    (hA : Sym n A) (hP : RowIndep n P) (hd : DiagForm n A P d) :
    matNegIndex n A = negCount n d := by
  have hspec := lagrangeDiag_spec n A hA
  exact sylvester_neg_invariant n A (lagrangeDiag n A).1 P (matDiag n A) d
    (quasiInv_rowIndep n _ _ _ hspec.1) hP hspec.2 hd

theorem matPosIndex_eq_of_diagForm (n : Nat) (A P : Mat) (d : Vec)
    (hA : Sym n A) (hP : RowIndep n P) (hd : DiagForm n A P d) :
    matPosIndex n A = posCount n d := by
  have hspec := lagrangeDiag_spec n A hA
  exact sylvester_pos_invariant n A (lagrangeDiag n A).1 P (matDiag n A) d
    (quasiInv_rowIndep n _ _ _ hspec.1) hP hspec.2 hd

theorem matSig_eq_of_diagForm (n : Nat) (A P : Mat) (d : Vec)
    (hA : Sym n A) (hP : RowIndep n P) (hd : DiagForm n A P d) :
    matSig n A = sigOf n d := by
  unfold matSig sigOf
  change matPosIndex n A - matNegIndex n A = posCount n d - negCount n d
  rw [matPosIndex_eq_of_diagForm n A P d hA hP hd,
    matNegIndex_eq_of_diagForm n A P d hA hP hd]

theorem matPosIndex_congr_mat (n : Nat) (A B : Mat) (hA : Sym n A)
    (hAB : ∀ i, i < n → ∀ j, j < n → A i j = B i j) :
    matPosIndex n A = matPosIndex n B := by
  have hB : Sym n B := fun i hi j hj => by rw [← hAB i hi j hj, ← hAB j hj i hi, hA i hi j hj]
  have hspec := lagrangeDiag_spec n B hB
  have hdA : DiagForm n A (lagrangeDiag n B).1 (matDiag n B) := fun y => by
    rw [quad_congr_mat n A B hAB]; exact hspec.2 y
  exact matPosIndex_eq_of_diagForm n A _ _ hA (quasiInv_rowIndep n _ _ _ hspec.1) hdA

theorem matNegIndex_congr_mat (n : Nat) (A B : Mat) (hA : Sym n A)
    (hAB : ∀ i, i < n → ∀ j, j < n → A i j = B i j) :
    matNegIndex n A = matNegIndex n B := by
  have hB : Sym n B := fun i hi j hj => by rw [← hAB i hi j hj, ← hAB j hj i hi, hA i hi j hj]
  have hspec := lagrangeDiag_spec n B hB
  have hdA : DiagForm n A (lagrangeDiag n B).1 (matDiag n B) := fun y => by
    rw [quad_congr_mat n A B hAB]; exact hspec.2 y
  exact matNegIndex_eq_of_diagForm n A _ _ hA (quasiInv_rowIndep n _ _ _ hspec.1) hdA

theorem matSig_congr_mat (n : Nat) (A B : Mat) (hA : Sym n A)
    (hAB : ∀ i, i < n → ∀ j, j < n → A i j = B i j) :
    matSig n A = matSig n B := by
  unfold matSig sigOf
  change matPosIndex n A - matNegIndex n A = matPosIndex n B - matNegIndex n B
  rw [matPosIndex_congr_mat n A B hA hAB, matNegIndex_congr_mat n A B hA hAB]

theorem matSig_negM (n : Nat) (A : Mat) (hA : Sym n A) :
    matSig n (negM A) = -matSig n A := by
  have hspec := lagrangeDiag_spec n A hA
  have hpos := matPosIndex_eq_of_diagForm n (negM A) (lagrangeDiag n A).1
    (fun i => -(matDiag n A i)) (negM_sym n A hA) (quasiInv_rowIndep n _ _ _ hspec.1)
    (diagForm_negM n A _ _ hspec.2)
  have hneg := matNegIndex_eq_of_diagForm n (negM A) (lagrangeDiag n A).1
    (fun i => -(matDiag n A i)) (negM_sym n A hA) (quasiInv_rowIndep n _ _ _ hspec.1)
    (diagForm_negM n A _ _ hspec.2)
  rw [← negCount_eq_posCount_neg] at hpos
  rw [← posCount_eq_negCount_neg] at hneg
  unfold matSig sigOf
  change matPosIndex n (negM A) - matNegIndex n (negM A) = -(matPosIndex n A - matNegIndex n A)
  rw [hpos, hneg]
  unfold matPosIndex matNegIndex
  omega

theorem matPosIndex_scaleM_pos (n : Nat) (s : Int) (hs : 0 < s) (A : Mat) (hA : Sym n A) :
    matPosIndex n (scaleM s A) = matPosIndex n A := by
  have hspec := lagrangeDiag_spec n A hA
  rw [matPosIndex_eq_of_diagForm n (scaleM s A) (lagrangeDiag n A).1
    (fun i => s * matDiag n A i) (scaleM_sym n s A hA) (quasiInv_rowIndep n _ _ _ hspec.1)
    (diagForm_scaleM n s A _ _ hspec.2)]
  unfold matPosIndex posCount cntTo
  exact sumTo_congr _ _ n (fun i _ => by
    unfold posB boolInd
    by_cases h : 0 < matDiag n A i
    · rw [decide_eq_true h, decide_eq_true (Int.mul_pos hs h)]
    · have hle : matDiag n A i ≤ 0 := Int.not_lt.mp h
      have hmul : s * matDiag n A i ≤ 0 := by
        have := Int.mul_nonneg (Int.le_of_lt hs) (show 0 ≤ -matDiag n A i by omega)
        rw [Int.mul_neg] at this; omega
      rw [decide_eq_false h, decide_eq_false (Int.not_lt.mpr hmul)])

theorem matNegIndex_scaleM_pos (n : Nat) (s : Int) (hs : 0 < s) (A : Mat) (hA : Sym n A) :
    matNegIndex n (scaleM s A) = matNegIndex n A := by
  have hspec := lagrangeDiag_spec n A hA
  rw [matNegIndex_eq_of_diagForm n (scaleM s A) (lagrangeDiag n A).1
    (fun i => s * matDiag n A i) (scaleM_sym n s A hA) (quasiInv_rowIndep n _ _ _ hspec.1)
    (diagForm_scaleM n s A _ _ hspec.2)]
  unfold matNegIndex negCount cntTo
  exact sumTo_congr _ _ n (fun i _ => by
    unfold negB boolInd
    by_cases h : matDiag n A i < 0
    · have hmul : s * matDiag n A i < 0 := by
        have := Int.mul_pos hs (show 0 < -matDiag n A i by omega)
        rw [Int.mul_neg] at this; omega
      rw [decide_eq_true h, decide_eq_true hmul]
    · have hge : 0 ≤ matDiag n A i := Int.not_lt.mp h
      rw [decide_eq_false h, decide_eq_false (Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hs) hge))])

theorem matSig_scaleM_pos (n : Nat) (s : Int) (hs : 0 < s) (A : Mat) (hA : Sym n A) :
    matSig n (scaleM s A) = matSig n A := by
  unfold matSig sigOf
  change matPosIndex n (scaleM s A) - matNegIndex n (scaleM s A) = matPosIndex n A - matNegIndex n A
  rw [matPosIndex_scaleM_pos n s hs A hA, matNegIndex_scaleM_pos n s hs A hA]

theorem matSig_zero (A : Mat) : matSig 0 A = 0 := rfl
theorem intSig_nil : intSig [] = 0 := rfl

/-! ## Section 4: Theorem 1 — Congruence Invariance for All `n` (`GL_n(ℤ)`, `QuasiInv`, `RowIndep`, `GL_n(ℚ)`) -/

theorem posIndex_cong_rowIndep (n : Nat) (A P : Mat) (hA : Sym n A) (hP : RowIndep n P) :
    matPosIndex n (cong n P A) = matPosIndex n A := by
  have hspec := lagrangeDiag_spec n (cong n P A) (cong_sym n P A hA)
  have hd : DiagForm n A (mmul n (lagrangeDiag n (cong n P A)).1 P) (matDiag n (cong n P A)) :=
    diagForm_of_cong n A P _ _ hspec.2
  have hind : RowIndep n (mmul n (lagrangeDiag n (cong n P A)).1 P) :=
    rowIndep_mmul n _ P (quasiInv_rowIndep n _ _ _ hspec.1) hP
  exact (matPosIndex_eq_of_diagForm n A _ _ hA hind hd).symm

theorem negIndex_cong_rowIndep (n : Nat) (A P : Mat) (hA : Sym n A) (hP : RowIndep n P) :
    matNegIndex n (cong n P A) = matNegIndex n A := by
  have hspec := lagrangeDiag_spec n (cong n P A) (cong_sym n P A hA)
  have hd : DiagForm n A (mmul n (lagrangeDiag n (cong n P A)).1 P) (matDiag n (cong n P A)) :=
    diagForm_of_cong n A P _ _ hspec.2
  have hind : RowIndep n (mmul n (lagrangeDiag n (cong n P A)).1 P) :=
    rowIndep_mmul n _ P (quasiInv_rowIndep n _ _ _ hspec.1) hP
  exact (matNegIndex_eq_of_diagForm n A _ _ hA hind hd).symm

/-- **Theorem 1a (Congruence Invariance for all `n`, Row-Independent `P`)**. -/
theorem sig_cong_rowIndep (n : Nat) (A P : Mat) (hA : Sym n A) (hP : RowIndep n P) :
    matSig n (cong n P A) = matSig n A := by
  unfold matSig sigOf
  change matPosIndex n (cong n P A) - matNegIndex n (cong n P A) = matPosIndex n A - matNegIndex n A
  rw [posIndex_cong_rowIndep n A P hA hP, negIndex_cong_rowIndep n A P hA hP]

/-- **Theorem 1b (Congruence Invariance for all `n`, Quasi-Invertible `P`)**. -/
theorem sig_cong_quasiInv (n : Nat) (A P Q : Mat) (c : Int) (hA : Sym n A) (hP : QuasiInv n P Q c) :
    matSig n (cong n P A) = matSig n A :=
  sig_cong_rowIndep n A P hA (quasiInv_rowIndep n P Q c hP)

/-- **Theorem 1c (Unimodular Congruence Invariance for all `n`, `P ∈ GL_n(ℤ)`)**. -/
theorem sig_cong_unimodular (n : Nat) (A P Q : Mat) (hA : Sym n A) (hP : Unimodular n P Q) :
    matSig n (cong n P A) = matSig n A :=
  sig_cong_quasiInv n A P Q 1 hA hP

/-! ### Exact Zero-Mathlib Rational Matrices (`GL_n(ℚ)`) and Rational Congruence Invariance -/

structure QNum where
  num : Int
  den : Nat
  den_pos : 0 < den

abbrev RatMat := Nat → Nat → QNum

def intToQ (z : Int) : QNum := ⟨z, 1, Nat.zero_lt_one⟩
def qzero : QNum := intToQ 0
def qone : QNum := intToQ 1

def qadd (a b : QNum) : QNum :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qmul (a b : QNum) : QNum :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qeq (a b : QNum) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def qsumTo : Nat → (Nat → QNum) → QNum
  | 0, _ => qzero
  | n + 1, f => qadd (qsumTo n f) (f n)

def ratId : RatMat := fun i j => if i = j then qone else qzero
def intToRatMat (A : Mat) : RatMat := fun i j => intToQ (A i j)
def ratTr (P : RatMat) : RatMat := fun i j => P j i

def ratMMul (n : Nat) (P Q : RatMat) : RatMat :=
  fun i j => qsumTo n (fun k => qmul (P i k) (Q k j))

def ratCong (n : Nat) (P A : RatMat) : RatMat :=
  ratMMul n P (ratMMul n A (ratTr P))

def RatGL (n : Nat) (P Q : RatMat) : Prop :=
  (∀ i, i < n → ∀ j, j < n → qeq (ratMMul n Q P i j) (ratId i j)) ∧
  (∀ i, i < n → ∀ j, j < n → qeq (ratMMul n P Q i j) (ratId i j))

def RatCong (n : Nat) (P : RatMat) (A B : Mat) : Prop :=
  ∀ i, i < n → ∀ j, j < n → qeq (ratCong n P (intToRatMat A) i j) (intToQ (B i j))

def QScaled (D : Int) (q : QNum) (z : Int) : Prop := D * q.num = z * (q.den : Int)

theorem QScaled_add (D : Int) (a b : QNum) (x y : Int)
    (ha : QScaled D a x) (hb : QScaled D b y) : QScaled D (qadd a b) (x + y) := by
  unfold QScaled qadd at *
  have h1 : D * (a.num * (b.den : Int) + b.num * (a.den : Int)) =
      (D * a.num) * (b.den : Int) + (D * b.num) * (a.den : Int) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  rw [h1, ha, hb]
  have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := Int.natCast_mul _ _
  rw [hcast, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem QScaled_mul (D1 D2 : Int) (a b : QNum) (x y : Int)
    (ha : QScaled D1 a x) (hb : QScaled D2 b y) : QScaled (D1 * D2) (qmul a b) (x * y) := by
  unfold QScaled qmul at *
  have hcast : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := Int.natCast_mul _ _
  rw [hcast]
  have h1 : D1 * D2 * (a.num * b.num) = (D1 * a.num) * (D2 * b.num) := by
    rw [Int.mul_assoc D1 D2, Int.mul_left_comm D2 a.num b.num, ← Int.mul_assoc D1 a.num]
  have h2 : x * y * ((a.den : Int) * (b.den : Int)) = (x * (a.den : Int)) * (y * (b.den : Int)) := by
    rw [Int.mul_assoc x y, Int.mul_left_comm y (a.den : Int) (b.den : Int), ← Int.mul_assoc x (a.den : Int)]
  rw [h1, h2, ha, hb]

theorem QScaled_sumTo (D : Int) (f : Nat → QNum) (g : Vec) :
    ∀ n, (∀ i, i < n → QScaled D (f i) (g i)) → QScaled D (qsumTo n f) (sumTo n g)
  | 0, _ => by
    unfold QScaled qsumTo qzero intToQ sumTo
    simp
  | n + 1, h =>
    QScaled_add D (qsumTo n f) (f n) (sumTo n g) (g n)
      (QScaled_sumTo D f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem QScaled_of_qeq (D : Int) (a b : QNum) (x : Int)
    (heq : qeq a b) (ha : QScaled D a x) : QScaled D b x := by
  unfold QScaled qeq at *
  have had : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hmul : (a.den : Int) * (D * b.num) = (a.den : Int) * (x * (b.den : Int)) := by
    have h1 : (a.den : Int) * (D * b.num) = D * (b.num * (a.den : Int)) := by
      rw [Int.mul_left_comm (a.den : Int) D b.num, Int.mul_comm (a.den : Int) b.num]
    have h2 : (a.den : Int) * (x * (b.den : Int)) = (x * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_left_comm (a.den : Int) x (b.den : Int), Int.mul_assoc x (a.den : Int) (b.den : Int)]
    rw [h1, ← heq, ← Int.mul_assoc D a.num (b.den : Int), ha, h2]
  have hdiff : (a.den : Int) * (D * b.num - x * (b.den : Int)) = 0 := by
    rw [Int.mul_sub, hmul, Int.sub_self]
  have := int_cancel_zero _ _ had hdiff
  omega

theorem QScaled_int (D z : Int) : QScaled D (intToQ z) (D * z) := by
  unfold QScaled intToQ
  simp

theorem QScaled_unique (D : Int) (a : QNum) (x y : Int)
    (hx : QScaled D a x) (hy : QScaled D a y) : x = y := by
  unfold QScaled at *
  have had : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hdiff : (a.den : Int) * (x - y) = 0 := by
    rw [Int.mul_sub, Int.mul_comm (a.den : Int) x, Int.mul_comm (a.den : Int) y, ← hx, ← hy, Int.sub_self]
  have := int_cancel_zero _ _ had hdiff
  omega

def prodTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodTo n f * f n

theorem prodTo_pos (f : Nat → Nat) : ∀ n, (∀ i, i < n → 0 < f i) → 0 < prodTo n f
  | 0, _ => Nat.zero_lt_one
  | n + 1, h =>
    Nat.mul_pos (prodTo_pos f n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem prodTo_dvd (f : Nat → Nat) : ∀ n i, i < n → f i ∣ prodTo n f
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    rcases Nat.lt_or_ge i n with hlt | hge
    · obtain ⟨k, hk⟩ := prodTo_dvd f n i hlt
      exact ⟨k * f n, by show prodTo n f * f n = f i * (k * f n); rw [hk, Nat.mul_assoc]⟩
    · have : i = n := by omega
      subst i
      exact ⟨prodTo n f, Nat.mul_comm _ _⟩

def matDenNat (n : Nat) (P : RatMat) : Nat :=
  prodTo n (fun i => prodTo n (fun j => (P i j).den))

theorem matDenNat_pos (n : Nat) (P : RatMat) : 0 < matDenNat n P :=
  prodTo_pos _ n (fun i _ => prodTo_pos _ n (fun j _ => (P i j).den_pos))

def matDen (n : Nat) (P : RatMat) : Int := (matDenNat n P : Int)

theorem matDen_pos (n : Nat) (P : RatMat) : 0 < matDen n P := by
  unfold matDen
  have := matDenNat_pos n P
  omega

def clearDen (n : Nat) (P : RatMat) : Mat :=
  fun i j => (P i j).num * ((matDenNat n P / (P i j).den : Nat) : Int)

theorem clearDen_scaled (n : Nat) (P : RatMat) (i j : Nat) (hi : i < n) (hj : j < n) :
    QScaled (matDen n P) (P i j) (clearDen n P i j) := by
  unfold QScaled matDen clearDen
  have hd1 : (P i j).den ∣ prodTo n (fun j' => (P i j').den) :=
    prodTo_dvd (fun j' => (P i j').den) n j hj
  have hd2 : prodTo n (fun j' => (P i j').den) ∣ matDenNat n P :=
    prodTo_dvd (fun i' => prodTo n (fun j' => (P i' j').den)) n i hi
  have hdvd : (P i j).den ∣ matDenNat n P := Nat.dvd_trans hd1 hd2
  have hnat : (matDenNat n P / (P i j).den) * (P i j).den = matDenNat n P :=
    Nat.div_mul_cancel hdvd
  have hint : (((matDenNat n P / (P i j).den : Nat) : Int) * ((P i j).den : Int)) = (matDenNat n P : Int) := by
    rw [← Int.natCast_mul, hnat]
  rw [Int.mul_assoc, hint, Int.mul_comm]

/-- **Theorem 1d (Rational Congruence Invariance for all `n`, `P ∈ GL_n(ℚ)`)**. -/
theorem sig_cong_ratGL (n : Nat) (P Q : RatMat) (A B : Mat)
    (hA : Sym n A) (hB : Sym n B) (hGL : RatGL n P Q) (hCong : RatCong n P A B) :
    matSig n B = matSig n A := by
  let DP := matDen n P
  let DQ := matDen n Q
  let Pi := clearDen n P
  let Qi := clearDen n Q
  have hDP : 0 < DP := matDen_pos n P
  have hDQ : 0 < DQ := matDen_pos n Q
  have hQI : QuasiInv n Pi Qi (DP * DQ) := by
    refine ⟨by have := Int.mul_pos hDP hDQ; omega, ?_, ?_⟩
    · intro i hi j hj
      have hsc : QScaled (DQ * DP) (ratMMul n Q P i j) (mmul n Qi Pi i j) :=
        QScaled_sumTo (DQ * DP) _ _ n (fun k hk =>
          QScaled_mul DQ DP (Q i k) (P k j) (Qi i k) (Pi k j)
            (clearDen_scaled n Q i k hi hk) (clearDen_scaled n P k j hk hj))
      have hsc2 := QScaled_of_qeq (DQ * DP) (ratMMul n Q P i j) (ratId i j) (mmul n Qi Pi i j)
        (hGL.1 i hi j hj) hsc
      have hsc3 : QScaled (DQ * DP) (ratId i j) (if i = j then DP * DQ else 0) := by
        unfold ratId
        by_cases e : i = j
        · rw [ite_eq_left e, ite_eq_left e, Int.mul_comm DP DQ]
          have := QScaled_int (DQ * DP) 1
          rw [Int.mul_one] at this; exact this
        · rw [ite_eq_right e, ite_eq_right e]
          have := QScaled_int (DQ * DP) 0
          rw [Int.mul_zero] at this; exact this
      exact QScaled_unique (DQ * DP) (ratId i j) _ _ hsc2 hsc3
    · intro i hi j hj
      have hsc : QScaled (DP * DQ) (ratMMul n P Q i j) (mmul n Pi Qi i j) :=
        QScaled_sumTo (DP * DQ) _ _ n (fun k hk =>
          QScaled_mul DP DQ (P i k) (Q k j) (Pi i k) (Qi k j)
            (clearDen_scaled n P i k hi hk) (clearDen_scaled n Q k j hk hj))
      have hsc2 := QScaled_of_qeq (DP * DQ) (ratMMul n P Q i j) (ratId i j) (mmul n Pi Qi i j)
        (hGL.2 i hi j hj) hsc
      have hsc3 : QScaled (DP * DQ) (ratId i j) (if i = j then DP * DQ else 0) := by
        unfold ratId
        by_cases e : i = j
        · rw [ite_eq_left e, ite_eq_left e]
          have := QScaled_int (DP * DQ) 1
          rw [Int.mul_one] at this; exact this
        · rw [ite_eq_right e, ite_eq_right e]
          have := QScaled_int (DP * DQ) 0
          rw [Int.mul_zero] at this; exact this
      exact QScaled_unique (DP * DQ) (ratId i j) _ _ hsc2 hsc3
  have hEqMat : ∀ i, i < n → ∀ j, j < n → cong n Pi A i j = scaleM (DP * DP) B i j := by
    intro i hi j hj
    have hmid : ∀ k, k < n → QScaled (1 * DP) (ratMMul n (intToRatMat A) (ratTr P) k j)
        (mmul n A (tr Pi) k j) := fun k hk =>
      QScaled_sumTo (1 * DP) _ _ n (fun l hl =>
        QScaled_mul 1 DP (intToQ (A k l)) (P j l) (A k l) (Pi j l)
          (by have := QScaled_int 1 (A k l); rw [Int.one_mul] at this; exact this)
          (clearDen_scaled n P j l hj hl))
    have hsc : QScaled (DP * (1 * DP)) (ratCong n P (intToRatMat A) i j) (cong n Pi A i j) :=
      QScaled_sumTo (DP * (1 * DP)) _ _ n (fun k hk =>
        QScaled_mul DP (1 * DP) (P i k) (ratMMul n (intToRatMat A) (ratTr P) k j)
          (Pi i k) (mmul n A (tr Pi) k j)
          (clearDen_scaled n P i k hi hk) (hmid k hk))
    rw [Int.one_mul] at hsc
    have hsc2 := QScaled_of_qeq (DP * DP) _ (intToQ (B i j)) (cong n Pi A i j)
      (hCong i hi j hj) hsc
    exact QScaled_unique (DP * DP) (intToQ (B i j)) _ _ hsc2 (QScaled_int (DP * DP) (B i j))
  have hDP2 : 0 < DP * DP := Int.mul_pos hDP hDP
  calc matSig n B
      = matSig n (scaleM (DP * DP) B) := (matSig_scaleM_pos n (DP * DP) hDP2 B hB).symm
    _ = matSig n (cong n Pi A) := (matSig_congr_mat n (cong n Pi A) (scaleM (DP * DP) B)
          (cong_sym n Pi A hA) hEqMat).symm
    _ = matSig n A := sig_cong_quasiInv n A Pi Qi (DP * DQ) hA hQI

/-! ## Section 5: Theorem 2 — Direct-Sum Additivity for All `m, n` -/

def blockDiag (m : Nat) (A B : Mat) : Mat :=
  fun i j =>
    if i < m ∧ j < m then A i j
    else if m ≤ i ∧ m ≤ j then B (i - m) (j - m)
    else 0

def catVec (m : Nat) (u v : Vec) : Vec :=
  fun i => if i < m then u i else v (i - m)

theorem blockDiag_sym (m n : Nat) (A B : Mat) (hA : Sym m A) (hB : Sym n B) :
    Sym (m + n) (blockDiag m A B) := by
  intro i hi j hj
  unfold blockDiag
  by_cases h1 : i < m ∧ j < m
  · simp [h1, hA i h1.1 j h1.2]
  · have h1' : ¬ (j < m ∧ i < m) := fun h => h1 ⟨h.2, h.1⟩
    by_cases h2 : m ≤ i ∧ m ≤ j
    · simp [h1, h1', h2, hB (i - m) (by omega) (j - m) (by omega)]
    · have h2' : ¬ (m ≤ j ∧ m ≤ i) := fun h => h2 ⟨h.2, h.1⟩
      simp [h1, h1', h2, h2']

theorem quad_blockDiag (m n : Nat) (A B : Mat) (z : Vec) :
    quad (m + n) (blockDiag m A B) z = quad m A z + quad n B (fun i => z (m + i)) := by
  unfold quad bil mv
  rw [sumTo_split _ m n]
  have h1 : sumTo m (fun i => z i * sumTo (m + n) (fun j => blockDiag m A B i j * z j)) =
      sumTo m (fun i => z i * sumTo m (fun j => A i j * z j)) :=
    sumTo_congr _ _ m (fun i hi => by
      rw [sumTo_split _ m n]
      have ha : sumTo m (fun j => blockDiag m A B i j * z j) = sumTo m (fun j => A i j * z j) :=
        sumTo_congr _ _ m (fun j hj => by unfold blockDiag; rw [ite_eq_left ⟨hi, hj⟩])
      have hb : sumTo n (fun j => blockDiag m A B i (m + j) * z (m + j)) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun j _ => by
          unfold blockDiag
          have hlt : ¬ (i < m ∧ m + j < m) := fun h => by omega
          have hge : ¬ (m ≤ i ∧ m ≤ m + j) := fun h => by omega
          rw [ite_eq_right hlt, ite_eq_right hge, Int.zero_mul]), sumTo_zero]
      rw [ha, hb, Int.add_zero])
  have h2 : sumTo n (fun i => z (m + i) * sumTo (m + n) (fun j => blockDiag m A B (m + i) j * z j)) =
      sumTo n (fun i => z (m + i) * sumTo n (fun j => B i j * z (m + j))) :=
    sumTo_congr _ _ n (fun i _ => by
      rw [sumTo_split _ m n]
      have ha : sumTo m (fun j => blockDiag m A B (m + i) j * z j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) m (fun j hj => by
          unfold blockDiag
          have hlt : ¬ (m + i < m ∧ j < m) := fun h => by omega
          have hge : ¬ (m ≤ m + i ∧ m ≤ j) := fun h => by omega
          rw [ite_eq_right hlt, ite_eq_right hge, Int.zero_mul]), sumTo_zero]
      have hb : sumTo n (fun j => blockDiag m A B (m + i) (m + j) * z (m + j)) =
          sumTo n (fun j => B i j * z (m + j)) :=
        sumTo_congr _ _ n (fun j _ => by
          unfold blockDiag
          have hlt : ¬ (m + i < m ∧ m + j < m) := fun h => by omega
          have hge : m ≤ m + i ∧ m ≤ m + j := ⟨Nat.le_add_right m i, Nat.le_add_right m j⟩
          rw [ite_eq_right hlt, ite_eq_left hge, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left])
      rw [ha, hb, Int.zero_add])
  rw [h1, h2]

theorem comb_blockDiag_lt (m n : Nat) (Pa Pb : Mat) (y : Vec) (r : Nat) (hr : r < m) :
    comb (m + n) y (blockDiag m Pa Pb) r = comb m y Pa r := by
  unfold comb
  rw [sumTo_split _ m n]
  have h1 : sumTo m (fun i => y i * blockDiag m Pa Pb i r) = sumTo m (fun i => y i * Pa i r) :=
    sumTo_congr _ _ m (fun i hi => by unfold blockDiag; rw [ite_eq_left ⟨hi, hr⟩])
  have h2 : sumTo n (fun i => y (m + i) * blockDiag m Pa Pb (m + i) r) = 0 := by
    rw [sumTo_congr _ (fun _ => 0) n (fun i _ => by
      unfold blockDiag
      have h1' : ¬ (m + i < m ∧ r < m) := fun h => by omega
      have h2' : ¬ (m ≤ r) := by omega
      simp [h1', h2']), sumTo_zero]
  rw [h1, h2, Int.add_zero]

theorem comb_blockDiag_ge (m n : Nat) (Pa Pb : Mat) (y : Vec) (r : Nat) :
    comb (m + n) y (blockDiag m Pa Pb) (m + r) = comb n (fun i => y (m + i)) Pb r := by
  unfold comb
  rw [sumTo_split _ m n]
  have h1 : sumTo m (fun i => y i * blockDiag m Pa Pb i (m + r)) = 0 := by
    rw [sumTo_congr _ (fun _ => 0) m (fun i hi => by
      unfold blockDiag
      have h1' : ¬ (i < m ∧ m + r < m) := fun h => by omega
      have h2' : ¬ (m ≤ i) := by omega
      simp [h1', h2']), sumTo_zero]
  have h2 : sumTo n (fun i => y (m + i) * blockDiag m Pa Pb (m + i) (m + r)) =
      sumTo n (fun i => y (m + i) * Pb i r) :=
    sumTo_congr _ _ n (fun i _ => by
      unfold blockDiag
      rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨Nat.le_add_right m i, Nat.le_add_right m r⟩,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left])
  rw [h1, h2, Int.zero_add]

theorem rowIndep_blockDiag (m n : Nat) (Pa Pb : Mat) (ha : RowIndep m Pa) (hb : RowIndep n Pb) :
    RowIndep (m + n) (blockDiag m Pa Pb) := by
  intro c ⟨i0, hi0, hc0⟩
  rcases Nat.lt_or_ge i0 m with hlt | hge
  · obtain ⟨r, hr, hcr⟩ := ha c ⟨i0, hlt, hc0⟩
    refine ⟨r, Nat.lt_of_lt_of_le hr (Nat.le_add_right m n), ?_⟩
    rw [comb_blockDiag_lt m n Pa Pb c r hr]; exact hcr
  · obtain ⟨r, hr, hcr⟩ := hb (fun i => c (m + i))
      ⟨i0 - m, Nat.sub_lt_left_of_lt_add hge hi0, by show c (m + (i0 - m)) ≠ 0; rw [Nat.add_sub_of_le hge]; exact hc0⟩
    refine ⟨m + r, Nat.add_lt_add_left hr m, ?_⟩
    rw [comb_blockDiag_ge m n Pa Pb c r]; exact hcr

theorem diagForm_blockDiag (m n : Nat) (A B Pa Pb : Mat) (da db : Vec)
    (hda : DiagForm m A Pa da) (hdb : DiagForm n B Pb db) :
    DiagForm (m + n) (blockDiag m A B) (blockDiag m Pa Pb) (catVec m da db) := by
  intro y
  rw [quad_blockDiag,
    quad_congr_vec m A _ (comb m y Pa) (fun r hr => comb_blockDiag_lt m n Pa Pb y r hr),
    quad_congr_vec n B _ (comb n (fun i => y (m + i)) Pb) (fun r _ => comb_blockDiag_ge m n Pa Pb y r),
    hda y, hdb (fun i => y (m + i)), sumTo_split _ m n]
  have h1 : sumTo m (fun i => da i * (y i * y i)) =
      sumTo m (fun i => catVec m da db i * (y i * y i)) :=
    sumTo_congr _ _ m (fun i hi => by unfold catVec; rw [ite_eq_left hi])
  have h2 : sumTo n (fun i => db i * (y (m + i) * y (m + i))) =
      sumTo n (fun i => catVec m da db (m + i) * (y (m + i) * y (m + i))) :=
    sumTo_congr _ _ n (fun i _ => by
      unfold catVec
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m i)), Nat.add_sub_cancel_left])
  rw [h1, h2]

theorem posCount_catVec (m n : Nat) (da db : Vec) :
    posCount (m + n) (catVec m da db) = posCount m da + posCount n db := by
  unfold posCount cntTo
  rw [sumTo_split _ m n]
  have h1 : sumTo m (fun i => boolInd (posB (catVec m da db) i)) =
      sumTo m (fun i => boolInd (posB da i)) :=
    sumTo_congr _ _ m (fun i hi => by unfold posB catVec; rw [ite_eq_left hi])
  have h2 : sumTo n (fun i => boolInd (posB (catVec m da db) (m + i))) =
      sumTo n (fun i => boolInd (posB db i)) :=
    sumTo_congr _ _ n (fun i _ => by
      unfold posB catVec
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m i)), Nat.add_sub_cancel_left])
  rw [h1, h2]

theorem negCount_catVec (m n : Nat) (da db : Vec) :
    negCount (m + n) (catVec m da db) = negCount m da + negCount n db := by
  unfold negCount cntTo
  rw [sumTo_split _ m n]
  have h1 : sumTo m (fun i => boolInd (negB (catVec m da db) i)) =
      sumTo m (fun i => boolInd (negB da i)) :=
    sumTo_congr _ _ m (fun i hi => by unfold negB catVec; rw [ite_eq_left hi])
  have h2 : sumTo n (fun i => boolInd (negB (catVec m da db) (m + i))) =
      sumTo n (fun i => boolInd (negB db i)) :=
    sumTo_congr _ _ n (fun i _ => by
      unfold negB catVec
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m i)), Nat.add_sub_cancel_left])
  rw [h1, h2]

theorem posIndex_blockDiag (m n : Nat) (A B : Mat) (hA : Sym m A) (hB : Sym n B) :
    matPosIndex (m + n) (blockDiag m A B) = matPosIndex m A + matPosIndex n B := by
  have ha := lagrangeDiag_spec m A hA
  have hb := lagrangeDiag_spec n B hB
  rw [matPosIndex_eq_of_diagForm (m + n) (blockDiag m A B)
      (blockDiag m (lagrangeDiag m A).1 (lagrangeDiag n B).1) (catVec m (matDiag m A) (matDiag n B))
      (blockDiag_sym m n A B hA hB)
      (rowIndep_blockDiag m n _ _ (quasiInv_rowIndep m _ _ _ ha.1) (quasiInv_rowIndep n _ _ _ hb.1))
      (diagForm_blockDiag m n A B _ _ _ _ ha.2 hb.2),
    posCount_catVec]
  rfl

theorem negIndex_blockDiag (m n : Nat) (A B : Mat) (hA : Sym m A) (hB : Sym n B) :
    matNegIndex (m + n) (blockDiag m A B) = matNegIndex m A + matNegIndex n B := by
  have ha := lagrangeDiag_spec m A hA
  have hb := lagrangeDiag_spec n B hB
  rw [matNegIndex_eq_of_diagForm (m + n) (blockDiag m A B)
      (blockDiag m (lagrangeDiag m A).1 (lagrangeDiag n B).1) (catVec m (matDiag m A) (matDiag n B))
      (blockDiag_sym m n A B hA hB)
      (rowIndep_blockDiag m n _ _ (quasiInv_rowIndep m _ _ _ ha.1) (quasiInv_rowIndep n _ _ _ hb.1))
      (diagForm_blockDiag m n A B _ _ _ _ ha.2 hb.2),
    negCount_catVec]
  rfl

/-- **Theorem 2 (Direct-Sum Additivity for all `m, n`)**: `σ(A ⊕ B) = σ(A) + σ(B)`. -/
theorem sig_blockDiag (m n : Nat) (A B : Mat) (hA : Sym m A) (hB : Sym n B) :
    matSig (m + n) (blockDiag m A B) = matSig m A + matSig n B := by
  unfold matSig sigOf
  change matPosIndex (m + n) (blockDiag m A B) - matNegIndex (m + n) (blockDiag m A B) =
    (matPosIndex m A - matNegIndex m A) + (matPosIndex n B - matNegIndex n B)
  rw [posIndex_blockDiag m n A B hA hB, negIndex_blockDiag m n A B hA hB]
  omega

/-- Direct sum of two `List (List Int)` square matrices. -/
def listBlockDiag (A B : List (List Int)) : List (List Int) :=
  let m := A.length
  let n := B.length
  (A.map (fun r => r ++ List.replicate n 0)) ++ (B.map (fun r => List.replicate m 0 ++ r))

def SquareSym (M : List (List Int)) : Prop :=
  (∀ r ∈ M, r.length = M.length) ∧ Sym M.length (mk M)

theorem listBlockDiag_length (A B : List (List Int)) :
    (listBlockDiag A B).length = A.length + B.length := by
  unfold listBlockDiag
  simp

private theorem getD_append_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (da : α) (db : β)
    (hi : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

private theorem getD_replicate_zero (k i : Nat) : (List.replicate k (0 : Int)).getD i 0 = 0 := by
  by_cases hi : i < k
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hi]

theorem mk_listBlockDiag (A B : List (List Int))
    (hA : ∀ r ∈ A, r.length = A.length) (i j : Nat)
    (hi : i < A.length + B.length) (_hj : j < A.length + B.length) :
    mk (listBlockDiag A B) i j = blockDiag A.length (mk A) (mk B) i j := by
  unfold mk listBlockDiag blockDiag
  dsimp only
  have hlenA : (A.map (fun r => r ++ List.replicate B.length 0)).length = A.length := by simp
  rcases Nat.lt_or_ge i A.length with him | him
  · rw [getD_append_left _ _ i [] (by rw [hlenA]; exact him),
      getD_map (fun r => r ++ List.replicate B.length 0) A i [] [] him]
    have hri_mem : A.getD i [] ∈ A := by
      have : A.getD i [] = A[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem him]
      rw [this]; exact List.getElem_mem him
    have hri_len : (A.getD i []).length = A.length := hA _ hri_mem
    rcases Nat.lt_or_ge j A.length with hjm | hjm
    · rw [getD_append_left _ _ j 0 (by rw [hri_len]; exact hjm), ite_eq_left ⟨him, hjm⟩]
    · rw [getD_append_right _ _ j 0 (by rw [hri_len]; exact hjm), getD_replicate_zero,
        ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
  · rw [getD_append_right _ _ i [] (by rw [hlenA]; exact him), hlenA,
      getD_map (fun r => List.replicate A.length 0 ++ r) B (i - A.length) [] [] (by omega)]
    have hrep_len : (List.replicate A.length (0 : Int)).length = A.length := by simp
    rcases Nat.lt_or_ge j A.length with hjm | hjm
    · rw [getD_append_left _ _ j 0 (by rw [hrep_len]; exact hjm), getD_replicate_zero,
        ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
    · rw [getD_append_right _ _ j 0 (by rw [hrep_len]; exact hjm), hrep_len,
        ite_eq_right (fun h => by omega), ite_eq_left ⟨him, hjm⟩]

/-- **Theorem 2b (List-Level Direct-Sum Additivity)**: `intSig (A ⊕ B) = intSig A + intSig B`. -/
theorem intSig_blockDiag (A B : List (List Int)) (hA : SquareSym A) (hB : SquareSym B) :
    intSig (listBlockDiag A B) = intSig A + intSig B := by
  unfold intSig
  rw [listBlockDiag_length]
  have hcongr : ∀ i, i < A.length + B.length → ∀ j, j < A.length + B.length →
      mk (listBlockDiag A B) i j = blockDiag A.length (mk A) (mk B) i j :=
    fun i hi j hj => mk_listBlockDiag A B hA.1 i j hi hj
  have hsym : Sym (A.length + B.length) (mk (listBlockDiag A B)) := fun i hi j hj => by
    rw [hcongr i hi j hj, hcongr j hj i hi]
    exact blockDiag_sym A.length B.length (mk A) (mk B) hA.2 hB.2 i hi j hj
  rw [matSig_congr_mat (A.length + B.length) _ _ hsym hcongr]
  exact sig_blockDiag A.length B.length (mk A) (mk B) hA.2 hB.2

/-! ## Section 6: Theorem 3 — Hyperbolic S-Equivalence Stabilization for All `n` -/

/-- The `2 × 2` hyperbolic plane `[[a, s], [s, 0]]`. -/
def hyp2 (a s : Int) : Mat :=
  fun i j =>
    if i = 0 ∧ j = 0 then a
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then s
    else 0

theorem hyp2_sym (a s : Int) : Sym 2 (hyp2 a s) := by
  intro i hi j hj
  unfold hyp2
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j; rfl
    · have hj1 : j = 1 := by omega
      subst j; simp
  · have hi1 : i = 1 := by omega
    subst i
    by_cases hj0 : j = 0
    · subst j; simp
    · have hj1 : j = 1 := by omega
      subst j; rfl

private def hyp2P (a s : Int) : Mat :=
  fun i j =>
    if i = 0 ∧ j = 0 then 2 * s
    else if i = 0 ∧ j = 1 then 1 - a
    else if i = 1 ∧ j = 0 then 2 * s
    else if i = 1 ∧ j = 1 then -1 - a
    else 0

private def hyp2Q (a s : Int) : Mat :=
  fun i j =>
    if i = 0 ∧ j = 0 then a + 1
    else if i = 0 ∧ j = 1 then 1 - a
    else if i = 1 ∧ j = 0 then 2 * s
    else if i = 1 ∧ j = 1 then -(2 * s)
    else 0

private def hyp2d (s : Int) : Vec :=
  fun i => if i = 0 then 4 * (s * s) else -(4 * (s * s))

private theorem hyp2_quasiInv (a s : Int) (hs : s ≠ 0) :
    QuasiInv 2 (hyp2P a s) (hyp2Q a s) (4 * s) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi j hj
    show (0 + hyp2Q a s i 0 * hyp2P a s 0 j) + hyp2Q a s i 1 * hyp2P a s 1 j = if i = j then 4 * s else 0
    have hcase : ∀ i' j' : Nat, (i' = 0 ∨ i' = 1) → (j' = 0 ∨ j' = 1) →
        (0 + hyp2Q a s i' 0 * hyp2P a s 0 j') + hyp2Q a s i' 1 * hyp2P a s 1 j' = if i' = j' then 4 * s else 0 := by
      intro i' j' hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      · unfold hyp2Q hyp2P
        simp only [and_self, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and,
          Int.zero_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
          Int.one_mul, Int.mul_one, Int.mul_comm a (2 * s)]
        omega
    have hi' : i = 0 ∨ i = 1 := if h0 : i = 0 then Or.inl h0 else Or.inr (by omega)
    have hj' : j = 0 ∨ j = 1 := if h0 : j = 0 then Or.inl h0 else Or.inr (by omega)
    exact hcase i j hi' hj'
  · intro i hi j hj
    show (0 + hyp2P a s i 0 * hyp2Q a s 0 j) + hyp2P a s i 1 * hyp2Q a s 1 j = if i = j then 4 * s else 0
    have hcase : ∀ i' j' : Nat, (i' = 0 ∨ i' = 1) → (j' = 0 ∨ j' = 1) →
        (0 + hyp2P a s i' 0 * hyp2Q a s 0 j') + hyp2P a s i' 1 * hyp2Q a s 1 j' = if i' = j' then 4 * s else 0 := by
      intro i' j' hi' hj'
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      · unfold hyp2Q hyp2P
        simp only [and_self, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and,
          Int.zero_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
          Int.one_mul, Int.mul_one, Int.mul_comm a (2 * s)]
        omega
    have hi' : i = 0 ∨ i = 1 := if h0 : i = 0 then Or.inl h0 else Or.inr (by omega)
    have hj' : j = 0 ∨ j = 1 := if h0 : j = 0 then Or.inl h0 else Or.inr (by omega)
    exact hcase i j hi' hj'

private theorem hyp2_diagForm (a s : Int) : DiagForm 2 (hyp2 a s) (hyp2P a s) (hyp2d s) := by
  intro y
  have hz0 : comb 2 y (hyp2P a s) 0 = 2 * s * (y 0 + y 1) := by
    show (0 + y 0 * hyp2P a s 0 0) + y 1 * hyp2P a s 1 0 = 2 * s * (y 0 + y 1)
    unfold hyp2P; simp only [and_self, ↓reduceIte, Nat.one_ne_zero, false_and, Int.zero_add]
    rw [Int.mul_add, Int.mul_comm (2 * s) (y 0), Int.mul_comm (2 * s) (y 1)]
  have hz1 : comb 2 y (hyp2P a s) 1 = (1 - a) * y 0 + (-1 - a) * y 1 := by
    show (0 + y 0 * hyp2P a s 0 1) + y 1 * hyp2P a s 1 1 = _
    unfold hyp2P; simp only [and_self, ↓reduceIte, Nat.one_ne_zero, and_false, false_and, Int.zero_add]
    rw [Int.mul_comm (y 0), Int.mul_comm (y 1)]
  have hq : ∀ z : Vec, quad 2 (hyp2 a s) z = a * (z 0 * z 0) + 2 * s * (z 0 * z 1) := by
    intro z
    show (0 + z 0 * ((0 + hyp2 a s 0 0 * z 0) + hyp2 a s 0 1 * z 1)) +
      z 1 * ((0 + hyp2 a s 1 0 * z 0) + hyp2 a s 1 1 * z 1) = _
    unfold hyp2
    simp only [and_self, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and,
      or_true, true_or, or_self, Int.zero_add, Int.zero_mul, Int.add_zero]
    rw [Int.mul_add, Int.mul_left_comm (z 0) a (z 0), Int.mul_left_comm (z 0) s (z 1),
      Int.mul_left_comm (z 1) s (z 0), Int.mul_comm (z 1) (z 0),
      show 2 * s * (z 0 * z 1) = s * (z 0 * z 1) + s * (z 0 * z 1) by
        rw [show (2 : Int) * s = s + s by omega, Int.add_mul]]
    omega
  rw [hq, hz0, hz1]
  show a * (2 * s * (y 0 + y 1) * (2 * s * (y 0 + y 1))) +
      2 * s * (2 * s * (y 0 + y 1) * ((1 - a) * y 0 + (-1 - a) * y 1)) =
      (0 + hyp2d s 0 * (y 0 * y 0)) + hyp2d s 1 * (y 1 * y 1)
  unfold hyp2d
  simp only [↓reduceIte, Nat.one_ne_zero, Int.zero_add]
  have h4s : (2 * s) * (2 * s) = 4 * (s * s) := by
    rw [Int.mul_assoc 2 s (2 * s), Int.mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s)]; rfl
  have e1 : 2 * s * (y 0 + y 1) * (2 * s * (y 0 + y 1)) =
      4 * (s * s) * ((y 0 + y 1) * (y 0 + y 1)) := by
    rw [Int.mul_assoc (2 * s) (y 0 + y 1), Int.mul_left_comm (y 0 + y 1) (2 * s),
      ← Int.mul_assoc (2 * s) (2 * s), h4s]
  have e2 : 2 * s * (2 * s * (y 0 + y 1) * ((1 - a) * y 0 + (-1 - a) * y 1)) =
      4 * (s * s) * ((y 0 + y 1) * ((1 - a) * y 0 + (-1 - a) * y 1)) := by
    rw [← Int.mul_assoc (2 * s) (2 * s * (y 0 + y 1)), ← Int.mul_assoc (2 * s) (2 * s), h4s,
      Int.mul_assoc (4 * (s * s))]
  rw [e1, e2, Int.mul_left_comm a (4 * (s * s)), ← Int.mul_add]
  have hinner : a * ((y 0 + y 1) * (y 0 + y 1)) + (y 0 + y 1) * ((1 - a) * y 0 + (-1 - a) * y 1) =
      y 0 * y 0 - y 1 * y 1 := by
    have hfactor : a * ((y 0 + y 1) * (y 0 + y 1)) = (y 0 + y 1) * (a * y 0 + a * y 1) := by
      rw [Int.mul_left_comm a (y 0 + y 1) (y 0 + y 1), Int.mul_add]
    rw [hfactor, ← Int.mul_add]
    have hsum : (a * y 0 + a * y 1) + ((1 - a) * y 0 + (-1 - a) * y 1) = y 0 - y 1 := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.neg_mul, Int.one_mul]
      omega
    rw [hsum, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (y 1) (y 0)]
    omega
  rw [hinner, Int.mul_sub, Int.neg_mul]
  omega

theorem hyp2_posIndex (a s : Int) (hs : s ≠ 0) : matPosIndex 2 (hyp2 a s) = 1 := by
  rw [matPosIndex_eq_of_diagForm 2 (hyp2 a s) (hyp2P a s) (hyp2d s) (hyp2_sym a s)
    (quasiInv_rowIndep 2 _ _ _ (hyp2_quasiInv a s hs)) (hyp2_diagForm a s)]
  have hpos : 0 < 4 * (s * s) := Int.mul_pos (by decide) (sq_pos s hs)
  show (0 + boolInd (decide (0 < hyp2d s 0))) + boolInd (decide (0 < hyp2d s 1)) = 1
  unfold hyp2d boolInd
  simp only [↓reduceIte, Nat.one_ne_zero]
  rw [decide_eq_true hpos, decide_eq_false (by omega)]
  rfl

theorem hyp2_negIndex (a s : Int) (hs : s ≠ 0) : matNegIndex 2 (hyp2 a s) = 1 := by
  rw [matNegIndex_eq_of_diagForm 2 (hyp2 a s) (hyp2P a s) (hyp2d s) (hyp2_sym a s)
    (quasiInv_rowIndep 2 _ _ _ (hyp2_quasiInv a s hs)) (hyp2_diagForm a s)]
  have hpos : 0 < 4 * (s * s) := Int.mul_pos (by decide) (sq_pos s hs)
  show (0 + boolInd (decide (hyp2d s 0 < 0))) + boolInd (decide (hyp2d s 1 < 0)) = 1
  unfold hyp2d boolInd
  simp only [↓reduceIte, Nat.one_ne_zero]
  rw [decide_eq_false (by omega), decide_eq_true (by omega)]
  rfl

theorem hyp2_sig (a s : Int) (hs : s ≠ 0) : matSig 2 (hyp2 a s) = 0 := by
  unfold matSig sigOf
  change matPosIndex 2 (hyp2 a s) - matNegIndex 2 (hyp2 a s) = 0
  rw [hyp2_posIndex a s hs, hyp2_negIndex a s hs]
  rfl

/-- Hyperbolic S-equivalence stabilization `[[M, v, 0], [vᵀ, a, s], [0, s, 0]]` of size `n + 2`. -/
def stabHyperbolic (n : Nat) (M : Mat) (v : Vec) (a s : Int) : Mat :=
  fun i j =>
    if i < n ∧ j < n then M i j
    else if i < n ∧ j = n then v i
    else if i = n ∧ j < n then v j
    else if i = n ∧ j = n then a
    else if i = n ∧ j = n + 1 then s
    else if i = n + 1 ∧ j = n then s
    else 0

private theorem nat_cases_add2 (n k : Nat) (hk : k < n + 2) : k < n ∨ k = n ∨ k = n + 1 :=
  if h1 : k < n then Or.inl h1
  else if h2 : k = n then Or.inr (Or.inl h2)
  else Or.inr (Or.inr (by omega))

private theorem stabHyperbolic_lt_lt (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    {i j : Nat} (hi : i < n) (hj : j < n) : stabHyperbolic n M v a s i j = M i j := by
  unfold stabHyperbolic; rw [ite_eq_left ⟨hi, hj⟩]

private theorem stabHyperbolic_lt_n (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    {i : Nat} (hi : i < n) : stabHyperbolic n M v a s i n = v i := by
  unfold stabHyperbolic
  rw [ite_eq_right (fun h : i < n ∧ n < n => Nat.lt_irrefl n h.2), ite_eq_left ⟨hi, rfl⟩]

private theorem stabHyperbolic_n_lt (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    {j : Nat} (hj : j < n) : stabHyperbolic n M v a s n j = v j := by
  unfold stabHyperbolic
  rw [ite_eq_right (fun h : n < n ∧ j < n => Nat.lt_irrefl n h.1),
    ite_eq_right (fun h : n < n ∧ j = n => Nat.lt_irrefl n h.1), ite_eq_left ⟨rfl, hj⟩]

private theorem stabHyperbolic_n_n (n : Nat) (M : Mat) (v : Vec) (a s : Int) :
    stabHyperbolic n M v a s n n = a := by
  unfold stabHyperbolic
  rw [ite_eq_right (fun h : n < n ∧ n < n => Nat.lt_irrefl n h.1),
    ite_eq_right (fun h : n < n ∧ n = n => Nat.lt_irrefl n h.1),
    ite_eq_right (fun h : n = n ∧ n < n => Nat.lt_irrefl n h.2), ite_eq_left ⟨rfl, rfl⟩]

private theorem stabHyperbolic_n_succ (n : Nat) (M : Mat) (v : Vec) (a s : Int) :
    stabHyperbolic n M v a s n (n + 1) = s := by
  unfold stabHyperbolic
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  rw [ite_eq_right (fun h : n < n ∧ n + 1 < n => hlt h.2),
    ite_eq_right (fun h : n < n ∧ n + 1 = n => hne h.2),
    ite_eq_right (fun h : n = n ∧ n + 1 < n => hlt h.2),
    ite_eq_right (fun h : n = n ∧ n + 1 = n => hne h.2), ite_eq_left ⟨rfl, rfl⟩]

private theorem stabHyperbolic_succ_n (n : Nat) (M : Mat) (v : Vec) (a s : Int) :
    stabHyperbolic n M v a s (n + 1) n = s := by
  unfold stabHyperbolic
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  rw [ite_eq_right (fun h : n + 1 < n ∧ n < n => hlt h.1),
    ite_eq_right (fun h : n + 1 < n ∧ n = n => hlt h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n < n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n = n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n = n + 1 => hne h.1), ite_eq_left ⟨rfl, rfl⟩]

private theorem stabHyperbolic_lt_succ (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    {i : Nat} (hi : i < n) : stabHyperbolic n M v a s i (n + 1) = 0 := by
  unfold stabHyperbolic
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  have hine : i ≠ n := Nat.ne_of_lt hi
  rw [ite_eq_right (fun h : i < n ∧ n + 1 < n => hlt h.2),
    ite_eq_right (fun h : i < n ∧ n + 1 = n => hne h.2),
    ite_eq_right (fun h : i = n ∧ n + 1 < n => hlt h.2),
    ite_eq_right (fun h : i = n ∧ n + 1 = n => hne h.2),
    ite_eq_right (fun h : i = n ∧ n + 1 = n + 1 => hine h.1),
    ite_eq_right (fun h : i = n + 1 ∧ n + 1 = n => hne h.2)]

private theorem stabHyperbolic_succ_lt (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    {j : Nat} (hj : j < n) : stabHyperbolic n M v a s (n + 1) j = 0 := by
  unfold stabHyperbolic
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  have hjne : j ≠ n := Nat.ne_of_lt hj
  rw [ite_eq_right (fun h : n + 1 < n ∧ j < n => hlt h.1),
    ite_eq_right (fun h : n + 1 < n ∧ j = n => hlt h.1),
    ite_eq_right (fun h : n + 1 = n ∧ j < n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ j = n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ j = n + 1 => hne h.1),
    ite_eq_right (fun h : n + 1 = n + 1 ∧ j = n => hjne h.2)]

private theorem stabHyperbolic_succ_succ (n : Nat) (M : Mat) (v : Vec) (a s : Int) :
    stabHyperbolic n M v a s (n + 1) (n + 1) = 0 := by
  unfold stabHyperbolic
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  rw [ite_eq_right (fun h : n + 1 < n ∧ n + 1 < n => hlt h.1),
    ite_eq_right (fun h : n + 1 < n ∧ n + 1 = n => hlt h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n + 1 < n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n + 1 = n => hne h.1),
    ite_eq_right (fun h : n + 1 = n ∧ n + 1 = n + 1 => hne h.1),
    ite_eq_right (fun h : n + 1 = n + 1 ∧ n + 1 = n => hne h.2)]

theorem stabHyperbolic_sym (n : Nat) (M : Mat) (v : Vec) (a s : Int) (hM : Sym n M) :
    Sym (n + 2) (stabHyperbolic n M v a s) := by
  intro i hi j hj
  rcases nat_cases_add2 n i hi with hin | hiEq | hiEq <;>
    rcases nat_cases_add2 n j hj with hjn | hjEq | hjEq
  · rw [stabHyperbolic_lt_lt n M v a s hin hjn, stabHyperbolic_lt_lt n M v a s hjn hin, hM i hin j hjn]
  · subst j; rw [stabHyperbolic_lt_n n M v a s hin, stabHyperbolic_n_lt n M v a s hin]
  · subst j; rw [stabHyperbolic_lt_succ n M v a s hin, stabHyperbolic_succ_lt n M v a s hin]
  · subst i; rw [stabHyperbolic_n_lt n M v a s hjn, stabHyperbolic_lt_n n M v a s hjn]
  · subst i; subst j; rfl
  · subst i; subst j; rw [stabHyperbolic_n_succ, stabHyperbolic_succ_n]
  · subst i; rw [stabHyperbolic_succ_lt n M v a s hjn, stabHyperbolic_lt_succ n M v a s hjn]
  · subst i; subst j; rw [stabHyperbolic_succ_n, stabHyperbolic_n_succ]
  · subst i; subst j; rfl

private def stabE (n : Nat) (v : Vec) (s : Int) : Mat :=
  fun i j =>
    if i < n then (if j = i then s else if j = n + 1 then -(v i) else 0)
    else if i = j then 1 else 0

private def stabF (n : Nat) (v : Vec) (s : Int) : Mat :=
  fun i j =>
    if i < n then (if j = i then 1 else if j = n + 1 then v i else 0)
    else if i = j then s else 0

private theorem stabE_quasiInv (n : Nat) (v : Vec) (s : Int) (hs : s ≠ 0) :
    QuasiInv (n + 2) (stabE n v s) (stabF n v s) s := by
  have hlt1 : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne1 : n + 1 ≠ n := Nat.succ_ne_self n
  have hne1' : n ≠ n + 1 := hne1.symm
  refine ⟨hs, ?_, ?_⟩
  · intro i hi j hj
    show (sumTo n (fun k => stabF n v s i k * stabE n v s k j) +
        stabF n v s i n * stabE n v s n j) +
        stabF n v s i (n + 1) * stabE n v s (n + 1) j = if i = j then s else 0
    rcases Nat.lt_or_ge i n with hin | hin
    · have h1 : sumTo n (fun k => stabF n v s i k * stabE n v s k j) =
          if j = i then s else if j = n + 1 then -(v i) else 0 := by
        rw [sumTo_congr _ (fun k => delta i k * (if j = k then s else if j = n + 1 then -(v k) else 0)) n
            (fun k hk => by
              unfold stabF stabE delta
              rw [ite_eq_left hin, ite_eq_left hk]
              by_cases e : k = i
              · subst k; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul]
              · have hkn : k ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hk)
                rw [ite_eq_right e, ite_eq_right hkn, Int.zero_mul, ite_eq_right (fun h => e h.symm), Int.zero_mul]),
          sumTo_delta _ i n hin]
      have h2 : stabF n v s i n = 0 := by
        unfold stabF
        rw [ite_eq_left hin, ite_eq_right (Nat.ne_of_gt hin), ite_eq_right hne1']
      have h3 : stabF n v s i (n + 1) = v i := by
        unfold stabF
        rw [ite_eq_left hin, ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_of_lt hin)), ite_eq_left rfl]
      have h4 : stabE n v s (n + 1) j = if n + 1 = j then 1 else 0 := by
        unfold stabE; rw [ite_eq_right hlt1]
      rw [h1, h2, h3, h4, Int.zero_mul, Int.add_zero]
      by_cases hij : i = j
      · subst j
        have hni : n + 1 ≠ i := Nat.ne_of_gt (Nat.lt_succ_of_lt hin)
        rw [ite_eq_left rfl, ite_eq_right hni, Int.mul_zero, Int.add_zero, ite_eq_left rfl]
      · have hji : j ≠ i := fun h => hij h.symm
        rw [ite_eq_right hji]
        by_cases hjn : j = n + 1
        · subst j
          rw [ite_eq_left rfl, ite_eq_left rfl, Int.mul_one, ite_eq_right hij]; omega
        · rw [ite_eq_right hjn, ite_eq_right (fun h => hjn h.symm), Int.mul_zero, Int.add_zero, ite_eq_right hij]
    · have h1 : sumTo n (fun k => stabF n v s i k * stabE n v s k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold stabF
          rw [ite_eq_right (Nat.not_lt.mpr hin), ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hin)), Int.zero_mul]),
          sumTo_zero]
      rw [h1, Int.zero_add]
      have hi_cases : i = n ∨ i = n + 1 := if h0 : i = n then Or.inl h0 else Or.inr (by omega)
      rcases hi_cases with hiEq | hiEq
      · subst i
        have hfn : stabF n v s n n = s := by unfold stabF; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
        have hf1 : stabF n v s n (n + 1) = 0 := by unfold stabF; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_right hne1']
        have hen : stabE n v s n j = if n = j then 1 else 0 := by unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n)]
        rw [hfn, hf1, hen, Int.zero_mul, Int.add_zero]
        by_cases hjn : n = j
        · rw [ite_eq_left hjn, Int.mul_one, ite_eq_left hjn]
        · rw [ite_eq_right hjn, Int.mul_zero, ite_eq_right hjn]
      · subst i
        have hfn : stabF n v s (n + 1) n = 0 := by unfold stabF; rw [ite_eq_right hlt1, ite_eq_right hne1]
        have hf1 : stabF n v s (n + 1) (n + 1) = s := by unfold stabF; rw [ite_eq_right hlt1, ite_eq_left rfl]
        have he1 : stabE n v s (n + 1) j = if n + 1 = j then 1 else 0 := by unfold stabE; rw [ite_eq_right hlt1]
        rw [hfn, hf1, he1, Int.zero_mul, Int.zero_add]
        by_cases hjn : n + 1 = j
        · rw [ite_eq_left hjn, Int.mul_one, ite_eq_left hjn]
        · rw [ite_eq_right hjn, Int.mul_zero, ite_eq_right hjn]
  · intro i hi j hj
    show (sumTo n (fun k => stabE n v s i k * stabF n v s k j) +
        stabE n v s i n * stabF n v s n j) +
        stabE n v s i (n + 1) * stabF n v s (n + 1) j = if i = j then s else 0
    rcases Nat.lt_or_ge i n with hin | hin
    · have h1 : sumTo n (fun k => stabE n v s i k * stabF n v s k j) =
          s * (if j = i then 1 else if j = n + 1 then v i else 0) := by
        rw [sumTo_congr _ (fun k => delta i k * (s * (if j = k then 1 else if j = n + 1 then v k else 0))) n
            (fun k hk => by
              unfold stabE stabF delta
              rw [ite_eq_left hin, ite_eq_left hk]
              by_cases e : k = i
              · subst k; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul]
              · have hkn : k ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hk)
                rw [ite_eq_right e, ite_eq_right hkn, Int.zero_mul, ite_eq_right (fun h => e h.symm), Int.zero_mul]),
          sumTo_delta _ i n hin]
      have h2 : stabE n v s i n = 0 := by
        unfold stabE
        rw [ite_eq_left hin, ite_eq_right (Nat.ne_of_gt hin), ite_eq_right hne1']
      have h3 : stabE n v s i (n + 1) = -(v i) := by
        unfold stabE
        rw [ite_eq_left hin, ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_of_lt hin)), ite_eq_left rfl]
      have h4 : stabF n v s (n + 1) j = if n + 1 = j then s else 0 := by
        unfold stabF; rw [ite_eq_right hlt1]
      rw [h1, h2, h3, h4, Int.zero_mul, Int.add_zero]
      by_cases hij : i = j
      · subst j
        have hni : n + 1 ≠ i := Nat.ne_of_gt (Nat.lt_succ_of_lt hin)
        rw [ite_eq_left rfl, ite_eq_right hni, Int.mul_one, Int.mul_zero, Int.add_zero, ite_eq_left rfl]
      · have hji : j ≠ i := fun h => hij h.symm
        rw [ite_eq_right hji]
        by_cases hjn : j = n + 1
        · subst j
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij, Int.neg_mul, Int.mul_comm (v i) s]; omega
        · rw [ite_eq_right hjn, ite_eq_right (fun h => hjn h.symm), Int.mul_zero, Int.mul_zero,
            Int.add_zero, ite_eq_right hij]
    · have h1 : sumTo n (fun k => stabE n v s i k * stabF n v s k j) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun k hk => by
          unfold stabE
          rw [ite_eq_right (Nat.not_lt.mpr hin), ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hin)), Int.zero_mul]),
          sumTo_zero]
      rw [h1, Int.zero_add]
      have hi_cases : i = n ∨ i = n + 1 := if h0 : i = n then Or.inl h0 else Or.inr (by omega)
      rcases hi_cases with hiEq | hiEq
      · subst i
        have hen : stabE n v s n n = 1 := by unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
        have he1 : stabE n v s n (n + 1) = 0 := by unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_right hne1']
        have hfn : stabF n v s n j = if n = j then s else 0 := by unfold stabF; rw [ite_eq_right (Nat.lt_irrefl n)]
        rw [hen, he1, hfn, Int.one_mul, Int.zero_mul, Int.add_zero]
      · subst i
        have hen : stabE n v s (n + 1) n = 0 := by unfold stabE; rw [ite_eq_right hlt1, ite_eq_right hne1]
        have he1 : stabE n v s (n + 1) (n + 1) = 1 := by unfold stabE; rw [ite_eq_right hlt1, ite_eq_left rfl]
        have hf1 : stabF n v s (n + 1) j = if n + 1 = j then s else 0 := by unfold stabF; rw [ite_eq_right hlt1]
        rw [hen, he1, hf1, Int.zero_mul, Int.zero_add, Int.one_mul]

private theorem comb_stabE_lt (n : Nat) (v : Vec) (s : Int) (y : Vec) (r : Nat) (hr : r < n) :
    comb (n + 2) y (stabE n v s) r = s * y r := by
  show (sumTo n (fun i => y i * stabE n v s i r) + y n * stabE n v s n r) +
      y (n + 1) * stabE n v s (n + 1) r = s * y r
  have h1 : sumTo n (fun i => y i * stabE n v s i r) = s * y r := by
    rw [sumTo_congr _ (fun i => delta r i * (s * y i)) n (fun i hi => by
      unfold stabE delta
      rw [ite_eq_left hi]
      by_cases e : r = i
      · subst i; rw [ite_eq_left rfl, ite_eq_left rfl, Int.one_mul, Int.mul_comm]
      · rw [ite_eq_right e, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt hr)), Int.mul_zero,
          ite_eq_right e, Int.zero_mul]),
      sumTo_delta (fun i => s * y i) r n hr]
  have h2 : stabE n v s n r = 0 := by
    unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_right (Nat.ne_of_gt hr)]
  have h3 : stabE n v s (n + 1) r = 0 := by
    unfold stabE
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_succ n)), ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_of_lt hr))]
  rw [h1, h2, h3, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]

private theorem comb_stabE_n (n : Nat) (v : Vec) (s : Int) (y : Vec) :
    comb (n + 2) y (stabE n v s) n = y n := by
  show (sumTo n (fun i => y i * stabE n v s i n) + y n * stabE n v s n n) +
      y (n + 1) * stabE n v s (n + 1) n = y n
  have h1 : sumTo n (fun i => y i * stabE n v s i n) = 0 := by
    rw [sumTo_congr _ (fun _ => 0) n (fun i hi => by
      unfold stabE
      rw [ite_eq_left hi, ite_eq_right (Nat.ne_of_gt hi), ite_eq_right (Nat.succ_ne_self n).symm, Int.mul_zero]),
      sumTo_zero]
  have h2 : stabE n v s n n = 1 := by unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]
  have h3 : stabE n v s (n + 1) n = 0 := by
    unfold stabE; rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_succ n)), ite_eq_right (Nat.succ_ne_self n)]
  rw [h1, h2, h3, Int.zero_add, Int.mul_one, Int.mul_zero, Int.add_zero]

private theorem comb_stabE_succ (n : Nat) (v : Vec) (s : Int) (y : Vec) :
    comb (n + 2) y (stabE n v s) (n + 1) = y (n + 1) - sumTo n (fun i => y i * v i) := by
  show (sumTo n (fun i => y i * stabE n v s i (n + 1)) + y n * stabE n v s n (n + 1)) +
      y (n + 1) * stabE n v s (n + 1) (n + 1) = _
  have h1 : sumTo n (fun i => y i * stabE n v s i (n + 1)) = -sumTo n (fun i => y i * v i) := by
    rw [← sumTo_neg]
    exact sumTo_congr _ _ n (fun i hi => by
      unfold stabE
      rw [ite_eq_left hi, ite_eq_right (Nat.ne_of_gt (Nat.lt_succ_of_lt hi)), ite_eq_left rfl, Int.mul_neg])
  have h2 : stabE n v s n (n + 1) = 0 := by
    unfold stabE; rw [ite_eq_right (Nat.lt_irrefl n), ite_eq_right (Nat.succ_ne_self n).symm]
  have h3 : stabE n v s (n + 1) (n + 1) = 1 := by
    unfold stabE; rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_succ n)), ite_eq_left rfl]
  rw [h1, h2, h3, Int.mul_zero, Int.add_zero, Int.mul_one]
  omega

private theorem quad_stabHyperbolic_eval (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    (hM : Sym n M) (z : Vec) :
    quad (n + 2) (stabHyperbolic n M v a s) z =
      quad n M z + 2 * z n * sumTo n (fun i => z i * v i) + a * (z n * z n) + 2 * s * (z n * z (n + 1)) := by
  have hsym := stabHyperbolic_sym n M v a s hM
  rw [quad_succ_sym (n + 1) (stabHyperbolic n M v a s) hsym]
  have hsym1 : Sym (n + 1) (stabHyperbolic n M v a s) := fun i hi j hj =>
    hsym i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
  rw [quad_succ_sym n (stabHyperbolic n M v a s) hsym1]
  have hqM : quad n (stabHyperbolic n M v a s) z = quad n M z :=
    quad_congr_mat n _ M (fun i hi j hj => by unfold stabHyperbolic; rw [ite_eq_left ⟨hi, hj⟩]) z
  have hv : sumTo n (fun i => z i * stabHyperbolic n M v a s i n) = sumTo n (fun i => z i * v i) :=
    sumTo_congr _ _ n (fun i hi => by
      unfold stabHyperbolic
      rw [ite_eq_right (fun h => Nat.lt_irrefl n h.2), ite_eq_left ⟨hi, rfl⟩])
  have ha : stabHyperbolic n M v a s n n = a := stabHyperbolic_n_n n M v a s
  have hlast : stabHyperbolic n M v a s (n + 1) (n + 1) = 0 := stabHyperbolic_succ_succ n M v a s
  have hcross : sumTo (n + 1) (fun i => z i * stabHyperbolic n M v a s i (n + 1)) = z n * s := by
    show sumTo n (fun i => z i * stabHyperbolic n M v a s i (n + 1)) +
        z n * stabHyperbolic n M v a s n (n + 1) = z n * s
    have h0 : sumTo n (fun i => z i * stabHyperbolic n M v a s i (n + 1)) = 0 := by
      rw [sumTo_congr _ (fun _ => 0) n (fun i hi => by
        rw [stabHyperbolic_lt_succ n M v a s hi, Int.mul_zero]), sumTo_zero]
    rw [h0, stabHyperbolic_n_succ, Int.zero_add]
  rw [hqM, hv, ha, hlast, hcross, Int.zero_mul, Int.add_zero]
  have hcomm : 2 * z (n + 1) * (z n * s) = 2 * s * (z n * z (n + 1)) := by
    rw [Int.mul_assoc 2 (z (n + 1)) (z n * s), Int.mul_left_comm (z (n + 1)) (z n) s,
      Int.mul_comm (z (n + 1)) s, Int.mul_left_comm (z n) s (z (n + 1)),
      ← Int.mul_assoc 2 s (z n * z (n + 1))]
  rw [hcomm]

private theorem quad_stabHyperbolic_decouple (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    (hM : Sym n M) (y : Vec) :
    quad (n + 2) (stabHyperbolic n M v a s) (comb (n + 2) y (stabE n v s)) =
      quad (n + 2) (blockDiag n (scaleM (s * s) M) (hyp2 a s)) y := by
  rw [quad_stabHyperbolic_eval n M v a s hM,
    quad_congr_vec n M _ (fun r => s * y r) (comb_stabE_lt n v s y),
    quad_scale_vec, comb_stabE_n, comb_stabE_succ]
  have hlin : sumTo n (fun i => comb (n + 2) y (stabE n v s) i * v i) =
      s * sumTo n (fun i => y i * v i) := by
    rw [sumTo_congr _ (fun i => s * (y i * v i)) n (fun i hi => by
      rw [comb_stabE_lt n v s y i hi, Int.mul_assoc]), sumTo_mul_left]
  rw [hlin, quad_blockDiag n 2 (scaleM (s * s) M) (hyp2 a s) y, quad_scaleM]
  have hhyp : quad 2 (hyp2 a s) (fun i => y (n + i)) =
      a * (y n * y n) + 2 * s * (y n * y (n + 1)) := by
    show (0 + y (n + 0) * ((0 + hyp2 a s 0 0 * y (n + 0)) + hyp2 a s 0 1 * y (n + 1))) +
      y (n + 1) * ((0 + hyp2 a s 1 0 * y (n + 0)) + hyp2 a s 1 1 * y (n + 1)) = _
    unfold hyp2
    simp only [and_self, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and,
      or_true, true_or, or_self, Int.zero_add, Int.zero_mul, Int.add_zero, Nat.add_zero]
    rw [Int.mul_add, Int.mul_left_comm (y n) a (y n), Int.mul_left_comm (y n) s (y (n + 1)),
      Int.mul_left_comm (y (n + 1)) s (y n), Int.mul_comm (y (n + 1)) (y n),
      show 2 * s * (y n * y (n + 1)) = s * (y n * y (n + 1)) + s * (y n * y (n + 1)) by
        rw [show (2 : Int) * s = s + s by omega, Int.add_mul]]
    omega
  rw [hhyp]
  have hcancel : 2 * y n * (s * sumTo n (fun i => y i * v i)) +
      2 * s * (y n * (y (n + 1) - sumTo n (fun i => y i * v i))) =
      2 * s * (y n * y (n + 1)) := by
    have h1 : 2 * y n * (s * sumTo n (fun i => y i * v i)) =
        2 * s * (y n * sumTo n (fun i => y i * v i)) := by
      rw [Int.mul_assoc 2 (y n), Int.mul_left_comm (y n) s (sumTo n (fun i => y i * v i)),
        ← Int.mul_assoc 2 s]
    rw [h1, Int.mul_sub (y n), Int.mul_sub (2 * s)]
    omega
  omega

theorem posIndex_stabHyperbolic (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    (hM : Sym n M) (hs : s ≠ 0) :
    matPosIndex (n + 2) (stabHyperbolic n M v a s) = matPosIndex n M + 1 := by
  let B := blockDiag n (scaleM (s * s) M) (hyp2 a s)
  have hB : Sym (n + 2) B := blockDiag_sym n 2 _ _ (scaleM_sym n (s * s) M hM) (hyp2_sym a s)
  have hspec := lagrangeDiag_spec (n + 2) B hB
  have hP : RowIndep (n + 2) (mmul (n + 2) (lagrangeDiag (n + 2) B).1 (stabE n v s)) :=
    rowIndep_mmul (n + 2) _ _ (quasiInv_rowIndep (n + 2) _ _ _ hspec.1)
      (quasiInv_rowIndep (n + 2) _ _ _ (stabE_quasiInv n v s hs))
  have hd : DiagForm (n + 2) (stabHyperbolic n M v a s)
      (mmul (n + 2) (lagrangeDiag (n + 2) B).1 (stabE n v s)) (matDiag (n + 2) B) := by
    intro y
    rw [quad_congr_vec (n + 2) _ _ (comb (n + 2) (comb (n + 2) y (lagrangeDiag (n + 2) B).1) (stabE n v s))
        (fun j _ => (comb_assoc (n + 2) y _ _ j).symm),
      quad_stabHyperbolic_decouple n M v a s hM]
    exact hspec.2 y
  rw [matPosIndex_eq_of_diagForm (n + 2) _ _ _ (stabHyperbolic_sym n M v a s hM) hP hd]
  show matPosIndex (n + 2) B = matPosIndex n M + 1
  rw [posIndex_blockDiag n 2 (scaleM (s * s) M) (hyp2 a s) (scaleM_sym n (s * s) M hM) (hyp2_sym a s),
    matPosIndex_scaleM_pos n (s * s) (sq_pos s hs) M hM, hyp2_posIndex a s hs]

theorem negIndex_stabHyperbolic (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    (hM : Sym n M) (hs : s ≠ 0) :
    matNegIndex (n + 2) (stabHyperbolic n M v a s) = matNegIndex n M + 1 := by
  let B := blockDiag n (scaleM (s * s) M) (hyp2 a s)
  have hB : Sym (n + 2) B := blockDiag_sym n 2 _ _ (scaleM_sym n (s * s) M hM) (hyp2_sym a s)
  have hspec := lagrangeDiag_spec (n + 2) B hB
  have hP : RowIndep (n + 2) (mmul (n + 2) (lagrangeDiag (n + 2) B).1 (stabE n v s)) :=
    rowIndep_mmul (n + 2) _ _ (quasiInv_rowIndep (n + 2) _ _ _ hspec.1)
      (quasiInv_rowIndep (n + 2) _ _ _ (stabE_quasiInv n v s hs))
  have hd : DiagForm (n + 2) (stabHyperbolic n M v a s)
      (mmul (n + 2) (lagrangeDiag (n + 2) B).1 (stabE n v s)) (matDiag (n + 2) B) := by
    intro y
    rw [quad_congr_vec (n + 2) _ _ (comb (n + 2) (comb (n + 2) y (lagrangeDiag (n + 2) B).1) (stabE n v s))
        (fun j _ => (comb_assoc (n + 2) y _ _ j).symm),
      quad_stabHyperbolic_decouple n M v a s hM]
    exact hspec.2 y
  rw [matNegIndex_eq_of_diagForm (n + 2) _ _ _ (stabHyperbolic_sym n M v a s hM) hP hd]
  show matNegIndex (n + 2) B = matNegIndex n M + 1
  rw [negIndex_blockDiag n 2 (scaleM (s * s) M) (hyp2 a s) (scaleM_sym n (s * s) M hM) (hyp2_sym a s),
    matNegIndex_scaleM_pos n (s * s) (sq_pos s hs) M hM, hyp2_negIndex a s hs]

/-- **Theorem 3 (Hyperbolic S-Equivalence Stabilization for all `n`)**:
    adding `[[M, v, 0], [vᵀ, a, s], [0, s, 0]]` (`s ≠ 0`, in particular `s = ±1`) leaves `matSig` invariant. -/
theorem sig_stabHyperbolic (n : Nat) (M : Mat) (v : Vec) (a s : Int)
    (hM : Sym n M) (hs : s ≠ 0) :
    matSig (n + 2) (stabHyperbolic n M v a s) = matSig n M := by
  unfold matSig sigOf
  change matPosIndex (n + 2) (stabHyperbolic n M v a s) -
      matNegIndex (n + 2) (stabHyperbolic n M v a s) = matPosIndex n M - matNegIndex n M
  rw [posIndex_stabHyperbolic n M v a s hM hs, negIndex_stabHyperbolic n M v a s hM hs]
  omega

/-- Asymmetric Seifert column enlargement `[[V, u, 0], [0, 0, s], [0, 0, 0]]` (`s = ±1`). -/
def seifertColStab (n : Nat) (V : Mat) (u : Vec) (s : Int) : Mat :=
  fun i j =>
    if i < n ∧ j < n then V i j
    else if i < n ∧ j = n then u i
    else if i = n ∧ j = n + 1 then s
    else 0

/-- Asymmetric Seifert row enlargement `[[V, 0, 0], [uᵀ, 0, 0], [0, s, 0]]` (`s = ±1`). -/
def seifertRowStab (n : Nat) (V : Mat) (u : Vec) (s : Int) : Mat :=
  fun i j =>
    if i < n ∧ j < n then V i j
    else if i = n ∧ j < n then u j
    else if i = n + 1 ∧ j = n then s
    else 0

theorem sig_seifert_col_stab (n : Nat) (V : Mat) (u : Vec) (s : Int) (hs : s ≠ 0) :
    matSig (n + 2) (symForm (seifertColStab n V u s)) = matSig n (symForm V) := by
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  have heq : ∀ i, i < n + 2 → ∀ j, j < n + 2 →
      symForm (seifertColStab n V u s) i j = stabHyperbolic n (symForm V) u 0 s i j := by
    intro i hi j hj
    rcases nat_cases_add2 n i hi with hin | hiEq | hiEq <;>
      rcases nat_cases_add2 n j hj with hjn | hjEq | hjEq
    · rw [stabHyperbolic_lt_lt n _ u 0 s hin hjn]
      unfold symForm seifertColStab
      rw [ite_eq_left ⟨hin, hjn⟩, ite_eq_left ⟨hjn, hin⟩]
    · subst j
      rw [stabHyperbolic_lt_n n _ u 0 s hin]
      unfold symForm seifertColStab
      have hi1 : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hin)
      rw [ite_eq_right (fun h : i < n ∧ n < n => Nat.lt_irrefl n h.2), ite_eq_left ⟨hin, rfl⟩,
        ite_eq_right (fun h : n < n ∧ i < n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n < n ∧ i = n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n = n ∧ i = n + 1 => hi1 h.2), Int.add_zero]
    · subst j
      rw [stabHyperbolic_lt_succ n _ u 0 s hin]
      unfold symForm seifertColStab
      have hine : i ≠ n := Nat.ne_of_lt hin
      rw [ite_eq_right (fun h : i < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : i < n ∧ n + 1 = n => hne h.2),
        ite_eq_right (fun h : i = n ∧ n + 1 = n + 1 => hine h.1),
        ite_eq_right (fun h : n + 1 < n ∧ i < n => hlt h.1),
        ite_eq_right (fun h : n + 1 < n ∧ i = n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ i = n + 1 => hne h.1)]; rfl
    · subst i
      rw [stabHyperbolic_n_lt n _ u 0 s hjn]
      unfold symForm seifertColStab
      have hj1 : j ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hjn)
      rw [ite_eq_right (fun h : n < n ∧ j < n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n < n ∧ j = n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n = n ∧ j = n + 1 => hj1 h.2),
        ite_eq_right (fun h : j < n ∧ n < n => Nat.lt_irrefl n h.2),
        ite_eq_left ⟨hjn, rfl⟩, Int.zero_add]
    · subst i; subst j
      rw [stabHyperbolic_n_n]
      unfold symForm seifertColStab
      rw [ite_eq_right (fun h : n < n ∧ n < n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n < n ∧ n = n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n = n ∧ n = n + 1 => hne h.2.symm)]; rfl
    · subst i; subst j
      rw [stabHyperbolic_n_succ]
      unfold symForm seifertColStab
      rw [ite_eq_right (fun h : n < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n < n ∧ n + 1 = n => hne h.2),
        ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (fun h : n + 1 < n ∧ n < n => hlt h.1),
        ite_eq_right (fun h : n + 1 < n ∧ n = n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n = n + 1 => hne h.1), Int.add_zero]
    · subst i
      rw [stabHyperbolic_succ_lt n _ u 0 s hjn]
      unfold symForm seifertColStab
      have hjne : j ≠ n := Nat.ne_of_lt hjn
      rw [ite_eq_right (fun h : n + 1 < n ∧ j < n => hlt h.1),
        ite_eq_right (fun h : n + 1 < n ∧ j = n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ j = n + 1 => hne h.1),
        ite_eq_right (fun h : j < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : j < n ∧ n + 1 = n => hne h.2),
        ite_eq_right (fun h : j = n ∧ n + 1 = n + 1 => hjne h.1)]; rfl
    · subst i; subst j
      rw [stabHyperbolic_succ_n]
      unfold symForm seifertColStab
      rw [ite_eq_right (fun h : n + 1 < n ∧ n < n => hlt h.1),
        ite_eq_right (fun h : n + 1 < n ∧ n = n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n = n + 1 => hne h.1),
        ite_eq_right (fun h : n < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n < n ∧ n + 1 = n => hne h.2),
        ite_eq_left ⟨rfl, rfl⟩, Int.zero_add]
    · subst i; subst j
      rw [stabHyperbolic_succ_succ]
      unfold symForm seifertColStab
      rw [ite_eq_right (fun h : n + 1 < n ∧ n + 1 < n => hlt h.1),
        ite_eq_right (fun h : n + 1 < n ∧ n + 1 = n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n + 1 = n + 1 => hne h.1)]; rfl
  rw [matSig_congr_mat (n + 2) _ _ (symForm_sym (n + 2) _) heq]
  exact sig_stabHyperbolic n (symForm V) u 0 s (symForm_sym n V) hs

theorem sig_seifert_row_stab (n : Nat) (V : Mat) (u : Vec) (s : Int) (hs : s ≠ 0) :
    matSig (n + 2) (symForm (seifertRowStab n V u s)) = matSig n (symForm V) := by
  have hlt : ¬ (n + 1 < n) := Nat.not_lt.mpr (Nat.le_succ n)
  have hne : n + 1 ≠ n := Nat.succ_ne_self n
  have heq : ∀ i, i < n + 2 → ∀ j, j < n + 2 →
      symForm (seifertRowStab n V u s) i j = stabHyperbolic n (symForm V) u 0 s i j := by
    intro i hi j hj
    rcases nat_cases_add2 n i hi with hin | hiEq | hiEq <;>
      rcases nat_cases_add2 n j hj with hjn | hjEq | hjEq
    · rw [stabHyperbolic_lt_lt n _ u 0 s hin hjn]
      unfold symForm seifertRowStab
      rw [ite_eq_left ⟨hin, hjn⟩, ite_eq_left ⟨hjn, hin⟩]
    · subst j
      rw [stabHyperbolic_lt_n n _ u 0 s hin]
      unfold symForm seifertRowStab
      have hine : i ≠ n := Nat.ne_of_lt hin
      have hi1 : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hin)
      rw [ite_eq_right (fun h : i < n ∧ n < n => Nat.lt_irrefl n h.2),
        ite_eq_right (fun h : i = n ∧ n < n => hine h.1),
        ite_eq_right (fun h : i = n + 1 ∧ n = n => hi1 h.1),
        ite_eq_right (fun h : n < n ∧ i < n => Nat.lt_irrefl n h.1),
        ite_eq_left ⟨rfl, hin⟩, Int.zero_add]
    · subst j
      rw [stabHyperbolic_lt_succ n _ u 0 s hin]
      unfold symForm seifertRowStab
      have hine : i ≠ n := Nat.ne_of_lt hin
      rw [ite_eq_right (fun h : i < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : i = n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : i = n + 1 ∧ n + 1 = n => hne h.2),
        ite_eq_right (fun h : n + 1 < n ∧ i < n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ i < n => hne h.1),
        ite_eq_right (fun h : n + 1 = n + 1 ∧ i = n => hine h.2)]; rfl
    · subst i
      rw [stabHyperbolic_n_lt n _ u 0 s hjn]
      unfold symForm seifertRowStab
      have hjne : j ≠ n := Nat.ne_of_lt hjn
      have hj1 : j ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hjn)
      rw [ite_eq_right (fun h : n < n ∧ j < n => Nat.lt_irrefl n h.1),
        ite_eq_left ⟨rfl, hjn⟩,
        ite_eq_right (fun h : j < n ∧ n < n => Nat.lt_irrefl n h.2),
        ite_eq_right (fun h : j = n ∧ n < n => hjne h.1),
        ite_eq_right (fun h : j = n + 1 ∧ n = n => hj1 h.1), Int.add_zero]
    · subst i; subst j
      rw [stabHyperbolic_n_n]
      unfold symForm seifertRowStab
      rw [ite_eq_right (fun h : n < n ∧ n < n => Nat.lt_irrefl n h.1),
        ite_eq_right (fun h : n = n ∧ n < n => Nat.lt_irrefl n h.2),
        ite_eq_right (fun h : n = n + 1 ∧ n = n => hne h.1.symm)]; rfl
    · subst i; subst j
      rw [stabHyperbolic_n_succ]
      unfold symForm seifertRowStab
      rw [ite_eq_right (fun h : n < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n = n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n = n + 1 ∧ n + 1 = n => hne h.2),
        ite_eq_right (fun h : n + 1 < n ∧ n < n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n < n => hne h.1),
        ite_eq_left ⟨rfl, rfl⟩, Int.zero_add]
    · subst i
      rw [stabHyperbolic_succ_lt n _ u 0 s hjn]
      unfold symForm seifertRowStab
      have hjne : j ≠ n := Nat.ne_of_lt hjn
      rw [ite_eq_right (fun h : n + 1 < n ∧ j < n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ j < n => hne h.1),
        ite_eq_right (fun h : n + 1 = n + 1 ∧ j = n => hjne h.2),
        ite_eq_right (fun h : j < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : j = n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : j = n + 1 ∧ n + 1 = n => hne h.2)]; rfl
    · subst i; subst j
      rw [stabHyperbolic_succ_n]
      unfold symForm seifertRowStab
      rw [ite_eq_right (fun h : n + 1 < n ∧ n < n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n < n => hne h.1),
        ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (fun h : n < n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n = n ∧ n + 1 < n => hlt h.2),
        ite_eq_right (fun h : n = n + 1 ∧ n + 1 = n => hne h.2), Int.add_zero]
    · subst i; subst j
      rw [stabHyperbolic_succ_succ]
      unfold symForm seifertRowStab
      rw [ite_eq_right (fun h : n + 1 < n ∧ n + 1 < n => hlt h.1),
        ite_eq_right (fun h : n + 1 = n ∧ n + 1 < n => hne h.1),
        ite_eq_right (fun h : n + 1 = n + 1 ∧ n + 1 = n => hne h.2)]; rfl
  rw [matSig_congr_mat (n + 2) _ _ (symForm_sym (n + 2) _) heq]
  exact sig_stabHyperbolic n (symForm V) u 0 s (symForm_sym n V) hs

theorem symForm_cong (n : Nat) (P V : Mat) (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
    symForm (cong n P V) i j = cong n P (symForm V) i j := by
  unfold symForm
  rw [cong_entry n V P i j hi hj, cong_entry n V P j i hj hi,
    cong_entry n (fun a b => V a b + V b a) P i j hi hj]
  unfold bil mv
  have hsym_bil : sumTo n (fun a => P j a * sumTo n (fun b => V a b * P i b)) =
      sumTo n (fun a => P i a * sumTo n (fun b => V b a * P j b)) := by
    rw [sum_swap n n (fun a => P j a) V (fun b => P i b)]
    exact sumTo_congr _ _ n (fun a _ => by
      rw [Int.mul_comm]
      exact congrArg (P i a * ·) (sumTo_congr _ _ n (fun b _ => Int.mul_comm _ _)))
  rw [hsym_bil, ← sumTo_add]
  exact sumTo_congr _ _ n (fun a _ => by
    rw [← Int.mul_add, ← sumTo_add]
    exact congrArg (P i a * ·) (sumTo_congr _ _ n (fun b _ => (Int.add_mul _ _ _).symm)))

/-- Full Murasugi S-equivalence relation on Seifert matrices `(n, V)`. -/
inductive SEquiv : (Nat × Mat) → (Nat × Mat) → Prop
  | refl (n : Nat) (V : Mat) : SEquiv (n, V) (n, V)
  | symm {s1 s2 : Nat × Mat} : SEquiv s1 s2 → SEquiv s2 s1
  | trans {s1 s2 s3 : Nat × Mat} : SEquiv s1 s2 → SEquiv s2 s3 → SEquiv s1 s3
  | unimod (n : Nat) (V P Q : Mat) : Unimodular n P Q → SEquiv (n, V) (n, cong n P V)
  | colStab (n : Nat) (V : Mat) (u : Vec) (s : Int) : s ≠ 0 → SEquiv (n, V) (n + 2, seifertColStab n V u s)
  | rowStab (n : Nat) (V : Mat) (u : Vec) (s : Int) : s ≠ 0 → SEquiv (n, V) (n + 2, seifertRowStab n V u s)

/-- **Theorem 3b (Full Murasugi S-Equivalence Signature Invariance for all `n`)**. -/
theorem sig_invariant_of_SEquiv {s1 s2 : Nat × Mat} (h : SEquiv s1 s2) :
    matSig s1.1 (symForm s1.2) = matSig s2.1 (symForm s2.2) := by
  induction h with
  | refl _ _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | unimod n V P Q hU =>
    rw [matSig_congr_mat n (symForm (cong n P V)) (cong n P (symForm V))
        (symForm_sym n _) (symForm_cong n P V),
      sig_cong_unimodular n (symForm V) P Q (symForm_sym n V) hU]
  | colStab n V u s hs => exact (sig_seifert_col_stab n V u s hs).symm
  | rowStab n V u s hs => exact (sig_seifert_row_stab n V u s hs).symm

/-! ## Section 7: Theorem 4 — Rank-1, Rank-2, Subspace Interlacing & Murasugi Crossing-Change Bounds -/

/-- General codimension-`k` inertia interlacing via pure-integer Gaussian elimination. -/
theorem negIndex_codim_le (n k : Nat) (M1 M2 W : Mat)
    (h1 : Sym n M1) (h2 : Sym n M2)
    (hagree : ∀ x : Vec, (∀ j, j < k → dot n x (W j) = 0) → quad n M1 x = quad n M2 x) :
    matNegIndex n M1 ≤ matNegIndex n M2 + k := by
  have hsp1 := lagrangeDiag_spec n M1 h1
  have hsp2 := lagrangeDiag_spec n M2 h2
  let P1 := (lagrangeDiag n M1).1
  let P2 := (lagrangeDiag n M2).1
  let d1 := matDiag n M1
  let d2 := matDiag n M2
  have hP2ind : RowIndep n P2 := quasiInv_rowIndep n _ _ _ hsp2.1
  let augV : Mat := fun i r =>
    if i < n then
      if r < n then P1 i r else dot n (P1 i) (W (r - n))
    else
      if r < n then P2 (i - n) r else 0
  by_cases hlt : ((n + k : Nat) : Int) < cntTo n (negB d1) + cntTo n (nnB d2)
  · rw [← cnt_cat] at hlt
    obtain ⟨e, hsupp, ⟨i0, hi0, he0⟩, hc⟩ :=
      integer_dependency_exists (n + k) (n + n) augV (catB n (negB d1) (nnB d2)) hlt
    have hcomb_lt : ∀ r, r < n → comb (n + n) e augV r = comb n e P1 r + comb n (fun i => e (n + i)) P2 r := by
      intro r hr
      unfold comb
      rw [sumTo_split _ n n]
      have ha : sumTo n (fun i => e i * augV i r) = sumTo n (fun i => e i * P1 i r) :=
        sumTo_congr _ _ n (fun i hi => by dsimp only [augV]; rw [ite_eq_left hi, ite_eq_left hr])
      have hb : sumTo n (fun i => e (n + i) * augV (n + i) r) = sumTo n (fun i => e (n + i) * P2 i r) :=
        sumTo_congr _ _ n (fun i _ => by
          dsimp only [augV]
          rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), ite_eq_left hr, Nat.add_sub_cancel_left])
      rw [ha, hb]
    have hrel : ∀ r, r < n → comb n e P1 r = comb n (fun i => -e (n + i)) P2 r := by
      intro r hr
      have h0 := hc r (Nat.lt_of_lt_of_le hr (Nat.le_add_right n k))
      rw [hcomb_lt r hr] at h0
      rw [comb_neg]
      omega
    have horth : ∀ j, j < k → dot n (comb n e P1) (W j) = 0 := by
      intro j hj
      have h0 := hc (n + j) (Nat.add_lt_add_left hj n)
      unfold comb at h0
      rw [sumTo_split _ n n] at h0
      have ha : sumTo n (fun i => e i * augV i (n + j)) = sumTo n (fun i => e i * dot n (P1 i) (W j)) :=
        sumTo_congr _ _ n (fun i hi => by
          dsimp only [augV]
          rw [ite_eq_left hi, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n j)), Nat.add_sub_cancel_left])
      have hb : sumTo n (fun i => e (n + i) * augV (n + i) (n + j)) = 0 := by
        rw [sumTo_congr _ (fun _ => 0) n (fun i _ => by
          dsimp only [augV]
          rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)),
            ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n j)), Int.mul_zero]), sumTo_zero]
      rw [ha, hb, Int.add_zero] at h0
      show sumTo n (fun r => sumTo n (fun i => e i * P1 i r) * W j r) = 0
      rw [← sum_swap n n e P1 (W j)]
      exact h0
    have hs1 : Supp n (negB d1) e := fun i hi hs =>
      hsupp i (Nat.lt_of_lt_of_le hi (Nat.le_add_right n n)) (by unfold catB; rw [ite_eq_left hi]; exact hs)
    have hs2 : Supp n (nnB d2) (fun i => -e (n + i)) := by
      intro i hi hs
      have h0 : e (n + i) = 0 := hsupp (n + i) (Nat.add_lt_add_left hi n) (by
        unfold catB
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]
        exact hs)
      show -e (n + i) = 0; rw [h0]; rfl
    rcases zero_or_witness e n with hz | hw
    · have hge : n ≤ i0 := by
        rcases Nat.lt_or_ge i0 n with hlt' | hge'
        · exact absurd (hz i0 hlt') he0
        · exact hge'
      have hd : ∃ i, i < n ∧ (fun i => e (n + i)) i ≠ 0 :=
        ⟨i0 - n, Nat.sub_lt_left_of_lt_add hge hi0,
          by show e (n + (i0 - n)) ≠ 0; rw [Nat.add_sub_of_le hge]; exact he0⟩
      obtain ⟨r, hr, hne⟩ := hP2ind _ hd
      have h0 := hc r (Nat.lt_of_lt_of_le hr (Nat.le_add_right n k))
      rw [hcomb_lt r hr, comb_zero_coeffs n e P1 hz r, Int.zero_add] at h0
      exact absurd h0 hne
    · have q1 := diag_negative_on_negB n M1 P1 d1 hsp1.2 e hs1 hw
      have q2 := diag_nonneg_on_nnB n M2 P2 d2 hsp2.2 _ hs2
      rw [hagree (comb n e P1) horth, quad_congr_vec n M2 _ _ hrel] at q1
      exact absurd (Int.lt_of_le_of_lt q2 q1) (Int.lt_irrefl 0)
  · have hle : cntTo n (negB d1) + cntTo n (nnB d2) ≤ ((n + k : Nat) : Int) := Int.not_lt.mp hlt
    have hsum := neg_count_plus_nonneg_count n d2
    unfold matNegIndex negCount
    change cntTo n (negB d1) ≤ cntTo n (negB d2) + (k : Int)
    omega

theorem posIndex_codim_le (n k : Nat) (M1 M2 W : Mat)
    (h1 : Sym n M1) (h2 : Sym n M2)
    (hagree : ∀ x : Vec, (∀ j, j < k → dot n x (W j) = 0) → quad n M1 x = quad n M2 x) :
    matPosIndex n M1 ≤ matPosIndex n M2 + k := by
  have hneg := negIndex_codim_le n k (negM M1) (negM M2) W (negM_sym n M1 h1) (negM_sym n M2 h2)
    (fun x hx => by rw [quad_negM, quad_negM, hagree x hx])
  have hp1 : matNegIndex n (negM M1) = matPosIndex n M1 := by
    have hsp := lagrangeDiag_spec n M1 h1
    rw [matNegIndex_eq_of_diagForm n (negM M1) _ _ (negM_sym n M1 h1)
      (quasiInv_rowIndep n _ _ _ hsp.1) (diagForm_negM n M1 _ _ hsp.2), ← posCount_eq_negCount_neg]
    rfl
  have hp2 : matNegIndex n (negM M2) = matPosIndex n M2 := by
    have hsp := lagrangeDiag_spec n M2 h2
    rw [matNegIndex_eq_of_diagForm n (negM M2) _ _ (negM_sym n M2 h2)
      (quasiInv_rowIndep n _ _ _ hsp.1) (diagForm_negM n M2 _ _ hsp.2), ← posCount_eq_negCount_neg]
    rfl
  rw [hp1, hp2] at hneg
  exact hneg

theorem sig_codim_bound (n k : Nat) (M1 M2 W : Mat)
    (h1 : Sym n M1) (h2 : Sym n M2)
    (hagree : ∀ x : Vec, (∀ j, j < k → dot n x (W j) = 0) → quad n M1 x = quad n M2 x) :
    Int.natAbs (matSig n M1 - matSig n M2) ≤ 2 * k := by
  have hagree' : ∀ x : Vec, (∀ j, j < k → dot n x (W j) = 0) → quad n M2 x = quad n M1 x :=
    fun x hx => (hagree x hx).symm
  have hn1 := negIndex_codim_le n k M1 M2 W h1 h2 hagree
  have hn2 := negIndex_codim_le n k M2 M1 W h2 h1 hagree'
  have hp1 := posIndex_codim_le n k M1 M2 W h1 h2 hagree
  have hp2 := posIndex_codim_le n k M2 M1 W h2 h1 hagree'
  unfold matSig sigOf
  change Int.natAbs ((matPosIndex n M1 - matNegIndex n M1) - (matPosIndex n M2 - matNegIndex n M2)) ≤ 2 * k
  omega

/-- Monotonicity of Sylvester inertia under quadratic-form inequality `M1 ≤ M2`. -/
theorem quad_le_negIndex (n : Nat) (M1 M2 : Mat) (h1 : Sym n M1) (h2 : Sym n M2)
    (hle : ∀ x : Vec, quad n M1 x ≤ quad n M2 x) :
    matNegIndex n M2 ≤ matNegIndex n M1 := by
  have hsp1 := lagrangeDiag_spec n M1 h1
  have hsp2 := lagrangeDiag_spec n M2 h2
  have hb := inertia_exchange_bound n n n M1 (lagrangeDiag n M2).1 (lagrangeDiag n M1).1
    (negB (matDiag n M2)) (nnB (matDiag n M1))
    (fun c hs hnz => Int.lt_of_le_of_lt (hle _) (diag_negative_on_negB n M2 _ _ hsp2.2 c hs hnz))
    (diag_nonneg_on_nnB n M1 _ _ hsp1.2)
    (quasiInv_rowIndep n _ _ _ hsp1.1)
  have hsum := neg_count_plus_nonneg_count n (matDiag n M1)
  unfold matNegIndex negCount
  omega

theorem quad_le_posIndex (n : Nat) (M1 M2 : Mat) (h1 : Sym n M1) (h2 : Sym n M2)
    (hle : ∀ x : Vec, quad n M1 x ≤ quad n M2 x) :
    matPosIndex n M1 ≤ matPosIndex n M2 := by
  have hneg := quad_le_negIndex n (negM M2) (negM M1) (negM_sym n M2 h2) (negM_sym n M1 h1)
    (fun x => by rw [quad_negM, quad_negM]; have := hle x; omega)
  have hp1 : matNegIndex n (negM M1) = matPosIndex n M1 := by
    have hsp := lagrangeDiag_spec n M1 h1
    rw [matNegIndex_eq_of_diagForm n (negM M1) _ _ (negM_sym n M1 h1)
      (quasiInv_rowIndep n _ _ _ hsp.1) (diagForm_negM n M1 _ _ hsp.2), ← posCount_eq_negCount_neg]
    rfl
  have hp2 : matNegIndex n (negM M2) = matPosIndex n M2 := by
    have hsp := lagrangeDiag_spec n M2 h2
    rw [matNegIndex_eq_of_diagForm n (negM M2) _ _ (negM_sym n M2 h2)
      (quasiInv_rowIndep n _ _ _ hsp.1) (diagForm_negM n M2 _ _ hsp.2), ← posCount_eq_negCount_neg]
    rfl
  rw [hp1, hp2] at hneg
  exact hneg

def rank1Mat (α : Int) (u : Vec) : Mat := fun i j => α * (u i * u j)

theorem rank1Mat_sym (n : Nat) (α : Int) (u : Vec) : Sym n (rank1Mat α u) := by
  intro i _ j _; unfold rank1Mat; rw [Int.mul_comm (u i) (u j)]

theorem quad_rank1Mat (n : Nat) (α : Int) (u x : Vec) :
    quad n (rank1Mat α u) x = α * (dot n x u * dot n x u) := by
  unfold quad bil mv rank1Mat dot
  have hstep : ∀ i, i < n →
      x i * sumTo n (fun j => α * (u i * u j) * x j) = α * (x i * u i * sumTo n (fun j => x j * u j)) := by
    intro i _
    rw [sumTo_congr _ (fun j => α * u i * (x j * u j)) n (fun j _ => by
          rw [← Int.mul_assoc α (u i) (u j), Int.mul_assoc (α * u i) (u j) (x j), Int.mul_comm (u j) (x j)]),
      sumTo_mul_left, ← Int.mul_assoc (x i) (α * u i), Int.mul_left_comm (x i) α (u i),
      Int.mul_assoc α (x i * u i)]
  rw [sumTo_congr _ _ n hstep, sumTo_mul_left, sumTo_mul_right]

/-- **Theorem 4a (Positive Semidefinite Rank-1 Perturbation — Exact Sharp Bounds)**. -/
theorem sig_rank1_perturb_nonneg (n : Nat) (M1 M2 : Mat) (α : Int) (u : Vec)
    (h1 : Sym n M1) (hα : 0 ≤ α)
    (hdiff : ∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) :
    0 ≤ matSig n M2 - matSig n M1 ∧ matSig n M2 - matSig n M1 ≤ 2 := by
  have h2 : Sym n M2 := fun i hi j hj => by
    rw [hdiff i hi j hj, hdiff j hj i hi, h1 i hi j hj, Int.mul_comm (u i) (u j)]
  have hq : ∀ x : Vec, quad n M2 x = quad n M1 x + α * (dot n x u * dot n x u) := fun x => by
    rw [quad_congr_mat n M2 (fun i j => M1 i j + rank1Mat α u i j) hdiff,
      quad_add_mat, quad_rank1Mat]
  have hle : ∀ x : Vec, quad n M1 x ≤ quad n M2 x := fun x => by
    rw [hq x]; have := Int.mul_nonneg hα (sq_nonneg (dot n x u)); omega
  have hagree : ∀ x : Vec, (∀ j, j < 1 → dot n x ((fun _ => u) j) = 0) → quad n M1 x = quad n M2 x := by
    intro x hx
    have h0 := hx 0 Nat.zero_lt_one
    rw [hq x, h0, Int.mul_zero, Int.mul_zero, Int.add_zero]
  have hp_lo := quad_le_posIndex n M1 M2 h1 h2 hle
  have hp_hi := posIndex_codim_le n 1 M2 M1 (fun _ => u) h2 h1 (fun x hx => (hagree x hx).symm)
  have hn_hi := quad_le_negIndex n M1 M2 h1 h2 hle
  have hn_lo := negIndex_codim_le n 1 M1 M2 (fun _ => u) h1 h2 hagree
  unfold matSig sigOf
  change 0 ≤ (matPosIndex n M2 - matNegIndex n M2) - (matPosIndex n M1 - matNegIndex n M1) ∧
    (matPosIndex n M2 - matNegIndex n M2) - (matPosIndex n M1 - matNegIndex n M1) ≤ 2
  exact ⟨by omega, by omega⟩

/-- **Theorem 4b (Negative Semidefinite Rank-1 Perturbation — Exact Sharp Bounds)**. -/
theorem sig_rank1_perturb_nonpos (n : Nat) (M1 M2 : Mat) (α : Int) (u : Vec)
    (h1 : Sym n M1) (hα : α ≤ 0)
    (hdiff : ∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) :
    -2 ≤ matSig n M2 - matSig n M1 ∧ matSig n M2 - matSig n M1 ≤ 0 := by
  have h2 : Sym n M2 := fun i hi j hj => by
    rw [hdiff i hi j hj, hdiff j hj i hi, h1 i hi j hj, Int.mul_comm (u i) (u j)]
  have hrev : ∀ i, i < n → ∀ j, j < n → M1 i j = M2 i j + (-α) * (u i * u j) := by
    intro i hi j hj
    rw [hdiff i hi j hj, Int.neg_mul]; omega
  have h := sig_rank1_perturb_nonneg n M2 M1 (-α) u h2 (by omega) hrev
  exact ⟨by omega, by omega⟩

/-- **Theorem 4c (General Rank-1 Perturbation Bound for all `n` and any `α ∈ ℤ`)**: `|σ(M1) - σ(M2)| ≤ 2`. -/
theorem sig_rank1_perturb (n : Nat) (M1 M2 : Mat) (α : Int) (u : Vec)
    (h1 : Sym n M1)
    (hdiff : ∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) :
    Int.natAbs (matSig n M1 - matSig n M2) ≤ 2 := by
  rcases Int.le_total 0 α with hα | hα
  · have h := sig_rank1_perturb_nonneg n M1 M2 α u h1 hα hdiff; omega
  · have h := sig_rank1_perturb_nonpos n M1 M2 α u h1 hα hdiff; omega

/-- **Theorem 4d (Indefinite Rank-2 Perturbation Bound for all `n`)**:
    `M2 = M1 + α u uᵀ - β w wᵀ` (`α ≥ 0, β ≥ 0`) satisfies `|σ(M1) - σ(M2)| ≤ 2`. -/
theorem sig_rank2_indef_perturb (n : Nat) (M1 M2 : Mat) (α β : Int) (u w : Vec)
    (h1 : Sym n M1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hdiff : ∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j) - β * (w i * w j)) :
    Int.natAbs (matSig n M1 - matSig n M2) ≤ 2 := by
  let Mmid : Mat := fun i j => M1 i j + α * (u i * u j)
  have hmid : Sym n Mmid := fun i hi j hj => by
    dsimp only [Mmid]; rw [h1 i hi j hj, Int.mul_comm (u i) (u j)]
  have hb1 := sig_rank1_perturb_nonneg n M1 Mmid α u h1 hα (fun _ _ _ _ => rfl)
  have hb2 := sig_rank1_perturb_nonpos n Mmid M2 (-β) w hmid (by omega) (fun i hi j hj => by
    dsimp only [Mmid]; rw [hdiff i hi j hj, Int.neg_mul]; omega)
  omega

/-- **Theorem 4e (Hyperbolic Rank-2 Perturbation Bound for all `n`)**:
    `M2 = M1 + c (u wᵀ + w uᵀ)` (for any `c ∈ ℤ`) satisfies `|σ(M1) - σ(M2)| ≤ 2`. -/
theorem sig_rank2_hyperbolic_perturb (n : Nat) (M1 M2 : Mat) (c : Int) (u w : Vec)
    (h1 : Sym n M1)
    (hdiff : ∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + c * (u i * w j + w i * u j)) :
    Int.natAbs (matSig n M1 - matSig n M2) ≤ 2 := by
  have h2 : Sym n M2 := fun i hi j hj => by
    rw [hdiff i hi j hj, hdiff j hj i hi, h1 i hi j hj,
      Int.mul_comm (u i) (w j), Int.mul_comm (w i) (u j), Int.add_comm (w j * u i)]
  have hpol : ∀ i j, 2 * (u i * w j + w i * u j) =
      (u i + w i) * (u j + w j) - (u i - w i) * (u j - w j) := by
    intro i j
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    omega
  rw [← matSig_scaleM_pos n 2 (by decide) M1 h1, ← matSig_scaleM_pos n 2 (by decide) M2 h2]
  rcases Int.le_total 0 c with hc | hc
  · exact sig_rank2_indef_perturb n (scaleM 2 M1) (scaleM 2 M2) c c
      (fun i => u i + w i) (fun i => u i - w i) (scaleM_sym n 2 M1 h1) hc hc (fun i hi j hj => by
        unfold scaleM
        rw [hdiff i hi j hj, Int.mul_add, Int.mul_left_comm 2 c, hpol i j, Int.mul_sub]
        omega)
  · exact sig_rank2_indef_perturb n (scaleM 2 M1) (scaleM 2 M2) (-c) (-c)
      (fun i => u i - w i) (fun i => u i + w i) (scaleM_sym n 2 M1 h1) (by omega) (by omega)
      (fun i hi j hj => by
        unfold scaleM
        rw [hdiff i hi j hj, Int.mul_add, Int.mul_left_comm 2 c, hpol i j, Int.mul_sub,
          Int.neg_mul, Int.neg_mul]
        omega)

/-- **Theorem 4f (Cauchy 1-Bordering Interlacing for all `n`)**:
    bordering an `n × n` symmetric matrix by 1 row and 1 column changes `matSig` by at most `1`. -/
theorem sig_border1 (n : Nat) (M M' : Mat) (hM : Sym n M) (hM' : Sym (n + 1) M')
    (hsub : ∀ i, i < n → ∀ j, j < n → M' i j = M i j) :
    (matPosIndex n M ≤ matPosIndex (n + 1) M' ∧ matPosIndex (n + 1) M' ≤ matPosIndex n M + 1) ∧
    (matNegIndex n M ≤ matNegIndex (n + 1) M' ∧ matNegIndex (n + 1) M' ≤ matNegIndex n M + 1) ∧
    Int.natAbs (matSig (n + 1) M' - matSig n M) ≤ 1 := by
  have hneg_lo : ∀ (A A' : Mat), Sym n A → Sym (n + 1) A' →
      (∀ i, i < n → ∀ j, j < n → A' i j = A i j) → matNegIndex n A ≤ matNegIndex (n + 1) A' := by
    intro A A' hA hA' hsubA
    have hsp := lagrangeDiag_spec n A hA
    have hsp' := lagrangeDiag_spec (n + 1) A' hA'
    let padP : Mat := fun i r => if r < n then (lagrangeDiag n A).1 i r else 0
    have hpad_lt : ∀ c r, r < n → comb n c padP r = comb n c (lagrangeDiag n A).1 r := fun c r hr =>
      sumTo_congr _ _ n (fun i _ => by dsimp only [padP]; rw [ite_eq_left hr])
    have hpad_last : ∀ c, comb n c padP n = 0 := fun c => by
      unfold comb
      rw [sumTo_congr _ (fun _ => 0) n (fun i _ => by
        dsimp only [padP]; rw [ite_eq_right (Nat.lt_irrefl n), Int.mul_zero]), sumTo_zero]
    have hq_pad : ∀ c, quad (n + 1) A' (comb n c padP) = quad n A (comb n c (lagrangeDiag n A).1) := by
      intro c
      rw [quad_succ_sym n A' hA', hpad_last c]
      simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]
      rw [quad_congr_mat n A' A hsubA, quad_congr_vec n A _ _ (hpad_lt c)]
    have hb := inertia_exchange_bound (n + 1) n (n + 1) A' padP (lagrangeDiag (n + 1) A').1
      (negB (matDiag n A)) (nnB (matDiag (n + 1) A'))
      (fun c hs hnz => by rw [hq_pad c]; exact diag_negative_on_negB n A _ _ hsp.2 c hs hnz)
      (diag_nonneg_on_nnB (n + 1) A' _ _ hsp'.2)
      (quasiInv_rowIndep (n + 1) _ _ _ hsp'.1)
    have hsum := neg_count_plus_nonneg_count (n + 1) (matDiag (n + 1) A')
    unfold matNegIndex negCount
    omega
  have hn_lo : matNegIndex n M ≤ matNegIndex (n + 1) M' := hneg_lo M M' hM hM' hsub
  have hp_lo : matPosIndex n M ≤ matPosIndex (n + 1) M' := by
    have h := hneg_lo (negM M) (negM M') (negM_sym n M hM) (negM_sym (n + 1) M' hM')
      (fun i hi j hj => by unfold negM; rw [hsub i hi j hj])
    have hp1 : matNegIndex n (negM M) = matPosIndex n M := by
      have hsp := lagrangeDiag_spec n M hM
      rw [matNegIndex_eq_of_diagForm n (negM M) _ _ (negM_sym n M hM)
        (quasiInv_rowIndep n _ _ _ hsp.1) (diagForm_negM n M _ _ hsp.2), ← posCount_eq_negCount_neg]
      rfl
    have hp2 : matNegIndex (n + 1) (negM M') = matPosIndex (n + 1) M' := by
      have hsp := lagrangeDiag_spec (n + 1) M' hM'
      rw [matNegIndex_eq_of_diagForm (n + 1) (negM M') _ _ (negM_sym (n + 1) M' hM')
        (quasiInv_rowIndep (n + 1) _ _ _ hsp.1) (diagForm_negM (n + 1) M' _ _ hsp.2),
        ← posCount_eq_negCount_neg]
      rfl
    rw [hp1, hp2] at h; exact h
  let M0 : Mat := blockDiag n M (fun _ _ => 0)
  have h0sym : Sym 1 (fun _ _ => 0) := fun _ _ _ _ => rfl
  have hM0sym : Sym (n + 1) M0 := blockDiag_sym n 1 M (fun _ _ => 0) hM h0sym
  have h0_pos : matPosIndex 1 (fun _ _ => 0) = 0 := by decide
  have h0_neg : matNegIndex 1 (fun _ _ => 0) = 0 := by decide
  have hM0_pos : matPosIndex (n + 1) M0 = matPosIndex n M := by
    dsimp only [M0]; rw [posIndex_blockDiag n 1 M _ hM h0sym, h0_pos, Int.add_zero]
  have hM0_neg : matNegIndex (n + 1) M0 = matNegIndex n M := by
    dsimp only [M0]; rw [negIndex_blockDiag n 1 M _ hM h0sym, h0_neg, Int.add_zero]
  have hagree : ∀ x : Vec, (∀ j, j < 1 → dot (n + 1) x ((fun _ => delta n) j) = 0) →
      quad (n + 1) M' x = quad (n + 1) M0 x := by
    intro x hx
    have hxn : x n = 0 := by
      have h0 := hx 0 Nat.zero_lt_one
      unfold dot at h0
      rw [sumTo_congr _ (fun i => delta n i * x i) (n + 1) (fun i _ => Int.mul_comm _ _),
        sumTo_delta x n (n + 1) (Nat.lt_succ_self n)] at h0
      exact h0
    rw [quad_succ_sym n M' hM', quad_succ_sym n M0 hM0sym, hxn]
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]
    exact quad_congr_mat n M' M0 (fun i hi j hj => by
      dsimp only [M0]; unfold blockDiag; rw [ite_eq_left ⟨hi, hj⟩, hsub i hi j hj]) x
  have hn_hi := negIndex_codim_le (n + 1) 1 M' M0 (fun _ => delta n) hM' hM0sym hagree
  have hp_hi := posIndex_codim_le (n + 1) 1 M' M0 (fun _ => delta n) hM' hM0sym hagree
  rw [hM0_neg] at hn_hi
  rw [hM0_pos] at hp_hi
  refine ⟨⟨hp_lo, hp_hi⟩, ⟨hn_lo, hn_hi⟩, ?_⟩
  unfold matSig sigOf
  change Int.natAbs ((matPosIndex (n + 1) M' - matNegIndex (n + 1) M') -
    (matPosIndex n M - matNegIndex n M)) ≤ 1
  omega

/-- **Theorem 4g (Murasugi Common-Submatrix Crossing-Change Bound for all `n`)**:
    two `(n + 1) × (n + 1)` symmetric matrices sharing an `n × n` principal submatrix satisfy `|Δσ| ≤ 2`. -/
theorem sig_murasugi_crossing_change (n : Nat) (M0 Mplus Mminus : Mat)
    (h0 : Sym n M0) (hp : Sym (n + 1) Mplus) (hm : Sym (n + 1) Mminus)
    (hsubP : ∀ i, i < n → ∀ j, j < n → Mplus i j = M0 i j)
    (hsubM : ∀ i, i < n → ∀ j, j < n → Mminus i j = M0 i j) :
    Int.natAbs (matSig (n + 1) Mplus - matSig (n + 1) Mminus) ≤ 2 := by
  have b1 := (sig_border1 n M0 Mplus h0 hp hsubP).2.2
  have b2 := (sig_border1 n M0 Mminus h0 hm hsubM).2.2
  omega

/-- **Theorem 4h (2-Bordering / 1-Handle Surgery Bound for all `n`)**:
    bordering an `n × n` symmetric matrix by 2 rows and 2 columns changes `matSig` by at most `2`. -/
theorem sig_border2 (n : Nat) (M M'' : Mat) (hM : Sym n M) (hM'' : Sym (n + 2) M'')
    (hsub : ∀ i, i < n → ∀ j, j < n → M'' i j = M i j) :
    Int.natAbs (matSig (n + 2) M'' - matSig n M) ≤ 2 := by
  have hmid : Sym (n + 1) M'' := fun i hi j hj =>
    hM'' i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
  have b1 := (sig_border1 n M M'' hM hmid hsub).2.2
  have b2 : Int.natAbs (matSig (n + 2) M'' - matSig (n + 1) M'') ≤ 1 :=
    (sig_border1 (n + 1) M'' M'' hmid hM'' (fun _ _ _ _ => rfl)).2.2
  omega

/-- **Theorem 4i (Single Row/Column Replacement Bound for all `n`)**:
    changing any single row `p` and column `p` of an `n × n` symmetric matrix changes `matSig` by at most `2`. -/
theorem sig_rowCol_replace (n p : Nat) (hp : p < n) (M1 M2 : Mat)
    (h1 : Sym n M1) (h2 : Sym n M2)
    (hagree : ∀ i, i < n → ∀ j, j < n → i ≠ p → j ≠ p → M1 i j = M2 i j) :
    Int.natAbs (matSig n M1 - matSig n M2) ≤ 2 := by
  cases n with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ m =>
    by_cases hpm : p = m
    · subst p
      have h0 : Sym m M1 := fun i hi j hj => h1 i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
      exact sig_murasugi_crossing_change m M1 M1 M2 h0 h1 h2
        (fun _ _ _ _ => rfl)
        (fun i hi j hj => (hagree i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
          (Nat.ne_of_lt hi) (Nat.ne_of_lt hj)).symm)
    · have hplt : p < m := by omega
      have hR := swapMat_quasiInv p m hplt
      rw [← sig_cong_quasiInv (m + 1) M1 (swapMat p m) (swapMat p m) 1 h1 hR,
        ← sig_cong_quasiInv (m + 1) M2 (swapMat p m) (swapMat p m) 1 h2 hR]
      have h1' := cong_sym (m + 1) (swapMat p m) M1 h1
      have h2' := cong_sym (m + 1) (swapMat p m) M2 h2
      have h0' : Sym m (cong (m + 1) (swapMat p m) M1) := fun i hi j hj =>
        h1' i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
      have hsub : ∀ i, i < m → ∀ j, j < m →
          cong (m + 1) (swapMat p m) M2 i j = cong (m + 1) (swapMat p m) M1 i j := by
        intro i hi j hj
        have hent : ∀ (A : Mat), cong (m + 1) (swapMat p m) A i j = A (swapIdx p m i) (swapIdx p m j) := by
          intro A
          rw [cong_entry (m + 1) A (swapMat p m) i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)]
          have hrow : ∀ r k, k < m + 1 → swapMat p m r k = delta (swapIdx p m r) k := by
            intro r k _
            unfold swapMat delta
            by_cases e : swapIdx p m r = k
            · rw [ite_eq_left e.symm, ite_eq_left e]
            · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
          rw [bil_congr_vec (m + 1) A _ (delta (swapIdx p m i)) _ (delta (swapIdx p m j))
              (hrow i) (hrow j),
            bil_delta (m + 1) A _ _ (swapIdx_lt p m i hplt (Nat.lt_succ_of_lt hi))
              (swapIdx_lt p m j hplt (Nat.lt_succ_of_lt hj))]
        rw [hent M2, hent M1]
        have hti : swapIdx p m i ≠ p := by
          unfold swapIdx
          by_cases e1 : i = p
          · rw [ite_eq_left e1]; exact Nat.ne_of_gt hplt
          · rw [ite_eq_right e1, ite_eq_right (Nat.ne_of_lt hi)]; exact e1
        have htj : swapIdx p m j ≠ p := by
          unfold swapIdx
          by_cases e1 : j = p
          · rw [ite_eq_left e1]; exact Nat.ne_of_gt hplt
          · rw [ite_eq_right e1, ite_eq_right (Nat.ne_of_lt hj)]; exact e1
        exact (hagree _ (swapIdx_lt p m i hplt (Nat.lt_succ_of_lt hi))
          _ (swapIdx_lt p m j hplt (Nat.lt_succ_of_lt hj)) hti htj).symm
      exact sig_murasugi_crossing_change m (cong (m + 1) (swapMat p m) M1)
        (cong (m + 1) (swapMat p m) M1) (cong (m + 1) (swapMat p m) M2)
        h0' h1' h2' (fun _ _ _ _ => rfl) hsub

/-! ## Section 8: Theorem 5 — Direct Plug-In to `7_1` (`M71 = -Cartan(A₆)`) and Unknotting Bound `≥ 3` -/

def V71_list : List (List Int) :=
  [[-1, 1, 0, 0, 0, 0],
   [0, -1, 1, 0, 0, 0],
   [0, 0, -1, 1, 0, 0],
   [0, 0, 0, -1, 1, 0],
   [0, 0, 0, 0, -1, 1],
   [0, 0, 0, 0, 0, -1]]

/-- `M(7_1) = V(7_1) + V(7_1)ᵀ = -Cartan(A₆)`. -/
def M71_list : List (List Int) :=
  [[-2, 1, 0, 0, 0, 0],
   [1, -2, 1, 0, 0, 0],
   [0, 1, -2, 1, 0, 0],
   [0, 0, 1, -2, 1, 0],
   [0, 0, 0, 1, -2, 1],
   [0, 0, 0, 0, 1, -2]]

/-- Mirror knot `M(7_1̄) = +Cartan(A₆)`. -/
def Mbar71_list : List (List Int) :=
  [[2, -1, 0, 0, 0, 0],
   [-1, 2, -1, 0, 0, 0],
   [0, -1, 2, -1, 0, 0],
   [0, 0, -1, 2, -1, 0],
   [0, 0, 0, -1, 2, -1],
   [0, 0, 0, 0, -1, 2]]

def V71 : Mat := mk V71_list
def M71 : Mat := mk M71_list
def Mbar71 : Mat := mk Mbar71_list

private def P71 : Mat := mk
  [[1, 0, 0, 0, 0, 0],
   [1, 2, 0, 0, 0, 0],
   [1, 2, 3, 0, 0, 0],
   [1, 2, 3, 4, 0, 0],
   [1, 2, 3, 4, 5, 0],
   [1, 2, 3, 4, 5, 6]]

private def Q71 : Mat := mk
  [[60, 0, 0, 0, 0, 0],
   [-30, 30, 0, 0, 0, 0],
   [0, -20, 20, 0, 0, 0],
   [0, 0, -15, 15, 0, 0],
   [0, 0, 0, -12, 12, 0],
   [0, 0, 0, 0, -10, 10]]

private def d71 : Vec := fun i => -(((i + 1) * (i + 2) : Nat) : Int)

theorem M71_eq_symForm_V71 : ∀ i, i < 6 → ∀ j, j < 6 → M71 i j = symForm V71 i j := by decide

theorem M71_eq_neg_cartanA6 : ∀ i, i < 6 → ∀ j, j < 6 →
    M71 i j = if i = j then -2 else if i + 1 = j ∨ j + 1 = i then 1 else 0 := by decide

theorem M71_sym : Sym 6 M71 := by unfold Sym; decide
theorem Mbar71_sym : Sym 6 Mbar71 := by unfold Sym; decide

theorem M71_squareSym : SquareSym M71_list := ⟨by decide, M71_sym⟩
theorem Mbar71_squareSym : SquareSym Mbar71_list := ⟨by decide, Mbar71_sym⟩

private theorem P71_Q71_quasiInv : QuasiInv 6 P71 Q71 60 :=
  ⟨by decide, by unfold ScalarId; decide, by unfold ScalarId; decide⟩

private theorem M71_diagonalizes : Diagonalizes 6 M71 P71 d71 := by
  unfold Diagonalizes; decide

theorem matSig_M71 : matSig 6 M71 = -6 := by
  rw [matSig_eq_of_diagForm 6 M71 P71 d71 M71_sym
    (quasiInv_rowIndep 6 P71 Q71 60 P71_Q71_quasiInv)
    (diagForm_of_diagonalizes 6 M71 P71 d71 M71_diagonalizes)]
  decide

/-- **Theorem 5a (`7_1` Signature Evaluation)**: `intSig M71_list = -6`. -/
theorem intSig_M71 : intSig M71_list = -6 := matSig_M71

theorem matSig_Mbar71 : matSig 6 Mbar71 = 6 := by
  have heq : ∀ i, i < 6 → ∀ j, j < 6 → Mbar71 i j = negM M71 i j := by decide
  rw [matSig_congr_mat 6 Mbar71 (negM M71) Mbar71_sym heq, matSig_negM 6 M71 M71_sym, matSig_M71]
  rfl

/-- **Theorem 5b (`7_1̄` Mirror Signature Evaluation)**: `intSig Mbar71_list = 6`. -/
theorem intSig_Mbar71 : intSig Mbar71_list = 6 := matSig_Mbar71

/-- **Theorem 5c (`7_1 # 7_1̄` Direct-Sum Signature Cancellation)**: `intSig (M71 ⊕ Mbar71) = 0`. -/
theorem intSig_M71_connSum_Mbar71 : intSig (listBlockDiag M71_list Mbar71_list) = 0 := by
  rw [intSig_blockDiag M71_list Mbar71_list M71_squareSym Mbar71_squareSym,
    intSig_M71, intSig_Mbar71]
  rfl

/-! ### Algebraic S-Equivalence + Crossing-Change Reachability Lower Bound -/

/-- One signature-preserving algebraic S-equivalence / congruence step on symmetric forms `(n, M)`. -/
inductive AlgEquivStep : (Nat × Mat) → (Nat × Mat) → Prop
  | congrMat (n : Nat) (M1 M2 : Mat) :
      (∀ i, i < n → ∀ j, j < n → M1 i j = M2 i j) → AlgEquivStep (n, M1) (n, M2)
  | congRowIndep (n : Nat) (M P : Mat) :
      RowIndep n P → AlgEquivStep (n, M) (n, cong n P M)
  | congRatGL (n : Nat) (P Q : RatMat) (M1 M2 : Mat) :
      RatGL n P Q → RatCong n P M1 M2 → AlgEquivStep (n, M1) (n, M2)
  | stabHyp (n : Nat) (M : Mat) (v : Vec) (a s : Int) :
      s ≠ 0 → AlgEquivStep (n, M) (n + 2, stabHyperbolic n M v a s)
  | symm {s1 s2 : Nat × Mat} : AlgEquivStep s1 s2 → AlgEquivStep s2 s1

/-- One algebraic crossing-change perturbation (rank-1, indefinite/hyperbolic rank-2,
    Murasugi common-submatrix bordering, 2-bordering, or single row/column replacement). -/
inductive AlgCrossingMove : (Nat × Mat) → (Nat × Mat) → Prop
  | rank1 (n : Nat) (M1 M2 : Mat) (α : Int) (u : Vec) :
      (∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j)) →
      AlgCrossingMove (n, M1) (n, M2)
  | rank2Indef (n : Nat) (M1 M2 : Mat) (α β : Int) (u w : Vec) :
      0 ≤ α → 0 ≤ β →
      (∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + α * (u i * u j) - β * (w i * w j)) →
      AlgCrossingMove (n, M1) (n, M2)
  | rank2Hyp (n : Nat) (M1 M2 : Mat) (c : Int) (u w : Vec) :
      (∀ i, i < n → ∀ j, j < n → M2 i j = M1 i j + c * (u i * w j + w i * u j)) →
      AlgCrossingMove (n, M1) (n, M2)
  | murasugiBorder (n : Nat) (M0 Mplus Mminus : Mat) :
      Sym n M0 →
      (∀ i, i < n → ∀ j, j < n → Mplus i j = M0 i j) →
      (∀ i, i < n → ∀ j, j < n → Mminus i j = M0 i j) →
      AlgCrossingMove (n + 1, Mplus) (n + 1, Mminus)
  | border2 (n : Nat) (M M'' : Mat) :
      (∀ i, i < n → ∀ j, j < n → M'' i j = M i j) →
      AlgCrossingMove (n, M) (n + 2, M'')
  | rowColReplace (n p : Nat) (hp : p < n) (M1 M2 : Mat) :
      (∀ i, i < n → ∀ j, j < n → i ≠ p → j ≠ p → M1 i j = M2 i j) →
      AlgCrossingMove (n, M1) (n, M2)
  | symm {s1 s2 : Nat × Mat} : AlgCrossingMove s1 s2 → AlgCrossingMove s2 s1

theorem algEquivStep_sig {s1 s2 : Nat × Mat} (h : AlgEquivStep s1 s2)
    (h1 : Sym s1.1 s1.2) (h2 : Sym s2.1 s2.2) :
    matSig s1.1 s1.2 = matSig s2.1 s2.2 := by
  induction h with
  | congrMat n M1 M2 heq => exact matSig_congr_mat n M1 M2 h1 heq
  | congRowIndep n M P hP => exact (sig_cong_rowIndep n M P h1 hP).symm
  | congRatGL n P Q M1 M2 hGL hC => exact (sig_cong_ratGL n P Q M1 M2 h1 h2 hGL hC).symm
  | stabHyp n M v a s hs => exact (sig_stabHyperbolic n M v a s h1 hs).symm
  | symm _ ih => exact (ih h2 h1).symm

theorem algCrossingMove_sig {s1 s2 : Nat × Mat} (h : AlgCrossingMove s1 s2)
    (h1 : Sym s1.1 s1.2) (h2 : Sym s2.1 s2.2) :
    Int.natAbs (matSig s1.1 s1.2 - matSig s2.1 s2.2) ≤ 2 := by
  induction h with
  | rank1 n M1 M2 α u hd => exact sig_rank1_perturb n M1 M2 α u h1 hd
  | rank2Indef n M1 M2 α β u w hα hβ hd => exact sig_rank2_indef_perturb n M1 M2 α β u w h1 hα hβ hd
  | rank2Hyp n M1 M2 c u w hd => exact sig_rank2_hyperbolic_perturb n M1 M2 c u w h1 hd
  | murasugiBorder n M0 Mp Mm h0 hsp hsm => exact sig_murasugi_crossing_change n M0 Mp Mm h0 h1 h2 hsp hsm
  | border2 n M M'' hsub =>
    have hb := sig_border2 n M M'' h1 h2 hsub
    dsimp only
    omega
  | rowColReplace n p hp M1 M2 hag => exact sig_rowCol_replace n p hp M1 M2 h1 h2 hag
  | symm _ ih =>
    have hb := ih h2 h1
    omega

/-- Reachability from symmetric form `s1` to `s2` using arbitrarily many S-equivalences
    and exactly `k` algebraic crossing-change moves (every intermediate form symmetric). -/
inductive AlgReach : Nat → (Nat × Mat) → (Nat × Mat) → Prop
  | refl (s : Nat × Mat) : Sym s.1 s.2 → AlgReach 0 s s
  | equiv {k : Nat} {s1 s2 s3 : Nat × Mat} :
      AlgEquivStep s1 s2 → Sym s1.1 s1.2 → Sym s2.1 s2.2 →
      AlgReach k s2 s3 → AlgReach k s1 s3
  | cross {k : Nat} {s1 s2 s3 : Nat × Mat} :
      AlgCrossingMove s1 s2 → Sym s1.1 s1.2 → Sym s2.1 s2.2 →
      AlgReach k s2 s3 → AlgReach (k + 1) s1 s3

/-- **Theorem 5d (General `k`-Step Signature Lower Bound)**:
    any chain of S-equivalences and `k` crossing moves changes `matSig` by at most `2 * k`. -/
theorem algReach_sig_bound {k : Nat} {s1 s2 : Nat × Mat} (h : AlgReach k s1 s2) :
    Int.natAbs (matSig s1.1 s1.2 - matSig s2.1 s2.2) ≤ 2 * k := by
  induction h with
  | refl s _ => simp
  | equiv hstep h1 h2 _ ih =>
    rw [algEquivStep_sig hstep h1 h2]
    exact ih
  | cross hmove h1 h2 _ ih =>
    have hb := algCrossingMove_sig hmove h1 h2
    omega

/-- **Theorem 5e (`7_1` Algebraic Unknotting Obstruction)**:
    no sequence of arbitrarily many S-equivalences and `k ≤ 2` rank-1 / rank-2 / Murasugi
    crossing-change perturbations can transform `M(7_1) = -Cartan(A₆)` into any signature-`0` form. -/
theorem M71_cannot_reach_sig_zero_in_le2 (k : Nat) (hk : k ≤ 2) (n : Nat) (M : Mat)
    (hzero : matSig n M = 0) : ¬ AlgReach k (6, M71) (n, M) := by
  intro hreach
  have hb := algReach_sig_bound hreach
  rw [matSig_M71, hzero] at hb
  omega

/-- **Theorem 5f (`7_1` Minimum Algebraic Crossing-Change Count `≥ 3`)**. -/
theorem M71_min_crossing_moves_ge3 (k : Nat) (n : Nat) (M : Mat)
    (hzero : matSig n M = 0) (hreach : AlgReach k (6, M71) (n, M)) : 3 ≤ k := by
  have hb := algReach_sig_bound hreach
  rw [matSig_M71, hzero] at hb
  omega

/-- **Theorem 5g (`7_1` Cannot Reach the Empty Unknot Matrix in `≤ 2` Moves)**. -/
theorem M71_cannot_reach_empty_in_le2 (k : Nat) (hk : k ≤ 2) :
    ¬ AlgReach k (6, M71) (0, mk []) :=
  M71_cannot_reach_sig_zero_in_le2 k hk 0 (mk []) (matSig_zero _)

/-- **Theorem 5h (`7_1̄` Mirror Minimum Algebraic Crossing-Change Count `≥ 3`)**. -/
theorem Mbar71_min_crossing_moves_ge3 (k : Nat) (n : Nat) (M : Mat)
    (hzero : matSig n M = 0) (hreach : AlgReach k (6, Mbar71) (n, M)) : 3 ≤ k := by
  have hb := algReach_sig_bound hreach
  rw [matSig_Mbar71, hzero] at hb
  omega

end SylvesterSEquiv
