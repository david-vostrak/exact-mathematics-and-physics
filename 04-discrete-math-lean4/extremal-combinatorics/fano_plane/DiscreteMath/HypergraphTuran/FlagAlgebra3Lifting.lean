-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import DiscreteMath.HypergraphTuran.Hypergraph3
import DiscreteMath.HypergraphTuran.FlagAlgebra3Kernel

namespace DiscreteMath.HypergraphTuran

/-!
# Flag-Algebra SOS Evaluation and All-`n` Finite Cauchy–Schwarz Lifting

Proves the universal finite-`n` lifting theorem `flag_sdp_cert_all_n_bound` for any
3-uniform hypergraph `H : Hypergraph3 n` (`n ≥ 6`):

1. Exact rank-1 sum-of-squares blocks `q4FromW` (size-4 types, 64 flags) and
   `q2FromW` (size-2 type, 16 symmetrized flags), plus binary-tree PSD checkers
   `checkMat64Eq` and `checkMat16Eq`.
2. `S_6`-invariant 6-vertex evaluation `evalCert6Raw` and symmetry-reduced fast
   evaluator `evalCert6Fast` with exact equality proof `evalCert6Raw_eq_fast`.
3. All-`n` finite Cauchy–Schwarz lower bounds on type-4 and type-2 flag products
   with explicit `O(n^2)` error constant `120 * (4 * err4W W4 + 24 * err2W W2)`.
-/

/-- Boolean-to-bit (`0`/`1`) conversion for flag-code arithmetic. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- 4-bit type mask of an ordered 4-tuple `(a, b, c, d)` in `H`. -/
def mask4 {n : Nat} (H : Hypergraph3 n) (a b c d : Fin n) : Nat :=
  b2n (H.edge a b c) + 2 * b2n (H.edge a b d) + 4 * b2n (H.edge a c d) + 8 * b2n (H.edge b c d)

/-- 6-bit type-4 flag code (`0..63`) of vertex `u` over ordered 4-tuple `(a, b, c, d)`. -/
def flag4 {n : Nat} (H : Hypergraph3 n) (a b c d u : Fin n) : Nat :=
  b2n (H.edge a b u) + 2 * b2n (H.edge a c u) + 4 * b2n (H.edge a d u) +
  8 * b2n (H.edge b c u) + 16 * b2n (H.edge b d u) + 32 * b2n (H.edge c d u)

/-- 4-bit canonical type-2 flag code (`0..15`) of unordered pair `{c, d}` over ordered pair `(a, b)`. -/
def flag2 {n : Nat} (H : Hypergraph3 n) (a b c d : Fin n) : Nat :=
  let b0 := b2n (H.edge a b c)
  let b1 := b2n (H.edge a b d)
  let lo := if b0 ≤ b1 then b0 else b1
  let hi := if b0 ≤ b1 then b1 else b0
  lo + 2 * hi + 4 * b2n (H.edge a c d) + 8 * b2n (H.edge b c d)

theorem flag4_lt_64 {n : Nat} (H : Hypergraph3 n) (a b c d u : Fin n) :
    flag4 H a b c d u < 64 := by
  unfold flag4 b2n
  cases H.edge a b u <;> cases H.edge a c u <;> cases H.edge a d u <;>
    cases H.edge b c u <;> cases H.edge b d u <;> cases H.edge c d u <;> decide

theorem flag2_lt_16 {n : Nat} (H : Hypergraph3 n) (a b c d : Fin n) :
    flag2 H a b c d < 16 := by
  unfold flag2 b2n
  cases H.edge a b c <;> cases H.edge a b d <;> cases H.edge a c d <;> cases H.edge b c d <;> decide

theorem flag2_sym34 {n : Nat} (H : Hypergraph3 n) (a b c d : Fin n) :
    flag2 H a b d c = flag2 H a b c d := by
  unfold flag2 b2n
  rw [H.sym23 a d c, H.sym23 b d c]
  cases H.edge a b c <;> cases H.edge a b d <;> rfl

/-- Exact integer type-4 PSD matrix entry evaluated from rank-1 factor list `W4`. -/
def q4FromW : List (Nat × BTree Int) → Nat → Nat → Nat → Int
  | [], _, _, _ => 0
  | (sm', w) :: rest, sm, fu, fw =>
    (if sm' == sm then btreeGet 6 w fu * btreeGet 6 w fw else 0) + q4FromW rest sm fu fw

/-- Exact integer type-2 PSD matrix entry evaluated from rank-1 factor list `W2`. -/
def q2FromW : List (BTree Int) → Nat → Nat → Int
  | [], _, _ => 0
  | w :: rest, f1, f2 => btreeGet 4 w f1 * btreeGet 4 w f2 + q2FromW rest f1 f2

theorem q4FromW_sym (W4 : List (Nat × BTree Int)) (sm fu fw : Nat) :
    q4FromW W4 sm fu fw = q4FromW W4 sm fw fu := by
  induction W4 with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sm', w⟩
    simp only [q4FromW, ih]
    rw [Int.mul_comm (btreeGet 6 w fu) (btreeGet 6 w fw)]

theorem q2FromW_sym (W2 : List (BTree Int)) (f1 f2 : Nat) :
    q2FromW W2 f1 f2 = q2FromW W2 f2 f1 := by
  induction W2 with
  | nil => rfl
  | cons w rest ih =>
    simp only [q2FromW, ih, Int.mul_comm (btreeGet 4 w f1) (btreeGet 4 w f2)]

/-- Maximum absolute value of any leaf in a depth-`d` `BTree Int`. -/
def maxAbsTree : Nat → BTree Int → Nat
  | 0, BTree.leaf v => v.natAbs
  | _ + 1, BTree.leaf v => v.natAbs
  | 0, BTree.node l _ => maxAbsTree 0 l
  | d + 1, BTree.node l r => Nat.max (maxAbsTree d l) (maxAbsTree d r)

theorem btreeGet_natAbs_le_maxAbsTree (d : Nat) (t : BTree Int) (idx : Nat) :
    (btreeGet d t idx).natAbs ≤ maxAbsTree d t := by
  induction t generalizing d idx with
  | leaf v =>
    cases d <;> exact Nat.le_refl _
  | node l r ihl ihr =>
    cases d with
    | zero => exact ihl 0 0
    | succ d =>
      unfold btreeGet maxAbsTree
      split
      · exact Nat.le_trans (ihl d idx) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ihr d idx) (Nat.le_max_right _ _)

theorem int_mul_ge_neg_sq_of_natAbs_le {a b : Int} {M : Nat}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) :
    -((M * M : Nat) : Int) ≤ a * b := by
  have h1 : (a * b).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hb
  have h2 : -((a * b).natAbs : Int) ≤ a * b := by
    cases a * b with
    | ofNat k => simp
    | negSucc k => simp [Int.natAbs]; omega
  omega

theorem int_mul_le_sq_of_natAbs_le {a b : Int} {M : Nat}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) :
    a * b ≤ ((M * M : Nat) : Int) := by
  have h1 : (a * b).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hb
  have h2 : a * b ≤ ((a * b).natAbs : Int) := Int.le_natAbs
  omega

/-- Total squared-infinity-norm error budget of a type-4 rank-1 factor list `W4`. -/
def err4W : List (Nat × BTree Int) → Nat
  | [] => 0
  | (_, w) :: rest =>
    let m := maxAbsTree 6 w
    m * m + err4W rest

/-- Total squared-infinity-norm error budget of a type-2 rank-1 factor list `W2`. -/
def err2W : List (BTree Int) → Nat
  | [] => 0
  | w :: rest =>
    let m := maxAbsTree 4 w
    m * m + err2W rest

/-! ### Binary-Tree PSD Matrix Checkers (`Q = W Wᵀ`) -/

/-- Binary-tree range equality check on `[base, base + 2^d)`. -/
def checkRangeBool (f : Nat → Bool) : Nat → Nat → Bool
  | 0, i => f i
  | d + 1, base => checkRangeBool f d base && checkRangeBool f d (base + (1 <<< d))

theorem checkRangeBool_sound (f : Nat → Bool) (d base : Nat)
    (h : checkRangeBool f d base = true) :
    ∀ i : Nat, base ≤ i → i < base + (1 <<< d) → f i = true := by
  induction d generalizing base with
  | zero =>
    intro i hlo hhi
    have h1 : (1 <<< 0 : Nat) = 1 := rfl
    have heq : i = base := by omega
    subst heq; exact h
  | succ d ih =>
    intro i hlo hhi
    unfold checkRangeBool at h
    simp only [Bool.and_eq_true] at h
    have hpow : (1 <<< (d + 1) : Nat) = (1 <<< d) + (1 <<< d) := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    by_cases hmid : i < base + (1 <<< d)
    · exact ih base h.1 i hlo hmid
    · exact ih (base + (1 <<< d)) h.2 i (by omega) (by omega)

/-- Upper-triangle + symmetry check for a `2^d × 2^d` `BTree (BTree Int)` against a
    symmetric function `f : Nat → Nat → Int`. -/
def checkSymMatEq (d : Nat) (Q : BTree (BTree Int)) (f : Nat → Nat → Int) : Bool :=
  checkRangeBool (fun i =>
    checkRangeBool (fun j =>
      if i ≤ j then btreeGet d (btreeGet d Q i) j == f i j
      else btreeGet d (btreeGet d Q i) j == btreeGet d (btreeGet d Q j) i) d 0) d 0

theorem checkSymMatEq_sound (d : Nat) (Q : BTree (BTree Int)) (f : Nat → Nat → Int)
    (hf_sym : ∀ i j, f i j = f j i)
    (h : checkSymMatEq d Q f = true) :
    ∀ i j : Nat, i < (1 <<< d) → j < (1 <<< d) →
      btreeGet d (btreeGet d Q i) j = f i j := by
  intro i j hi hj
  have hrow := checkRangeBool_sound _ d 0 h i (Nat.zero_le _) (by omega)
  have hcell := checkRangeBool_sound _ d 0 hrow j (Nat.zero_le _) (by omega)
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte, beq_iff_eq] at hcell
    exact hcell
  · simp only [hij, ↓reduceIte, beq_iff_eq] at hcell
    have hji : j ≤ i := by omega
    have hrow2 := checkRangeBool_sound _ d 0 h j (Nat.zero_le _) (by omega)
    have hcell2 := checkRangeBool_sound _ d 0 hrow2 i (Nat.zero_le _) (by omega)
    simp only [hji, ↓reduceIte, beq_iff_eq] at hcell2
    rw [hcell, hcell2, hf_sym j i]

/-! ### 6-Tuple Distinctness, `sumDist6`, and Permutation Invariance -/

/-- Boolean predicate that 6 vertices `(a, b, c, d, u, w)` are pairwise distinct. -/
def dist6 {n : Nat} (a b c d u w : Fin n) : Bool :=
  decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) && decide (a ≠ u) && decide (a ≠ w) &&
  decide (b ≠ c) && decide (b ≠ d) && decide (b ≠ u) && decide (b ≠ w) &&
  decide (c ≠ d) && decide (c ≠ u) && decide (c ≠ w) &&
  decide (d ≠ u) && decide (d ≠ w) && decide (u ≠ w)

/-- Sum of an `Int`-valued function over all ordered distinct 6-tuples of `Fin n`. -/
def sumDist6 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) : Int :=
  sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
    sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
      if dist6 a b c d u w then f a b c d u w else 0

/-- Pack 6 vertices `(a, b, c, d, u, w)` into a vertex map `Fin 6 → Fin n`. -/
def vec6 {n : Nat} (a b c d u w : Fin n) : Fin 6 → Fin n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => u
  | ⟨5, _⟩ => w

theorem vec6_injective_of_dist6 {n : Nat} {a b c d u w : Fin n}
    (h : dist6 a b c d u w = true) : Function.Injective (vec6 a b c d u w) := by
  unfold dist6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hau⟩, haw⟩, hbc⟩, hbd⟩, hbu⟩, hbw⟩, hcd⟩, hcu⟩, hcw⟩, hdu⟩, hdw⟩, huw⟩
  intro i j hij
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨3, _⟩, ⟨3, _⟩ => rfl | ⟨4, _⟩, ⟨4, _⟩ => rfl | ⟨5, _⟩, ⟨5, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij hab | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij hac
  | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij had | ⟨0, _⟩, ⟨4, _⟩ => exact absurd hij hau
  | ⟨0, _⟩, ⟨5, _⟩ => exact absurd hij haw | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm hab
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij hbc | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij hbd
  | ⟨1, _⟩, ⟨4, _⟩ => exact absurd hij hbu | ⟨1, _⟩, ⟨5, _⟩ => exact absurd hij hbw
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm hac | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm hbc
  | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij hcd | ⟨2, _⟩, ⟨4, _⟩ => exact absurd hij hcu
  | ⟨2, _⟩, ⟨5, _⟩ => exact absurd hij hcw | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij.symm had
  | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij.symm hbd | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij.symm hcd
  | ⟨3, _⟩, ⟨4, _⟩ => exact absurd hij hdu | ⟨3, _⟩, ⟨5, _⟩ => exact absurd hij hdw
  | ⟨4, _⟩, ⟨0, _⟩ => exact absurd hij.symm hau | ⟨4, _⟩, ⟨1, _⟩ => exact absurd hij.symm hbu
  | ⟨4, _⟩, ⟨2, _⟩ => exact absurd hij.symm hcu | ⟨4, _⟩, ⟨3, _⟩ => exact absurd hij.symm hdu
  | ⟨4, _⟩, ⟨5, _⟩ => exact absurd hij huw | ⟨5, _⟩, ⟨0, _⟩ => exact absurd hij.symm haw
  | ⟨5, _⟩, ⟨1, _⟩ => exact absurd hij.symm hbw | ⟨5, _⟩, ⟨2, _⟩ => exact absurd hij.symm hcw
  | ⟨5, _⟩, ⟨3, _⟩ => exact absurd hij.symm hdw | ⟨5, _⟩, ⟨4, _⟩ => exact absurd hij.symm huw

theorem sumDist6_add {n : Nat}
    (f g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f a b c d u w + g a b c d u w) =
    sumDist6 f + sumDist6 g := by
  unfold sumDist6
  simp only [← sumFinInt_add]
  apply sumFinInt_congr; intro a
  apply sumFinInt_congr; intro b
  apply sumFinInt_congr; intro c
  apply sumFinInt_congr; intro d
  apply sumFinInt_congr; intro u
  apply sumFinInt_congr; intro w
  cases dist6 a b c d u w <;> simp

theorem sumDist6_congr {n : Nat}
    {f g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ a b c d u w, dist6 a b c d u w = true → f a b c d u w = g a b c d u w) :
    sumDist6 f = sumDist6 g := by
  unfold sumDist6
  apply sumFinInt_congr; intro a
  apply sumFinInt_congr; intro b
  apply sumFinInt_congr; intro c
  apply sumFinInt_congr; intro d
  apply sumFinInt_congr; intro u
  apply sumFinInt_congr; intro w
  cases hd : dist6 a b c d u w
  · rfl
  · simp [h a b c d u w hd]

theorem sumDist6_le {n : Nat}
    {f g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int}
    (h : ∀ a b c d u w, dist6 a b c d u w = true → f a b c d u w ≤ g a b c d u w) :
    sumDist6 f ≤ sumDist6 g := by
  unfold sumDist6
  apply sumFinInt_le_sumFinInt; intro a
  apply sumFinInt_le_sumFinInt; intro b
  apply sumFinInt_le_sumFinInt; intro c
  apply sumFinInt_le_sumFinInt; intro d
  apply sumFinInt_le_sumFinInt; intro u
  apply sumFinInt_le_sumFinInt; intro w
  cases hd : dist6 a b c d u w
  · exact Int.le_refl 0
  · simp [h a b c d u w hd]

theorem sumDist6_mul_left {n : Nat} (c : Int)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b d1 d2 u w => c * f a b d1 d2 u w) = c * sumDist6 f := by
  unfold sumDist6
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro a
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro b
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro c1
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro d
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro u
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr; intro w
  cases dist6 a b c1 d u w <;> simp

/-- Exact certificate value of a single ordered distinct 6-tuple `(a, b, c, d, u, w)` in `H`. -/
def tupleVal {n : Nat} (S : Nat) (Q4 : Nat → Nat → Nat → Int) (Q2 : Nat → Nat → Int)
    (H : Hypergraph3 n) (a b c d u w : Fin n) : Int :=
  (S * S : Int) * (if H.edge a b c then 1 else 0) +
  Q4 (mask4 H a b c d) (flag4 H a b c d u) (flag4 H a b c d w) +
  Q2 (flag2 H a b c d) (flag2 H a b u w)

/-- Full 720-permutation 6-vertex evaluation `evalCert6Raw`. -/
def evalCert6Raw (S : Nat) (Q4 : Nat → Nat → Nat → Int) (Q2 : Nat → Nat → Int)
    (G : Hypergraph3 6) : Int :=
  sumDist6 (tupleVal S Q4 Q2 G)

/-- `evalCert6Raw` is invariant under ANY vertex bijection `e : Fin 6 → Fin 6`! -/
theorem evalCert6Raw_pull_equiv (S : Nat) (Q4 : Nat → Nat → Nat → Int) (Q2 : Nat → Nat → Int)
    (G : Hypergraph3 6) (e eInv : Fin 6 → Fin 6)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ i, e (eInv i) = i) :
    evalCert6Raw S Q4 Q2 (G.pull e) = evalCert6Raw S Q4 Q2 G := by
  have he_inj : Function.Injective e := fun u v huv => by
    have := congrArg eInv huv; rwa [hL u, hL v] at this
  have hdist : ∀ a b c d u w : Fin 6, dist6 (e a) (e b) (e c) (e d) (e u) (e w) = dist6 a b c d u w := by
    intro a b c d u w
    unfold dist6
    have hne : ∀ x y : Fin 6, decide (e x ≠ e y) = decide (x ≠ y) := fun x y =>
      decide_eq_decide.mpr ⟨fun h he => h (congrArg e he), fun h => he_inj.ne h⟩
    simp only [hne]
  let body (a b c d u w : Fin 6) : Int :=
    if dist6 a b c d u w then tupleVal S Q4 Q2 G a b c d u w else 0
  have hrew : evalCert6Raw S Q4 Q2 (G.pull e) =
      sumFinInt 6 (fun a => sumFinInt 6 fun b => sumFinInt 6 fun c =>
        sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
          body (e a) (e b) (e c) (e d) (e u) (e w)) := by
    unfold evalCert6Raw sumDist6
    apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
    apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
    apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
    dsimp only [body]
    rw [hdist a b c d u w]
    rfl
  rw [hrew]
  change (sumFinInt 6 fun a => sumFinInt 6 fun b => sumFinInt 6 fun c =>
      sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body (e a) (e b) (e c) (e d) (e u) (e w)) =
    sumFinInt 6 (fun a => sumFinInt 6 fun b => sumFinInt 6 fun c =>
      sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body a b c d u w)
  rw [sumFinInt_equiv e eInv hL hR (fun a => sumFinInt 6 fun b => sumFinInt 6 fun c =>
      sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body a (e b) (e c) (e d) (e u) (e w))]
  apply sumFinInt_congr; intro a
  rw [sumFinInt_equiv e eInv hL hR (fun b => sumFinInt 6 fun c =>
      sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body a b (e c) (e d) (e u) (e w))]
  apply sumFinInt_congr; intro b
  rw [sumFinInt_equiv e eInv hL hR (fun c =>
      sumFinInt 6 fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body a b c (e d) (e u) (e w))]
  apply sumFinInt_congr; intro c
  rw [sumFinInt_equiv e eInv hL hR (fun d => sumFinInt 6 fun u => sumFinInt 6 fun w =>
        body a b c d (e u) (e w))]
  apply sumFinInt_congr; intro d
  rw [sumFinInt_equiv e eInv hL hR (fun u => sumFinInt 6 fun w =>
        body a b c d u (e w))]
  apply sumFinInt_congr; intro u
  exact sumFinInt_equiv e eInv hL hR (fun w => body a b c d u w)

/-- `evalCert6Raw` depends only on `encode6 G` (via `decode6_encode6_edge`). -/
theorem evalCert6Raw_eq_decode6 (S : Nat) (Q4 : Nat → Nat → Nat → Int) (Q2 : Nat → Nat → Int)
    (G : Hypergraph3 6) :
    evalCert6Raw S Q4 Q2 G = evalCert6Raw S Q4 Q2 (decode6 (encode6 G)) := by
  unfold evalCert6Raw
  apply sumDist6_congr
  intro a b c d u w _
  unfold tupleVal mask4 flag4 flag2
  simp only [decode6_encode6_edge]

/-! ### All-`n` Finite Cauchy–Schwarz Lifting (`flag_sdp_cert_all_n_bound`) -/

private theorem sumFinInt_ne4 {n : Nat} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (sumFinInt n fun u => if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then (1 : Int) else 0) =
    ((n - 4 : Nat) : Int) := by
  have hnat : (sumFin n fun u => if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then 1 else 0) = n - 4 := by
    have hsum :
        (sumFin n fun u => if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then 1 else 0) +
        (sumFin n fun u => if u = a then 1 else 0) +
        (sumFin n fun u => if u = b then 1 else 0) +
        (sumFin n fun u => if u = c then 1 else 0) +
        (sumFin n fun u => if u = d then 1 else 0) = n := by
      simp only [← sumFin_add]
      have hc : (sumFin n fun u =>
          (if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then 1 else 0) +
          (if u = a then 1 else 0) + (if u = b then 1 else 0) +
          (if u = c then 1 else 0) + (if u = d then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro u
        by_cases h1 : u = a; · subst h1; simp [hab, hac, had]
        by_cases h2 : u = b; · subst h2; simp [Ne.symm hab, hbc, hbd]
        by_cases h3 : u = c; · subst h3; simp [Ne.symm hac, Ne.symm hbc, hcd]
        by_cases h4 : u = d; · subst h4; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
        simp [h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
      rw [hc, sumFin_const, Nat.mul_one]
    rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1),
        sumFin_ite_eq c (fun _ => 1), sumFin_ite_eq d (fun _ => 1)] at hsum
    omega
  rw [← hnat, ← sumFinInt_ofNat]
  apply sumFinInt_congr; intro u
  cases (decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u)) <;> rfl

private theorem sumFinInt_ne5 {n : Nat} (a b c d u : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hau : a ≠ u)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbu : b ≠ u)
    (hcd : c ≠ d) (hcu : c ≠ u) (hdu : d ≠ u) :
    (sumFinInt n fun w =>
      if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w) then (1 : Int) else 0) =
    ((n - 5 : Nat) : Int) := by
  have hnat : (sumFin n fun w =>
      if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w) then 1 else 0) = n - 5 := by
    have hsum :
        (sumFin n fun w => if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w) then 1 else 0) +
        (sumFin n fun w => if w = a then 1 else 0) +
        (sumFin n fun w => if w = b then 1 else 0) +
        (sumFin n fun w => if w = c then 1 else 0) +
        (sumFin n fun w => if w = d then 1 else 0) +
        (sumFin n fun w => if w = u then 1 else 0) = n := by
      simp only [← sumFin_add]
      have hc : (sumFin n fun w =>
          (if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w) then 1 else 0) +
          (if w = a then 1 else 0) + (if w = b then 1 else 0) +
          (if w = c then 1 else 0) + (if w = d then 1 else 0) + (if w = u then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro w
        by_cases h1 : w = a; · subst h1; simp [hab, hac, had, hau]
        by_cases h2 : w = b; · subst h2; simp [Ne.symm hab, hbc, hbd, hbu]
        by_cases h3 : w = c; · subst h3; simp [Ne.symm hac, Ne.symm hbc, hcd, hcu]
        by_cases h4 : w = d; · subst h4; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, hdu]
        by_cases h5 : w = u; · subst h5; simp [Ne.symm hau, Ne.symm hbu, Ne.symm hcu, Ne.symm hdu]
        simp [h1, h2, h3, h4, h5, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
      rw [hc, sumFin_const, Nat.mul_one]
    rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1), sumFin_ite_eq c (fun _ => 1),
        sumFin_ite_eq d (fun _ => 1), sumFin_ite_eq u (fun _ => 1)] at hsum
    omega
  rw [← hnat, ← sumFinInt_ofNat]
  apply sumFinInt_congr; intro w
  cases (decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w)) <;> rfl

private theorem sumFinInt_ne3 {n : Nat} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sumFinInt n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then (1 : Int) else 0) =
    ((n - 3 : Nat) : Int) := by
  have hnat : (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) = n - 3 := by
    have hsum :
        (sumFin n fun d => if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) +
        (sumFin n fun d => if d = a then 1 else 0) +
        (sumFin n fun d => if d = b then 1 else 0) +
        (sumFin n fun d => if d = c then 1 else 0) = n := by
      simp only [← sumFin_add]
      have hc : (sumFin n fun d =>
          (if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then 1 else 0) +
          (if d = a then 1 else 0) + (if d = b then 1 else 0) + (if d = c then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro d
        by_cases h1 : d = a; · subst h1; simp [hab, hac]
        by_cases h2 : d = b; · subst h2; simp [Ne.symm hab, hbc]
        by_cases h3 : d = c; · subst h3; simp [Ne.symm hac, Ne.symm hbc]
        simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      rw [hc, sumFin_const, Nat.mul_one]
    rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1), sumFin_ite_eq c (fun _ => 1)] at hsum
    omega
  rw [← hnat, ← sumFinInt_ofNat]
  apply sumFinInt_congr; intro d
  cases (decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)) <;> rfl

private theorem sumFinInt_ne2 {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    (sumFinInt n fun c => if decide (a ≠ c) && decide (b ≠ c) then (1 : Int) else 0) =
    ((n - 2 : Nat) : Int) := by
  have hnat : (sumFin n fun c => if decide (a ≠ c) && decide (b ≠ c) then 1 else 0) = n - 2 := by
    have hsum :
        (sumFin n fun c => if decide (a ≠ c) && decide (b ≠ c) then 1 else 0) +
        (sumFin n fun c => if c = a then 1 else 0) +
        (sumFin n fun c => if c = b then 1 else 0) = n := by
      simp only [← sumFin_add]
      have hc : (sumFin n fun c =>
          (if decide (a ≠ c) && decide (b ≠ c) then 1 else 0) +
          (if c = a then 1 else 0) + (if c = b then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro c
        by_cases h1 : c = a; · subst h1; simp [hab]
        by_cases h2 : c = b; · subst h2; simp [Ne.symm hab]
        simp [h1, h2, Ne.symm h1, Ne.symm h2]
      rw [hc, sumFin_const, Nat.mul_one]
    rw [sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1)] at hsum
    omega
  rw [← hnat, ← sumFinInt_ofNat]
  apply sumFinInt_congr; intro c
  cases (decide (a ≠ c) && decide (b ≠ c)) <;> rfl

private theorem sumFinInt_ne1 {n : Nat} (a : Fin n) :
    (sumFinInt n fun b => if decide (a ≠ b) then (1 : Int) else 0) = ((n - 1 : Nat) : Int) := by
  have hnat : (sumFin n fun b => if decide (a ≠ b) then 1 else 0) = n - 1 := by
    have hsum : (sumFin n fun b => if decide (a ≠ b) then 1 else 0) +
        (sumFin n fun b => if b = a then 1 else 0) = n := by
      rw [← sumFin_add]
      have hc : (sumFin n fun b => (if decide (a ≠ b) then 1 else 0) + (if b = a then 1 else 0)) =
          sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro b
        by_cases h1 : b = a; · subst h1; simp
        simp [h1, Ne.symm h1]
      rw [hc, sumFin_const, Nat.mul_one]
    rw [sumFin_ite_eq a (fun _ => 1)] at hsum
    omega
  rw [← hnat, ← sumFinInt_ofNat]
  apply sumFinInt_congr; intro b
  cases decide (a ≠ b) <;> rfl

/-- Distinctness of 3, 4, 5 vertices. -/
private def dist3 {n : Nat} (a b c : Fin n) : Bool :=
  decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)

private def dist4' {n : Nat} (a b c d : Fin n) : Bool :=
  dist3 a b c && decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)

private def dist5 {n : Nat} (a b c d u : Fin n) : Bool :=
  dist4' a b c d && decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u)

private theorem dist6_eq_dist5 {n : Nat} (a b c d u w : Fin n) :
    dist6 a b c d u w =
    (dist5 a b c d u && decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w)) := by
  apply Bool.eq_iff_iff.mpr
  unfold dist6 dist5 dist4' dist3
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h6⟩,h3⟩,h7⟩,h10⟩,h4⟩,h8⟩,h11⟩,h13⟩,h5⟩,h9⟩,h12⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h4⟩,h7⟩,h11⟩,h3⟩,h5⟩,h8⟩,h12⟩,h6⟩,h9⟩,h13⟩,h10⟩,h14⟩,h15⟩

/-- Collapsing the inner 3 coordinates `(d, u, w)` of `sumDist6` when the summand depends only on `(a, b, c)`. -/
theorem sumDist6_of_triple {n : Nat} (f : Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c _ _ _ => f a b c) =
    (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      if dist3 a b c then f a b c else 0) * (((n - 3) * (n - 4) * (n - 5) : Nat) : Int) := by
  have hstep1 : ∀ a b c d u : Fin n,
      (sumFinInt n fun w => if dist6 a b c d u w then f a b c else 0) =
      if dist5 a b c d u then f a b c * ((n - 5 : Nat) : Int) else 0 := by
    intro a b c d u
    cases hd5 : dist5 a b c d u
    · have hz : (sumFinInt n fun w => if dist6 a b c d u w then f a b c else 0) = sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro w; rw [dist6_eq_dist5, hd5]; simp
      rw [hz, sumFinInt_const, Int.mul_zero]; rfl
    · have h5 := hd5
      unfold dist5 dist4' dist3 at h5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      rcases h5 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, had⟩, hbd⟩, hcd⟩, hau⟩, hbu⟩, hcu⟩, hdu⟩
      have hc : (sumFinInt n fun w => if dist6 a b c d u w then f a b c else 0) =
          sumFinInt n (fun w => f a b c *
            (if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w) then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro w
        rw [dist6_eq_dist5, hd5]
        simp only [Bool.true_and]
        cases (decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) && decide (d ≠ w) && decide (u ≠ w)) <;> simp
      rw [hc, sumFinInt_mul_left, sumFinInt_ne5 a b c d u hab hac had hau hbc hbd hbu hcd hcu hdu]
      simp only [↓reduceIte]
  have hstep2 : ∀ a b c d : Fin n,
      (sumFinInt n fun u => if dist5 a b c d u then f a b c * ((n - 5 : Nat) : Int) else 0) =
      if dist4' a b c d then f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int) else 0 := by
    intro a b c d
    cases hd4 : dist4' a b c d
    · have hz : (sumFinInt n fun u => if dist5 a b c d u then f a b c * ((n - 5 : Nat) : Int) else 0) =
          sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro u; unfold dist5; rw [hd4]; simp
      rw [hz, sumFinInt_const, Int.mul_zero]; rfl
    · have h4 := hd4
      unfold dist4' dist3 at h4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      rcases h4 with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, had⟩, hbd⟩, hcd⟩
      have hc : (sumFinInt n fun u => if dist5 a b c d u then f a b c * ((n - 5 : Nat) : Int) else 0) =
          sumFinInt n (fun u => (f a b c * ((n - 5 : Nat) : Int)) *
            (if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro u
        unfold dist5; rw [hd4]
        simp only [Bool.true_and]
        cases (decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u)) <;> simp
      rw [hc, sumFinInt_mul_left, sumFinInt_ne4 a b c d hab hac had hbc hbd hcd]
      simp only [↓reduceIte]
  have hstep3 : ∀ a b c : Fin n,
      (sumFinInt n fun d => if dist4' a b c d then f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int) else 0) =
      if dist3 a b c then f a b c * (((n - 3) * (n - 4) * (n - 5) : Nat) : Int) else 0 := by
    intro a b c
    cases hd3 : dist3 a b c
    · have hz : (sumFinInt n fun d => if dist4' a b c d then f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int) else 0) =
          sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro d; unfold dist4'; rw [hd3]; simp
      rw [hz, sumFinInt_const, Int.mul_zero]; rfl
    · have h3 := hd3
      unfold dist3 at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with ⟨⟨hab, hac⟩, hbc⟩
      have hc : (sumFinInt n fun d => if dist4' a b c d then f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int) else 0) =
          sumFinInt n (fun d => (f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int)) *
            (if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro d
        unfold dist4'; rw [hd3]
        simp only [Bool.true_and]
        cases (decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)) <;> simp
      rw [hc, sumFinInt_mul_left, sumFinInt_ne3 a b c hab hac hbc]
      simp only [↓reduceIte, Int.natCast_mul]
      have hcomm :
          f a b c * ((n - 5 : Nat) : Int) * ((n - 4 : Nat) : Int) * ((n - 3 : Nat) : Int) =
          f a b c * (((n - 3 : Nat) : Int) * ((n - 4 : Nat) : Int) * ((n - 5 : Nat) : Int)) := by
        simp only [Int.mul_assoc]
        congr 1
        rw [Int.mul_comm ((n - 5 : Nat) : Int), Int.mul_assoc, Int.mul_left_comm ((n - 4 : Nat) : Int)]
      exact hcomm
  unfold sumDist6
  have hall : (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
        if dist6 a b c d u w then f a b c else 0) =
      (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
        (if dist3 a b c then f a b c else 0) * (((n - 3) * (n - 4) * (n - 5) : Nat) : Int)) := by
    apply sumFinInt_congr; intro a
    apply sumFinInt_congr; intro b
    apply sumFinInt_congr; intro c
    rw [sumFinInt_congr (fun d => sumFinInt_congr (fun u => hstep1 a b c d u))]
    rw [sumFinInt_congr (fun d => hstep2 a b c d)]
    rw [hstep3 a b c]
    cases dist3 a b c <;> simp
  rw [hall]
  rw [← sumFinInt_mul_right]
  apply sumFinInt_congr; intro a
  rw [← sumFinInt_mul_right]
  apply sumFinInt_congr; intro b
  rw [← sumFinInt_mul_right]

/-- Exact count of ordered distinct 6-tuples in `Fin n`. -/
theorem sumDist6_const_one (n : Nat) :
    sumDist6 (n := n) (fun _ _ _ _ _ _ => (1 : Int)) =
    ((6 * choose3 n * ((n - 3) * (n - 4) * (n - 5)) : Nat) : Int) := by
  rw [sumDist6_of_triple (fun _ _ _ => (1 : Int))]
  have h3 : (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      if dist3 a b c then (1 : Int) else 0) = ((n * (n - 1) * (n - 2) : Nat) : Int) := by
    have hstep1 : ∀ a b : Fin n,
        (sumFinInt n fun c => if dist3 a b c then (1 : Int) else 0) =
        if decide (a ≠ b) then ((n - 2 : Nat) : Int) else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have hz : (sumFinInt n fun c => if dist3 a a c then (1 : Int) else 0) = sumFinInt n (fun _ => 0) := by
          apply sumFinInt_congr; intro c; simp [dist3]
        rw [hz, sumFinInt_const, Int.mul_zero]; simp
      · have hc : (sumFinInt n fun c => if dist3 a b c then (1 : Int) else 0) =
            (sumFinInt n fun c => if decide (a ≠ c) && decide (b ≠ c) then (1 : Int) else 0) := by
          apply sumFinInt_congr; intro c; simp [dist3, hab]
        rw [hc, sumFinInt_ne2 a b hab]; simp [hab]
    have hstep2 : ∀ a : Fin n,
        (sumFinInt n fun b => if decide (a ≠ b) then ((n - 2 : Nat) : Int) else 0) =
        (((n - 1) * (n - 2) : Nat) : Int) := by
      intro a
      have hc : (sumFinInt n fun b => if decide (a ≠ b) then ((n - 2 : Nat) : Int) else 0) =
          (sumFinInt n fun b => (if decide (a ≠ b) then (1 : Int) else 0) * ((n - 2 : Nat) : Int)) := by
        apply sumFinInt_congr; intro b; cases decide (a ≠ b) <;> simp
      rw [hc, sumFinInt_mul_right, sumFinInt_ne1 a, Int.natCast_mul]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => hstep1 a b))]
    rw [sumFinInt_congr hstep2, sumFinInt_const]
    simp only [Int.natCast_mul, Int.mul_assoc]
  rw [h3, ← six_mul_choose3 n]; simp only [Int.natCast_mul]

/-- Exact sum of the edge indicator `H.edge a b c` over all ordered distinct 6-tuples. -/
theorem sumDist6_edge {n : Nat} (H : Hypergraph3 n) :
    sumDist6 (fun a b c _ _ _ => if H.edge a b c then (1 : Int) else 0) =
    ((6 * H.edgeCount * ((n - 3) * (n - 4) * (n - 5)) : Nat) : Int) := by
  rw [sumDist6_of_triple (fun a b c => if H.edge a b c then (1 : Int) else 0)]
  have hord : (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      if dist3 a b c then (if H.edge a b c then (1 : Int) else 0) else 0) =
      (H.orderedEdgeCount : Int) := by
    unfold Hypergraph3.orderedEdgeCount
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr; intro a
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr; intro b
    rw [← sumFinInt_ofNat]
    apply sumFinInt_congr; intro c
    by_cases h1 : a = b; · subst h1; simp [dist3, H.irrefl12]
    by_cases h2 : a = c; · subst h2; simp [dist3, H.irrefl13]
    by_cases h3 : b = c; · subst h3; simp [dist3, H.irrefl23]
    simp [dist3, h1, h2, h3]
    cases H.edge a b c <;> rfl
  rw [hord, H.orderedEdgeCount_eq_six_mul_edgeCount]; simp only [Int.natCast_mul]

/-- Number of ordered distinct 5-tuples in `Fin n`. -/
private theorem sumDist5_const_one (n : Nat) :
    (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      sumFinInt n fun d => sumFinInt n fun u => if dist5 a b c d u then (1 : Int) else 0) =
    ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) := by
  have h1 : ∀ a b c d : Fin n,
      (sumFinInt n fun u => if dist5 a b c d u then (1 : Int) else 0) =
      if dist4' a b c d then ((n - 4 : Nat) : Int) else 0 := by
    intro a b c d
    cases hd4 : dist4' a b c d
    · have hz : (sumFinInt n fun u => if dist5 a b c d u then (1 : Int) else 0) = sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro u; unfold dist5; rw [hd4]; simp
      rw [hz, sumFinInt_const, Int.mul_zero]; rfl
    · have h4 := hd4; unfold dist4' dist3 at h4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      rcases h4 with ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, had⟩, hbd⟩, hcd⟩
      have hc : (sumFinInt n fun u => if dist5 a b c d u then (1 : Int) else 0) =
          (sumFinInt n fun u => if decide (a ≠ u) && decide (b ≠ u) && decide (c ≠ u) && decide (d ≠ u) then (1 : Int) else 0) := by
        apply sumFinInt_congr; intro u; unfold dist5; rw [hd4]; simp only [Bool.true_and]
      rw [hc, sumFinInt_ne4 a b c d hab hac had hbc hbd hcd]; simp only [↓reduceIte]
  have h2 : ∀ a b c : Fin n,
      (sumFinInt n fun d => if dist4' a b c d then ((n - 4 : Nat) : Int) else 0) =
      if dist3 a b c then (((n - 3) * (n - 4) : Nat) : Int) else 0 := by
    intro a b c
    cases hd3 : dist3 a b c
    · have hz : (sumFinInt n fun d => if dist4' a b c d then ((n - 4 : Nat) : Int) else 0) = sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro d; unfold dist4'; rw [hd3]; simp
      rw [hz, sumFinInt_const, Int.mul_zero]; rfl
    · have h3 := hd3; unfold dist3 at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      rcases h3 with ⟨⟨hab, hac⟩, hbc⟩
      have hc : (sumFinInt n fun d => if dist4' a b c d then ((n - 4 : Nat) : Int) else 0) =
          (sumFinInt n fun d => (if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then (1 : Int) else 0) * ((n - 4 : Nat) : Int)) := by
        apply sumFinInt_congr; intro d; unfold dist4'; rw [hd3]; simp only [Bool.true_and]
        cases (decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)) <;> simp
      rw [hc, sumFinInt_mul_right, sumFinInt_ne3 a b c hab hac hbc]; simp only [↓reduceIte, Int.natCast_mul]
  have h3 : ∀ a b : Fin n,
      (sumFinInt n fun c => if dist3 a b c then (((n - 3) * (n - 4) : Nat) : Int) else 0) =
      if decide (a ≠ b) then (((n - 2) * ((n - 3) * (n - 4)) : Nat) : Int) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hz : (sumFinInt n fun c => if dist3 a a c then (((n - 3) * (n - 4) : Nat) : Int) else 0) = sumFinInt n (fun _ => 0) := by
        apply sumFinInt_congr; intro c; simp [dist3]
      rw [hz, sumFinInt_const, Int.mul_zero]; simp
    · have hc : (sumFinInt n fun c => if dist3 a b c then (((n - 3) * (n - 4) : Nat) : Int) else 0) =
          (sumFinInt n fun c => (if decide (a ≠ c) && decide (b ≠ c) then (1 : Int) else 0) * (((n - 3) * (n - 4) : Nat) : Int)) := by
        apply sumFinInt_congr; intro c; unfold dist3
        simp only [hab, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
        cases (decide (a ≠ c) && decide (b ≠ c)) <;> simp
      rw [hc, sumFinInt_mul_right, sumFinInt_ne2 a b hab]; simp only [hab, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Int.natCast_mul]
  have h4 : ∀ a : Fin n,
      (sumFinInt n fun b => if decide (a ≠ b) then (((n - 2) * ((n - 3) * (n - 4)) : Nat) : Int) else 0) =
      (((n - 1) * ((n - 2) * ((n - 3) * (n - 4))) : Nat) : Int) := by
    intro a
    have hc : (sumFinInt n fun b => if decide (a ≠ b) then (((n - 2) * ((n - 3) * (n - 4)) : Nat) : Int) else 0) =
        (sumFinInt n fun b => (if decide (a ≠ b) then (1 : Int) else 0) * (((n - 2) * ((n - 3) * (n - 4)) : Nat) : Int)) := by
      apply sumFinInt_congr; intro b; cases decide (a ≠ b) <;> simp
    rw [hc, sumFinInt_mul_right, sumFinInt_ne1 a]; simp only [Int.natCast_mul]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => sumFinInt_congr (fun d => h1 a b c d))))]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => h2 a b c)))]
  rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => h3 a b))]
  rw [sumFinInt_congr h4, sumFinInt_const]
  simp only [Int.natCast_mul, Int.mul_assoc]

/-- **Cauchy–Schwarz Lower Bound for a Single Type-4 Rank-1 SOS Vector**:
    `-(M^2) * n*(n-1)*(n-2)*(n-3)*(n-4) ≤ ∑_{dist6} 1_{mask4 = sm} * w(flag4 u) * w(flag4 v)`. -/
theorem sumDist6_rank1_type4 {n : Nat} (H : Hypergraph3 n) (sm : Nat) (t : BTree Int) :
    -((maxAbsTree 6 t * maxAbsTree 6 t : Nat) : Int) *
      ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) ≤
    sumDist6 (fun a b c d u w =>
      if sm == mask4 H a b c d then
        btreeGet 6 t (flag4 H a b c d u) * btreeGet 6 t (flag4 H a b c d w)
      else 0) := by
  let M := maxAbsTree 6 t
  have hinner : ∀ a b c d : Fin n,
      (sumFinInt n fun u => if dist5 a b c d u then -((M * M : Nat) : Int) else 0) ≤
      (sumFinInt n fun u => sumFinInt n fun w =>
        if dist6 a b c d u w then
          (if sm == mask4 H a b c d then
            btreeGet 6 t (flag4 H a b c d u) * btreeGet 6 t (flag4 H a b c d w) else 0)
        else 0) := by
    intro a b c d
    let g (u : Fin n) : Int :=
      if dist5 a b c d u && (sm == mask4 H a b c d) then btreeGet 6 t (flag4 H a b c d u) else 0
    have hsq : 0 ≤ sumFinInt n (fun u => sumFinInt n fun w => g u * g w) :=
      sumFinInt_double_prod_nonneg g
    -- Split double sum into off-diagonal (`u ≠ w`, which is `dist6`!) and diagonal (`u = w`)!
    have hsplit :
        (sumFinInt n fun u => sumFinInt n fun w => g u * g w) =
        (sumFinInt n fun u => sumFinInt n fun w =>
          if dist6 a b c d u w then
            (if sm == mask4 H a b c d then
              btreeGet 6 t (flag4 H a b c d u) * btreeGet 6 t (flag4 H a b c d w) else 0)
          else 0) +
        (sumFinInt n fun u => g u * g u) := by
      have hdiag : ∀ u : Fin n,
          (sumFinInt n fun w => g u * g w) =
          (sumFinInt n fun w =>
            if dist6 a b c d u w then
              (if sm == mask4 H a b c d then
                btreeGet 6 t (flag4 H a b c d u) * btreeGet 6 t (flag4 H a b c d w) else 0)
            else 0) + g u * g u := by
        intro u
        have hite : (sumFinInt n fun w => if w = u then g u * g w else 0) = g u * g u := by
          have hnat : ∀ (f : Fin n → Int), (sumFinInt n fun w => if w = u then f w else 0) = f u := by
            intro f
            cases n with
            | zero => exact Fin.elim0 u
            | succ k =>
              rw [sumFinInt_split u]
              simp only [↓reduceIte]
              have hz : (sumFinInt k fun i => if skipFin u i = u then f (skipFin u i) else 0) = sumFinInt k (fun _ => 0) := by
                apply sumFinInt_congr; intro i; simp [skipFin_ne u i]
              rw [hz, sumFinInt_const, Int.mul_zero, Int.add_zero]
          exact hnat (fun w => g u * g w)
        rw [← hite, ← sumFinInt_add]
        apply sumFinInt_congr; intro w
        by_cases hwu : w = u
        · subst hwu
          have hnd : dist6 a b c d w w = false := by simp [dist6]
          simp [hnd]
        · have huw : u ≠ w := Ne.symm hwu
          simp only [hwu, ↓reduceIte, Int.add_zero]
          dsimp only [g]
          have hd6_iff : dist6 a b c d u w = (dist5 a b c d u && dist5 a b c d w) := by
            rw [dist6_eq_dist5]
            unfold dist5
            cases hd4 : dist4' a b c d <;> simp [huw, Bool.and_assoc]
          rw [hd6_iff]
          cases dist5 a b c d u <;> cases dist5 a b c d w <;> cases (sm == mask4 H a b c d) <;> simp
      rw [sumFinInt_congr hdiag, sumFinInt_add]
    have hdiag_le : (sumFinInt n fun u => g u * g u) ≤
        (sumFinInt n fun u => if dist5 a b c d u then ((M * M : Nat) : Int) else 0) := by
      apply sumFinInt_le_sumFinInt; intro u
      dsimp only [g]
      cases hd5 : dist5 a b c d u
      · simp
      · cases (sm == mask4 H a b c d)
        · simp; exact Int.natCast_nonneg _
        · simp only [Bool.and_true, ↓reduceIte]
          exact int_mul_le_sq_of_natAbs_le
            (btreeGet_natAbs_le_maxAbsTree 6 t _) (btreeGet_natAbs_le_maxAbsTree 6 t _)
    have hneg : (sumFinInt n fun u => if dist5 a b c d u then -((M * M : Nat) : Int) else 0) =
        -(sumFinInt n fun u => if dist5 a b c d u then ((M * M : Nat) : Int) else 0) := by
      have h0 : (sumFinInt n fun u => if dist5 a b c d u then -((M * M : Nat) : Int) else 0) +
          (sumFinInt n fun u => if dist5 a b c d u then ((M * M : Nat) : Int) else 0) = 0 := by
        rw [← sumFinInt_add]
        have hz : (sumFinInt n fun u =>
            (if dist5 a b c d u then -((M * M : Nat) : Int) else 0) +
            (if dist5 a b c d u then ((M * M : Nat) : Int) else 0)) = sumFinInt n (fun _ => 0) := by
          apply sumFinInt_congr; intro u; cases dist5 a b c d u <;> simp <;> omega
        rw [hz, sumFinInt_const, Int.mul_zero]
      omega
    omega
  have hall :
      (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
        sumFinInt n fun d => sumFinInt n fun u => if dist5 a b c d u then -((M * M : Nat) : Int) else 0) ≤
      sumDist6 (fun a b c d u w =>
        if sm == mask4 H a b c d then
          btreeGet 6 t (flag4 H a b c d u) * btreeGet 6 t (flag4 H a b c d w)
        else 0) := by
    unfold sumDist6
    apply sumFinInt_le_sumFinInt; intro a
    apply sumFinInt_le_sumFinInt; intro b
    apply sumFinInt_le_sumFinInt; intro c
    apply sumFinInt_le_sumFinInt; intro d
    exact hinner a b c d
  have hlhs :
      (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
        sumFinInt n fun d => sumFinInt n fun u => if dist5 a b c d u then -((M * M : Nat) : Int) else 0) =
      -((M * M : Nat) : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) := by
    rw [← sumDist5_const_one n, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro a; rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro b; rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro c; rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro d; rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro u; cases dist5 a b c d u <;> simp
  rw [hlhs] at hall
  exact hall

/-- **Cauchy–Schwarz Lower Bound for a Single Type-2 Rank-1 SOS Vector**:
    `-4 * (M^2) * n*(n-1)*(n-2)*(n-3)*(n-3) ≤ ∑_{dist6} w(flag2 a b c d) * w(flag2 a b u w)`. -/
theorem sumDist6_rank1_type2 {n : Nat} (H : Hypergraph3 n) (t : BTree Int) :
    -4 * ((maxAbsTree 4 t * maxAbsTree 4 t : Nat) : Int) *
      ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) ≤
    sumDist6 (fun a b c d u w =>
      btreeGet 4 t (flag2 H a b c d) * btreeGet 4 t (flag2 H a b u w)) := by
  let M := maxAbsTree 4 t
  -- For fixed distinct (a, b), square the double sum over pairs (c, d) with dist4' a b c d!
  have hinner : ∀ a b : Fin n,
      (if decide (a ≠ b) then -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) else 0) ≤
      (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
        if dist6 a b c d u w then
          btreeGet 4 t (flag2 H a b c d) * btreeGet 4 t (flag2 H a b u w) else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hz : (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
          if dist6 a a c d u w then btreeGet 4 t (flag2 H a a c d) * btreeGet 4 t (flag2 H a a u w) else 0) = 0 := by
        have h0 : ∀ c d u w : Fin n, dist6 a a c d u w = false := fun c d u w => by simp [dist6]
        simp only [h0, Bool.false_eq_true, ↓reduceIte, sumFinInt_const, Int.mul_zero]
      rw [hz]; simp
    · simp only [hab, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      let g (c d : Fin n) : Int := if dist4' a b c d then btreeGet 4 t (flag2 H a b c d) else 0
      let S2 : Int := sumFinInt n fun c => sumFinInt n fun d => g c d
      have hsq : 0 ≤ S2 * S2 := int_sq_nonneg S2
      have hexpand : S2 * S2 =
          sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            g c d * g u w := by
        dsimp only [S2]
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro c
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro d
        rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro u
        rw [← sumFinInt_mul_left]
      -- Split g c d * g u w into dist6 part + overlap part (`dist4' a b c d && dist4' a b u w && (c=u ∨ c=v ∨ d=u ∨ d=v)`)!
      have hsplit :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w => g c d * g u w) =
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist6 a b c d u w then btreeGet 4 t (flag2 H a b c d) * btreeGet 4 t (flag2 H a b u w) else 0) +
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && !dist6 a b c d u w then g c d * g u w else 0) := by
        simp only [← sumFinInt_add]
        apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
        apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
        by_cases hd6 : dist6 a b c d u w = true
        · have hd41 : dist4' a b c d = true := by
            unfold dist6 at hd6; unfold dist4' dist3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd6 ⊢
            rcases hd6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, h6⟩, h7⟩, _⟩, _⟩, h10⟩, _⟩, _⟩, _⟩, _⟩, _⟩
            exact ⟨⟨⟨⟨⟨h1, h2⟩, h6⟩, h3⟩, h7⟩, h10⟩
          have hd42 : dist4' a b u w = true := by
            unfold dist6 at hd6; unfold dist4' dist3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd6 ⊢
            rcases hd6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, h4⟩, h5⟩, _⟩, _⟩, h8⟩, h9⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h15⟩
            exact ⟨⟨⟨⟨⟨h1, h4⟩, h8⟩, h5⟩, h9⟩, h15⟩
          simp [g, hd6, hd41, hd42]
        · have hf6 : dist6 a b c d u w = false := by cases h : dist6 a b c d u w <;> simp_all
          simp only [hf6, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Int.zero_add]
          cases h1 : dist4' a b c d <;> cases h2 : dist4' a b u w <;> simp [g, h1, h2]
      -- Bound the overlap sum by 4 * M^2 * (n-2)*(n-3)*(n-3):
      -- Whenever dist4' a b c d && dist4' a b u w && !dist6 a b c d u w, at least one of (c=u, c=w, d=u, d=w) holds.
      have hov_term : ∀ c d u w : Fin n,
          (if dist4' a b c d && dist4' a b u w && !dist6 a b c d u w then g c d * g u w else 0) ≤
          ((M * M : Nat) : Int) * (
            (if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) +
            (if dist4' a b c d && dist4' a b u w && decide (c = w) then (1 : Int) else 0) +
            (if dist4' a b c d && dist4' a b u w && decide (d = u) then (1 : Int) else 0) +
            (if dist4' a b c d && dist4' a b u w && decide (d = w) then (1 : Int) else 0)) := by
        intro c d u w
        have hMnn : (0 : Int) ≤ ((M * M : Nat) : Int) := Int.natCast_nonneg _
        cases h1 : dist4' a b c d
        · simp
        · cases h2 : dist4' a b u w
          · simp
          · cases h6 : dist6 a b c d u w
            · simp only [Bool.true_and, Bool.not_false, ↓reduceIte]
              have hle : g c d * g u w ≤ ((M * M : Nat) : Int) := by
                simp only [g, h1, h2, ↓reduceIte]
                exact int_mul_le_sq_of_natAbs_le
                  (btreeGet_natAbs_le_maxAbsTree 4 t _) (btreeGet_natAbs_le_maxAbsTree 4 t _)
              have hor : c = u ∨ c = w ∨ d = u ∨ d = w := by
                by_cases hcu : c = u; · exact Or.inl hcu
                by_cases hcw : c = w; · exact Or.inr (Or.inl hcw)
                by_cases hdu : d = u; · exact Or.inr (Or.inr (Or.inl hdu))
                by_cases hdw : d = w; · exact Or.inr (Or.inr (Or.inr hdw))
                exfalso
                unfold dist4' dist3 at h1 h2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
                have hd6t : dist6 a b c d u w = true := by
                  unfold dist6
                  simp [h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.2, h2.1.1.1.1.2, h2.1.1.2,
                        h1.1.1.1.2, h1.1.2, h2.1.1.1.2, h2.1.2, h1.2, hcu, hcw, hdu, hdw, h2.2]
                rw [hd6t] at h6; contradiction
              have hge1 : (1 : Int) ≤
                  (if decide (c = u) then (1 : Int) else 0) + (if decide (c = w) then (1 : Int) else 0) +
                  (if decide (d = u) then (1 : Int) else 0) + (if decide (d = w) then (1 : Int) else 0) := by
                have hnn : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
                have hn1 := hnn (decide (c = u))
                have hn2 := hnn (decide (c = w))
                have hn3 := hnn (decide (d = u))
                have hn4 := hnn (decide (d = w))
                rcases hor with rfl | rfl | rfl | rfl <;> simp_all <;> omega
              have hmul : ((M * M : Nat) : Int) * 1 ≤ ((M * M : Nat) : Int) * (
                  (if decide (c = u) then (1 : Int) else 0) + (if decide (c = w) then (1 : Int) else 0) +
                  (if decide (d = u) then (1 : Int) else 0) + (if decide (d = w) then (1 : Int) else 0)) :=
                Int.mul_le_mul_of_nonneg_left hge1 hMnn
              omega
            · simp only [Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              apply Int.mul_nonneg hMnn
              have hnn : ∀ b : Bool, (0 : Int) ≤ if b then 1 else 0 := fun b => by cases b <;> decide
              have hn1 := hnn (decide (c = u))
              have hn2 := hnn (decide (c = w))
              have hn3 := hnn (decide (d = u))
              have hn4 := hnn (decide (d = w))
              omega
      -- Helper: for any fixed `p`, `∑_{c, d, u, w} 1_{dist4' a b c d ∧ dist4' a b u w ∧ (c=u)} = (n-2)*(n-3)*(n-3)`!
      have hcnt_cu :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) =
          (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
        have hstep_w : ∀ c d u : Fin n,
            (sumFinInt n fun w => if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) =
            if dist4' a b c d && decide (c = u) then ((n - 3 : Nat) : Int) else 0 := by
          intro c d u
          by_cases hc : dist4' a b c d && decide (c = u) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨hd4, rfl⟩
            have h4 := hd4; unfold dist4' dist3 at h4
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
            have h3 : dist3 a b c = true := by unfold dist3; simp [h4.1.1.1.1.1, h4.1.1.1.1.2, h4.1.1.1.2]
            have hrew : (sumFinInt n fun w => if dist4' a b c d && dist4' a b c w && decide (c = c) then (1 : Int) else 0) =
                (sumFinInt n fun w => if decide (a ≠ w) && decide (b ≠ w) && decide (c ≠ w) then (1 : Int) else 0) := by
              apply sumFinInt_congr; intro w; rw [hd4]; unfold dist4'; simp [h3]
            rw [hrew, sumFinInt_ne3 a b c h4.1.1.1.1.1 h4.1.1.1.1.2 h4.1.1.1.2]
            simp [hd4]
          · have hf : (dist4' a b c d && decide (c = u)) = false := by
              cases h : dist4' a b c d && decide (c = u) <;> simp_all
            have hz : (sumFinInt n fun w => if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) =
                sumFinInt n (fun _ => 0) := by
              apply sumFinInt_congr; intro w
              cases h1 : dist4' a b c d <;> cases h2 : decide (c = u) <;> simp_all
            rw [hz, sumFinInt_const, Int.mul_zero, hf]; rfl
        have hstep_u : ∀ c d : Fin n,
            (sumFinInt n fun u => if dist4' a b c d && decide (c = u) then ((n - 3 : Nat) : Int) else 0) =
            if dist4' a b c d then ((n - 3 : Nat) : Int) else 0 := by
          intro c d
          cases hd4 : dist4' a b c d
          · have hz : (sumFinInt n fun u => if false && decide (c = u) then ((n - 3 : Nat) : Int) else 0) =
                sumFinInt n (fun _ => 0) := by apply sumFinInt_congr; intro u; simp
            rw [hz, sumFinInt_const, Int.mul_zero]; rfl
          · have hite : ∀ v : Int, (sumFinInt n fun u => if u = c then v else 0) = v := by
              intro v
              cases n with
              | zero => exact Fin.elim0 c
              | succ k =>
                rw [sumFinInt_split c]; simp only [↓reduceIte]
                have hz : (sumFinInt k fun i => if skipFin c i = c then v else 0) = sumFinInt k (fun _ => 0) := by
                  apply sumFinInt_congr; intro i; simp [skipFin_ne c i]
                rw [hz, sumFinInt_const, Int.mul_zero, Int.add_zero]
            have hc : (sumFinInt n fun u => if true && decide (c = u) then ((n - 3 : Nat) : Int) else 0) =
                (sumFinInt n fun u => if u = c then ((n - 3 : Nat) : Int) else 0) := by
              apply sumFinInt_congr; intro u
              by_cases hu : u = c; · subst hu; simp
              · simp [hu, Ne.symm hu]
            rw [hc, hite]; rfl
        have hstep_d : ∀ c : Fin n,
            (sumFinInt n fun d => if dist4' a b c d then ((n - 3 : Nat) : Int) else 0) =
            if decide (a ≠ c) && decide (b ≠ c) then (((n - 3) * (n - 3) : Nat) : Int) else 0 := by
          intro c
          by_cases h3 : decide (a ≠ c) && decide (b ≠ c) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
            have hd3 : dist3 a b c = true := by unfold dist3; simp [hab, h3.1, h3.2]
            have hc : (sumFinInt n fun d => if dist4' a b c d then ((n - 3 : Nat) : Int) else 0) =
                (sumFinInt n fun d => (if decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d) then (1 : Int) else 0) * ((n - 3 : Nat) : Int)) := by
              apply sumFinInt_congr; intro d; unfold dist4'; rw [hd3]; simp only [Bool.true_and]
              cases (decide (a ≠ d) && decide (b ≠ d) && decide (c ≠ d)) <;> simp
            rw [hc, sumFinInt_mul_right, sumFinInt_ne3 a b c hab h3.1 h3.2, Int.natCast_mul]
            simp [h3.1, h3.2]
          · have hf : (decide (a ≠ c) && decide (b ≠ c)) = false := by
              cases h : decide (a ≠ c) && decide (b ≠ c) <;> simp_all
            have hd3 : dist3 a b c = false := by
              unfold dist3
              simp only [hab, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
              exact hf
            have hz : (sumFinInt n fun d => if dist4' a b c d then ((n - 3 : Nat) : Int) else 0) =
                sumFinInt n (fun _ => 0) := by apply sumFinInt_congr; intro d; unfold dist4'; rw [hd3]; simp
            rw [hz, sumFinInt_const, Int.mul_zero, hf]; rfl
        rw [sumFinInt_congr (fun c => sumFinInt_congr (fun d => sumFinInt_congr (fun u => hstep_w c d u)))]
        rw [sumFinInt_congr (fun c => sumFinInt_congr (fun d => hstep_u c d))]
        rw [sumFinInt_congr hstep_d]
        have hc : (sumFinInt n fun c => if decide (a ≠ c) && decide (b ≠ c) then (((n - 3) * (n - 3) : Nat) : Int) else 0) =
            (sumFinInt n fun c => (if decide (a ≠ c) && decide (b ≠ c) then (1 : Int) else 0) * (((n - 3) * (n - 3) : Nat) : Int)) := by
          apply sumFinInt_congr; intro c; cases (decide (a ≠ c) && decide (b ≠ c)) <;> simp
        rw [hc, sumFinInt_mul_right, sumFinInt_ne2 a b hab]
        simp only [Int.natCast_mul, Int.mul_assoc]
      -- By symmetry (swapping c↔d and/or u↔w), all 4 overlap sums equal hcnt_cu.
      have hd4_sym : ∀ x y : Fin n, dist4' a b y x = dist4' a b x y := by
        intro x y; unfold dist4' dist3
        by_cases h1 : a = b; · subst h1; simp
        by_cases h2 : a = x; · subst h2; simp
        by_cases h3 : a = y; · subst h3; simp
        by_cases h4 : b = x; · subst h4; simp
        by_cases h5 : b = y; · subst h5; simp
        by_cases h6 : x = y; · subst h6; simp
        simp [h1, h2, h3, h4, h5, h6, Ne.symm h6]
      have hcnt_cw :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && decide (c = w) then (1 : Int) else 0) =
          (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
        rw [← hcnt_cu]
        apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
        rw [hd4_sym u w]
      have hcnt_du :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && decide (d = u) then (1 : Int) else 0) =
          (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
        rw [← hcnt_cu]
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
        apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
        rw [hd4_sym c d]
      have hcnt_dw :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && decide (d = w) then (1 : Int) else 0) =
          (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
        rw [← hcnt_cw]
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
        apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
        rw [hd4_sym c d]
      have hov_le :
          (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
            if dist4' a b c d && dist4' a b u w && !dist6 a b c d u w then g c d * g u w else 0) ≤
          4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
        have hsum_le := sumFinInt_le_sumFinInt (fun c => sumFinInt_le_sumFinInt (fun d =>
          sumFinInt_le_sumFinInt (fun u => sumFinInt_le_sumFinInt (fun w => hov_term c d u w))))
        have hpull :
            (sumFinInt n fun c => sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
              ((M * M : Nat) : Int) * (
                (if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (c = w) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = w) then (1 : Int) else 0))) =
            4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
          have hm1 : ∀ c d u : Fin n,
              (sumFinInt n fun w => ((M * M : Nat) : Int) * (
                (if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (c = w) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = w) then (1 : Int) else 0))) =
              ((M * M : Nat) : Int) * (sumFinInt n fun w =>
                (if dist4' a b c d && dist4' a b u w && decide (c = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (c = w) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = u) then (1 : Int) else 0) +
                (if dist4' a b c d && dist4' a b u w && decide (d = w) then (1 : Int) else 0)) :=
            fun c d u => sumFinInt_mul_left _ _
          rw [sumFinInt_congr (fun c => sumFinInt_congr (fun d => sumFinInt_congr (fun u => hm1 c d u)))]
          rw [sumFinInt_congr (fun c => sumFinInt_congr (fun d => sumFinInt_mul_left _ _))]
          rw [sumFinInt_congr (fun c => sumFinInt_mul_left _ _)]
          rw [sumFinInt_mul_left]
          simp only [sumFinInt_add]
          rw [hcnt_cu, hcnt_cw, hcnt_du, hcnt_dw]
          have h4 : (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) +
                    (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) +
                    (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) +
                    (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) =
                    4 * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by omega
          rw [h4, Int.mul_left_comm, ← Int.mul_assoc]
        omega
      have hneg : -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) =
          -(4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int)) := by
        have h4 : (-4 : Int) = -(4 : Int) := rfl
        rw [h4, Int.neg_mul, Int.neg_mul]
      rw [hneg]
      omega
  have hall :
      (sumFinInt n fun a => sumFinInt n fun b =>
        if decide (a ≠ b) then -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) else 0) ≤
      sumDist6 (fun a b c d u w => btreeGet 4 t (flag2 H a b c d) * btreeGet 4 t (flag2 H a b u w)) := by
    unfold sumDist6
    apply sumFinInt_le_sumFinInt; intro a
    apply sumFinInt_le_sumFinInt; intro b
    exact hinner a b
  have hlhs :
      (sumFinInt n fun a => sumFinInt n fun b =>
        if decide (a ≠ b) then -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) else 0) =
      -4 * ((M * M : Nat) : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
    have hrow : ∀ a : Fin n,
        (sumFinInt n fun b =>
          if decide (a ≠ b) then -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) else 0) =
        ((n - 1 : Nat) : Int) * (-4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int)) := by
      intro a
      have hc : (sumFinInt n fun b =>
            if decide (a ≠ b) then -4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int) else 0) =
          (sumFinInt n fun b => (if decide (a ≠ b) then (1 : Int) else 0) *
            (-4 * ((M * M : Nat) : Int) * (((n - 2) * (n - 3) * (n - 3) : Nat) : Int))) := by
        apply sumFinInt_congr; intro b; cases decide (a ≠ b) <;> simp
      rw [hc, sumFinInt_mul_right, sumFinInt_ne1 a]
    rw [sumFinInt_congr hrow, sumFinInt_const]
    simp only [Int.natCast_mul]
    rw [Int.mul_left_comm ((n - 1 : Nat) : Int) (-4 * ((M : Int) * (M : Int))),
        Int.mul_left_comm (n : Int) (-4 * ((M : Int) * (M : Int)))]
    congr 1
    simp only [Int.mul_assoc]
  rw [hlhs] at hall
  exact hall

/-- Cauchy–Schwarz lower bound summed over an entire type-4 rank-1 list `W4`. -/
theorem sumDist6_q4FromW {n : Nat} (H : Hypergraph3 n) (W4 : List (Nat × BTree Int)) :
    -(err4W W4 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) ≤
    sumDist6 (fun a b c d u w => q4FromW W4 (mask4 H a b c d) (flag4 H a b c d u) (flag4 H a b c d w)) := by
  induction W4 with
  | nil =>
    have hz : sumDist6 (n := n) (fun a b c d u w => q4FromW [] (mask4 H a b c d) (flag4 H a b c d u) (flag4 H a b c d w)) = 0 := by
      unfold sumDist6 q4FromW
      simp only [ite_self, sumFinInt_const, Int.mul_zero]
    rw [hz]; simp [err4W]
  | cons hd rest ih =>
    rcases hd with ⟨sm, t⟩
    simp only [q4FromW, err4W]
    rw [sumDist6_add]
    have h1 := sumDist6_rank1_type4 H sm t
    have hadd : -(((maxAbsTree 6 t * maxAbsTree 6 t + err4W rest : Nat) : Int)) *
        ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) =
        -((maxAbsTree 6 t * maxAbsTree 6 t : Nat) : Int) *
          ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) +
        -(err4W rest : Int) *
          ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) := by
      have hcast : ((maxAbsTree 6 t * maxAbsTree 6 t + err4W rest : Nat) : Int) =
          ((maxAbsTree 6 t * maxAbsTree 6 t : Nat) : Int) + (err4W rest : Int) := Int.natCast_add _ _
      rw [hcast, Int.neg_add, Int.add_mul]
    omega

/-- Cauchy–Schwarz lower bound summed over an entire type-2 rank-1 list `W2`. -/
theorem sumDist6_q2FromW {n : Nat} (H : Hypergraph3 n) (W2 : List (BTree Int)) :
    -4 * (err2W W2 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) ≤
    sumDist6 (fun a b c d u w => q2FromW W2 (flag2 H a b c d) (flag2 H a b u w)) := by
  induction W2 with
  | nil =>
    have hz : sumDist6 (n := n) (fun a b c d u w => q2FromW [] (flag2 H a b c d) (flag2 H a b u w)) = 0 := by
      unfold sumDist6 q2FromW
      simp only [ite_self, sumFinInt_const, Int.mul_zero]
    rw [hz]; simp [err2W]
  | cons t rest ih =>
    simp only [q2FromW, err2W]
    rw [sumDist6_add]
    have h1 := sumDist6_rank1_type2 H t
    have hadd : -4 * (((maxAbsTree 4 t * maxAbsTree 4 t + err2W rest : Nat) : Int)) *
        ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) =
        -4 * ((maxAbsTree 4 t * maxAbsTree 4 t : Nat) : Int) *
          ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) +
        -4 * (err2W rest : Int) *
          ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) := by
      have hcast : ((maxAbsTree 4 t * maxAbsTree 4 t + err2W rest : Nat) : Int) =
          ((maxAbsTree 4 t * maxAbsTree 4 t : Nat) : Int) + (err2W rest : Int) := Int.natCast_add _ _
      rw [hcast, Int.mul_add, Int.add_mul]
    omega

/-! ### `S_6` Permutation Averaging of `sumDist6` via 5 Adjacent Swaps -/

private theorem dist6_swap01 {n : Nat} (a b c d u w : Fin n) :
    dist6 b a c d u w = dist6 a b c d u w := by
  apply Bool.eq_iff_iff.mpr; unfold dist6; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Ne.symm h1,h6⟩,h7⟩,h8⟩,h9⟩,h2⟩,h3⟩,h4⟩,h5⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Ne.symm h1,h6⟩,h7⟩,h8⟩,h9⟩,h2⟩,h3⟩,h4⟩,h5⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩

private theorem dist6_swap12 {n : Nat} (a b c d u w : Fin n) :
    dist6 a c b d u w = dist6 a b c d u w := by
  apply Bool.eq_iff_iff.mpr; unfold dist6; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,h1⟩,h3⟩,h4⟩,h5⟩,Ne.symm h6⟩,h10⟩,h11⟩,h12⟩,h7⟩,h8⟩,h9⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,h1⟩,h3⟩,h4⟩,h5⟩,Ne.symm h6⟩,h10⟩,h11⟩,h12⟩,h7⟩,h8⟩,h9⟩,h13⟩,h14⟩,h15⟩

private theorem dist6_swap23 {n : Nat} (a b c d u w : Fin n) :
    dist6 a b d c u w = dist6 a b c d u w := by
  apply Bool.eq_iff_iff.mpr; unfold dist6; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h3⟩,h2⟩,h4⟩,h5⟩,h7⟩,h6⟩,h8⟩,h9⟩,Ne.symm h10⟩,h13⟩,h14⟩,h11⟩,h12⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h3⟩,h2⟩,h4⟩,h5⟩,h7⟩,h6⟩,h8⟩,h9⟩,Ne.symm h10⟩,h13⟩,h14⟩,h11⟩,h12⟩,h15⟩

private theorem dist6_swap34 {n : Nat} (a b c d u w : Fin n) :
    dist6 a b c u d w = dist6 a b c d u w := by
  apply Bool.eq_iff_iff.mpr; unfold dist6; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h4⟩,h3⟩,h5⟩,h6⟩,h8⟩,h7⟩,h9⟩,h11⟩,h10⟩,h12⟩,Ne.symm h13⟩,h15⟩,h14⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h4⟩,h3⟩,h5⟩,h6⟩,h8⟩,h7⟩,h9⟩,h11⟩,h10⟩,h12⟩,Ne.symm h13⟩,h15⟩,h14⟩

private theorem dist6_swap45 {n : Nat} (a b c d u w : Fin n) :
    dist6 a b c d w u = dist6 a b c d u w := by
  apply Bool.eq_iff_iff.mpr; unfold dist6; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h5⟩,h4⟩,h6⟩,h7⟩,h9⟩,h8⟩,h10⟩,h12⟩,h11⟩,h14⟩,h13⟩,Ne.symm h15⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h5⟩,h4⟩,h6⟩,h7⟩,h9⟩,h8⟩,h10⟩,h12⟩,h11⟩,h14⟩,h13⟩,Ne.symm h15⟩

private theorem sumDist6_swap01 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f b a c d u w) = sumDist6 f := by
  unfold sumDist6; rw [sumFinInt_swap]
  apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
  apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
  apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
  rw [dist6_swap01]

private theorem sumDist6_swap12 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f a c b d u w) = sumDist6 f := by
  unfold sumDist6
  apply sumFinInt_congr; intro a; rw [sumFinInt_swap]
  apply sumFinInt_congr; intro b; apply sumFinInt_congr; intro c
  apply sumFinInt_congr; intro d; apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
  rw [dist6_swap12]

private theorem sumDist6_swap23 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f a b d c u w) = sumDist6 f := by
  unfold sumDist6
  apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b; rw [sumFinInt_swap]
  apply sumFinInt_congr; intro c; apply sumFinInt_congr; intro d
  apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
  rw [dist6_swap23]

private theorem sumDist6_swap34 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f a b c u d w) = sumDist6 f := by
  unfold sumDist6
  apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b; apply sumFinInt_congr; intro c
  rw [sumFinInt_swap]
  apply sumFinInt_congr; intro d; apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
  rw [dist6_swap34]

private theorem sumDist6_swap45 {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumDist6 (fun a b c d u w => f a b c d w u) = sumDist6 f := by
  unfold sumDist6
  apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b; apply sumFinInt_congr; intro c
  apply sumFinInt_congr; intro d; rw [sumFinInt_swap]
  apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro w
  rw [dist6_swap45]

private def swap01 : Fin 6 → Fin 6 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | k => k
private def swap12 : Fin 6 → Fin 6 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | k => k
private def swap23 : Fin 6 → Fin 6 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2 | k => k
private def swap34 : Fin 6 → Fin 6 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 3 | k => k
private def swap45 : Fin 6 → Fin 6 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | k => k

private theorem swap01_inv : ∀ x : Fin 6, swap01 (swap01 x) = x := by decide
private theorem swap12_inv : ∀ x : Fin 6, swap12 (swap12 x) = x := by decide
private theorem swap23_inv : ∀ x : Fin 6, swap23 (swap23 x) = x := by decide
private theorem swap34_inv : ∀ x : Fin 6, swap34 (swap34 x) = x := by decide
private theorem swap45_inv : ∀ x : Fin 6, swap45 (swap45 x) = x := by decide

private theorem dist6_map_inv (s : Fin 6 → Fin 6) (hs : ∀ x, s (s x) = x)
    {a b c d u w : Fin 6} (h : dist6 a b c d u w = true) :
    dist6 (s a) (s b) (s c) (s d) (s u) (s w) = true := by
  have hinj : ∀ {x y : Fin 6}, s x = s y → x = y := fun hxy => by
    have := congrArg s hxy; rwa [hs, hs] at this
  unfold dist6 at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun e => h1 (hinj e), fun e => h2 (hinj e)⟩, fun e => h3 (hinj e)⟩,
    fun e => h4 (hinj e)⟩, fun e => h5 (hinj e)⟩, fun e => h6 (hinj e)⟩, fun e => h7 (hinj e)⟩,
    fun e => h8 (hinj e)⟩, fun e => h9 (hinj e)⟩, fun e => h10 (hinj e)⟩, fun e => h11 (hinj e)⟩,
    fun e => h12 (hinj e)⟩, fun e => h13 (hinj e)⟩, fun e => h14 (hinj e)⟩, fun e => h15 (hinj e)⟩

private theorem fin6_cases : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide

private theorem dist6_arg_eq {a a' b b' c c' d d' u u' w w' : Fin 6}
    (h : dist6 a b c d u w = true)
    (ha : a = a' := by rfl) (hb : b = b' := by rfl) (hc : c = c' := by rfl)
    (hd : d = d' := by rfl) (hu : u = u' := by rfl) (hw : w = w' := by rfl) :
    dist6 a' b' c' d' u' w' = true := by
  subst ha hb hc hd hu hw; exact h

private theorem perm6_invariant_of_adj_swaps
    (E : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int)
    (e01 : ∀ j0 j1 j2 j3 j4 j5, E (swap01 j0) (swap01 j1) (swap01 j2) (swap01 j3) (swap01 j4) (swap01 j5) = E j0 j1 j2 j3 j4 j5)
    (e12 : ∀ j0 j1 j2 j3 j4 j5, E (swap12 j0) (swap12 j1) (swap12 j2) (swap12 j3) (swap12 j4) (swap12 j5) = E j0 j1 j2 j3 j4 j5)
    (e23 : ∀ j0 j1 j2 j3 j4 j5, E (swap23 j0) (swap23 j1) (swap23 j2) (swap23 j3) (swap23 j4) (swap23 j5) = E j0 j1 j2 j3 j4 j5)
    (e34 : ∀ j0 j1 j2 j3 j4 j5, E (swap34 j0) (swap34 j1) (swap34 j2) (swap34 j3) (swap34 j4) (swap34 j5) = E j0 j1 j2 j3 j4 j5)
    (e45 : ∀ j0 j1 j2 j3 j4 j5, E (swap45 j0) (swap45 j1) (swap45 j2) (swap45 j3) (swap45 j4) (swap45 j5) = E j0 j1 j2 j3 j4 j5)
    (j0 j1 j2 j3 j4 j5 : Fin 6) (h1 : dist6 j0 j1 j2 j3 j4 j5 = true) :
    E j0 j1 j2 j3 j4 j5 = E 0 1 2 3 4 5 := by
  have stage5 : ∀ k4 k5 : Fin 6, dist6 0 1 2 3 k4 k5 = true → E 0 1 2 3 k4 k5 = E 0 1 2 3 4 5 := by
    intro k4 k5 h5
    have hcases : (k4 = 4 ∧ k5 = 5) ∨ (k4 = 5 ∧ k5 = 4) := by revert k4 k5 h5; decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (e45 0 1 2 3 5 4).symm
  have stage4 : ∀ k3 k4 k5 : Fin 6, dist6 0 1 2 k3 k4 k5 = true → E 0 1 2 k3 k4 k5 = E 0 1 2 3 4 5 := by
    intro k3 k4 k5 h4
    rcases fin6_cases k3 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [dist6] at h4
    · simp [dist6] at h4
    · simp [dist6] at h4
    · exact stage5 k4 k5 h4
    · exact (e34 0 1 2 4 k4 k5).symm.trans
        (stage5 (swap34 k4) (swap34 k5) (dist6_arg_eq (dist6_map_inv swap34 swap34_inv h4)))
    · exact (e45 0 1 2 5 k4 k5).symm.trans
        ((e34 0 1 2 4 (swap45 k4) (swap45 k5)).symm.trans
          (stage5 (swap34 (swap45 k4)) (swap34 (swap45 k5))
            (dist6_arg_eq (dist6_map_inv swap34 swap34_inv (dist6_map_inv swap45 swap45_inv h4)))))
  have stage3 : ∀ k2 k3 k4 k5 : Fin 6, dist6 0 1 k2 k3 k4 k5 = true → E 0 1 k2 k3 k4 k5 = E 0 1 2 3 4 5 := by
    intro k2 k3 k4 k5 h3
    rcases fin6_cases k2 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [dist6] at h3
    · simp [dist6] at h3
    · exact stage4 k3 k4 k5 h3
    · exact (e23 0 1 3 k3 k4 k5).symm.trans
        (stage4 (swap23 k3) (swap23 k4) (swap23 k5) (dist6_arg_eq (dist6_map_inv swap23 swap23_inv h3)))
    · exact (e34 0 1 4 k3 k4 k5).symm.trans
        ((e23 0 1 3 (swap34 k3) (swap34 k4) (swap34 k5)).symm.trans
          (stage4 (swap23 (swap34 k3)) (swap23 (swap34 k4)) (swap23 (swap34 k5))
            (dist6_arg_eq (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv h3)))))
    · exact (e45 0 1 5 k3 k4 k5).symm.trans
        ((e34 0 1 4 (swap45 k3) (swap45 k4) (swap45 k5)).symm.trans
          ((e23 0 1 3 (swap34 (swap45 k3)) (swap34 (swap45 k4)) (swap34 (swap45 k5))).symm.trans
            (stage4 (swap23 (swap34 (swap45 k3))) (swap23 (swap34 (swap45 k4))) (swap23 (swap34 (swap45 k5)))
              (dist6_arg_eq (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv (dist6_map_inv swap45 swap45_inv h3)))))))
  have stage2 : ∀ k1 k2 k3 k4 k5 : Fin 6, dist6 0 k1 k2 k3 k4 k5 = true → E 0 k1 k2 k3 k4 k5 = E 0 1 2 3 4 5 := by
    intro k1 k2 k3 k4 k5 h2
    rcases fin6_cases k1 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [dist6] at h2
    · exact stage3 k2 k3 k4 k5 h2
    · exact (e12 0 2 k2 k3 k4 k5).symm.trans
        (stage3 (swap12 k2) (swap12 k3) (swap12 k4) (swap12 k5) (dist6_arg_eq (dist6_map_inv swap12 swap12_inv h2)))
    · exact (e23 0 3 k2 k3 k4 k5).symm.trans
        ((e12 0 2 (swap23 k2) (swap23 k3) (swap23 k4) (swap23 k5)).symm.trans
          (stage3 (swap12 (swap23 k2)) (swap12 (swap23 k3)) (swap12 (swap23 k4)) (swap12 (swap23 k5))
            (dist6_arg_eq (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv h2)))))
    · exact (e34 0 4 k2 k3 k4 k5).symm.trans
        ((e23 0 3 (swap34 k2) (swap34 k3) (swap34 k4) (swap34 k5)).symm.trans
          ((e12 0 2 (swap23 (swap34 k2)) (swap23 (swap34 k3)) (swap23 (swap34 k4)) (swap23 (swap34 k5))).symm.trans
            (stage3 (swap12 (swap23 (swap34 k2))) (swap12 (swap23 (swap34 k3))) (swap12 (swap23 (swap34 k4))) (swap12 (swap23 (swap34 k5)))
              (dist6_arg_eq (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv h2)))))))
    · exact (e45 0 5 k2 k3 k4 k5).symm.trans
        ((e34 0 4 (swap45 k2) (swap45 k3) (swap45 k4) (swap45 k5)).symm.trans
          ((e23 0 3 (swap34 (swap45 k2)) (swap34 (swap45 k3)) (swap34 (swap45 k4)) (swap34 (swap45 k5))).symm.trans
            ((e12 0 2 (swap23 (swap34 (swap45 k2))) (swap23 (swap34 (swap45 k3))) (swap23 (swap34 (swap45 k4))) (swap23 (swap34 (swap45 k5)))).symm.trans
              (stage3 (swap12 (swap23 (swap34 (swap45 k2)))) (swap12 (swap23 (swap34 (swap45 k3)))) (swap12 (swap23 (swap34 (swap45 k4)))) (swap12 (swap23 (swap34 (swap45 k5))))
                (dist6_arg_eq (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv (dist6_map_inv swap45 swap45_inv h2)))))))))
  rcases fin6_cases j0 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact stage2 j1 j2 j3 j4 j5 h1
  · exact (e01 1 j1 j2 j3 j4 j5).symm.trans
      (stage2 (swap01 j1) (swap01 j2) (swap01 j3) (swap01 j4) (swap01 j5) (dist6_arg_eq (dist6_map_inv swap01 swap01_inv h1)))
  · exact (e12 2 j1 j2 j3 j4 j5).symm.trans
      ((e01 1 (swap12 j1) (swap12 j2) (swap12 j3) (swap12 j4) (swap12 j5)).symm.trans
        (stage2 (swap01 (swap12 j1)) (swap01 (swap12 j2)) (swap01 (swap12 j3)) (swap01 (swap12 j4)) (swap01 (swap12 j5))
          (dist6_arg_eq (dist6_map_inv swap01 swap01_inv (dist6_map_inv swap12 swap12_inv h1)))))
  · exact (e23 3 j1 j2 j3 j4 j5).symm.trans
      ((e12 2 (swap23 j1) (swap23 j2) (swap23 j3) (swap23 j4) (swap23 j5)).symm.trans
        ((e01 1 (swap12 (swap23 j1)) (swap12 (swap23 j2)) (swap12 (swap23 j3)) (swap12 (swap23 j4)) (swap12 (swap23 j5))).symm.trans
          (stage2 (swap01 (swap12 (swap23 j1))) (swap01 (swap12 (swap23 j2))) (swap01 (swap12 (swap23 j3))) (swap01 (swap12 (swap23 j4))) (swap01 (swap12 (swap23 j5)))
            (dist6_arg_eq (dist6_map_inv swap01 swap01_inv (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv h1)))))))
  · exact (e34 4 j1 j2 j3 j4 j5).symm.trans
      ((e23 3 (swap34 j1) (swap34 j2) (swap34 j3) (swap34 j4) (swap34 j5)).symm.trans
        ((e12 2 (swap23 (swap34 j1)) (swap23 (swap34 j2)) (swap23 (swap34 j3)) (swap23 (swap34 j4)) (swap23 (swap34 j5))).symm.trans
          ((e01 1 (swap12 (swap23 (swap34 j1))) (swap12 (swap23 (swap34 j2))) (swap12 (swap23 (swap34 j3))) (swap12 (swap23 (swap34 j4))) (swap12 (swap23 (swap34 j5)))).symm.trans
            (stage2 (swap01 (swap12 (swap23 (swap34 j1)))) (swap01 (swap12 (swap23 (swap34 j2)))) (swap01 (swap12 (swap23 (swap34 j3)))) (swap01 (swap12 (swap23 (swap34 j4)))) (swap01 (swap12 (swap23 (swap34 j5))))
              (dist6_arg_eq (dist6_map_inv swap01 swap01_inv (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv h1)))))))))
  · exact (e45 5 j1 j2 j3 j4 j5).symm.trans
      ((e34 4 (swap45 j1) (swap45 j2) (swap45 j3) (swap45 j4) (swap45 j5)).symm.trans
        ((e23 3 (swap34 (swap45 j1)) (swap34 (swap45 j2)) (swap34 (swap45 j3)) (swap34 (swap45 j4)) (swap34 (swap45 j5))).symm.trans
          ((e12 2 (swap23 (swap34 (swap45 j1))) (swap23 (swap34 (swap45 j2))) (swap23 (swap34 (swap45 j3))) (swap23 (swap34 (swap45 j4))) (swap23 (swap34 (swap45 j5)))).symm.trans
            ((e01 1 (swap12 (swap23 (swap34 (swap45 j1)))) (swap12 (swap23 (swap34 (swap45 j2)))) (swap12 (swap23 (swap34 (swap45 j3)))) (swap12 (swap23 (swap34 (swap45 j4)))) (swap12 (swap23 (swap34 (swap45 j5))))).symm.trans
              (stage2 (swap01 (swap12 (swap23 (swap34 (swap45 j1))))) (swap01 (swap12 (swap23 (swap34 (swap45 j2))))) (swap01 (swap12 (swap23 (swap34 (swap45 j3))))) (swap01 (swap12 (swap23 (swap34 (swap45 j4))))) (swap01 (swap12 (swap23 (swap34 (swap45 j5)))))
                (dist6_arg_eq (dist6_map_inv swap01 swap01_inv (dist6_map_inv swap12 swap12_inv (dist6_map_inv swap23 swap23_inv (dist6_map_inv swap34 swap34_inv (dist6_map_inv swap45 swap45_inv h1)))))))))))

/-- Full `S_6` reindexing invariance of `sumDist6` for ANY `n : Nat` and ANY 6-ary `f`,
    proved in 5 selection-sort stages using only the 5 adjacent swaps. -/
theorem sumDist6_reindex {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int)
    (i0 i1 i2 i3 i4 i5 : Fin 6) (hd : dist6 i0 i1 i2 i3 i4 i5 = true) :
    sumDist6 (fun a b c d u w =>
      f (vec6 a b c d u w i0) (vec6 a b c d u w i1) (vec6 a b c d u w i2)
        (vec6 a b c d u w i3) (vec6 a b c d u w i4) (vec6 a b c d u w i5)) =
    sumDist6 f := by
  have hv01 : ∀ (a b c d u w : Fin n) (k : Fin 6), vec6 b a c d u w k = vec6 a b c d u w (swap01 k) := by
    intro a b c d u w k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hv12 : ∀ (a b c d u w : Fin n) (k : Fin 6), vec6 a c b d u w k = vec6 a b c d u w (swap12 k) := by
    intro a b c d u w k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hv23 : ∀ (a b c d u w : Fin n) (k : Fin 6), vec6 a b d c u w k = vec6 a b c d u w (swap23 k) := by
    intro a b c d u w k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hv34 : ∀ (a b c d u w : Fin n) (k : Fin 6), vec6 a b c u d w k = vec6 a b c d u w (swap34 k) := by
    intro a b c d u w k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hv45 : ∀ (a b c d u w : Fin n) (k : Fin 6), vec6 a b c d w u k = vec6 a b c d u w (swap45 k) := by
    intro a b c d u w k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  let evalIdx (j0 j1 j2 j3 j4 j5 : Fin 6) : Int :=
    sumDist6 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))
  have h01 : ∀ j0 j1 j2 j3 j4 j5, evalIdx (swap01 j0) (swap01 j1) (swap01 j2) (swap01 j3) (swap01 j4) (swap01 j5) = evalIdx j0 j1 j2 j3 j4 j5 := by
    intro j0 j1 j2 j3 j4 j5; dsimp only [evalIdx]
    rw [← sumDist6_swap01 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))]
    apply sumDist6_congr; intro a b c d u w _
    exact (congr (congr (congr (congr (congr (congrArg f (hv01 a b c d u w j0)) (hv01 a b c d u w j1))
      (hv01 a b c d u w j2)) (hv01 a b c d u w j3)) (hv01 a b c d u w j4)) (hv01 a b c d u w j5)).symm
  have h12 : ∀ j0 j1 j2 j3 j4 j5, evalIdx (swap12 j0) (swap12 j1) (swap12 j2) (swap12 j3) (swap12 j4) (swap12 j5) = evalIdx j0 j1 j2 j3 j4 j5 := by
    intro j0 j1 j2 j3 j4 j5; dsimp only [evalIdx]
    rw [← sumDist6_swap12 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))]
    apply sumDist6_congr; intro a b c d u w _
    exact (congr (congr (congr (congr (congr (congrArg f (hv12 a b c d u w j0)) (hv12 a b c d u w j1))
      (hv12 a b c d u w j2)) (hv12 a b c d u w j3)) (hv12 a b c d u w j4)) (hv12 a b c d u w j5)).symm
  have h23 : ∀ j0 j1 j2 j3 j4 j5, evalIdx (swap23 j0) (swap23 j1) (swap23 j2) (swap23 j3) (swap23 j4) (swap23 j5) = evalIdx j0 j1 j2 j3 j4 j5 := by
    intro j0 j1 j2 j3 j4 j5; dsimp only [evalIdx]
    rw [← sumDist6_swap23 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))]
    apply sumDist6_congr; intro a b c d u w _
    exact (congr (congr (congr (congr (congr (congrArg f (hv23 a b c d u w j0)) (hv23 a b c d u w j1))
      (hv23 a b c d u w j2)) (hv23 a b c d u w j3)) (hv23 a b c d u w j4)) (hv23 a b c d u w j5)).symm
  have h34 : ∀ j0 j1 j2 j3 j4 j5, evalIdx (swap34 j0) (swap34 j1) (swap34 j2) (swap34 j3) (swap34 j4) (swap34 j5) = evalIdx j0 j1 j2 j3 j4 j5 := by
    intro j0 j1 j2 j3 j4 j5; dsimp only [evalIdx]
    rw [← sumDist6_swap34 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))]
    apply sumDist6_congr; intro a b c d u w _
    exact (congr (congr (congr (congr (congr (congrArg f (hv34 a b c d u w j0)) (hv34 a b c d u w j1))
      (hv34 a b c d u w j2)) (hv34 a b c d u w j3)) (hv34 a b c d u w j4)) (hv34 a b c d u w j5)).symm
  have h45 : ∀ j0 j1 j2 j3 j4 j5, evalIdx (swap45 j0) (swap45 j1) (swap45 j2) (swap45 j3) (swap45 j4) (swap45 j5) = evalIdx j0 j1 j2 j3 j4 j5 := by
    intro j0 j1 j2 j3 j4 j5; dsimp only [evalIdx]
    rw [← sumDist6_swap45 (fun a b c d u w =>
      f (vec6 a b c d u w j0) (vec6 a b c d u w j1) (vec6 a b c d u w j2)
        (vec6 a b c d u w j3) (vec6 a b c d u w j4) (vec6 a b c d u w j5))]
    apply sumDist6_congr; intro a b c d u w _
    exact (congr (congr (congr (congr (congr (congrArg f (hv45 a b c d u w j0)) (hv45 a b c d u w j1))
      (hv45 a b c d u w j2)) (hv45 a b c d u w j3)) (hv45 a b c d u w j4)) (hv45 a b c d u w j5)).symm
  exact perm6_invariant_of_adj_swaps evalIdx h01 h12 h23 h34 h45 i0 i1 i2 i3 i4 i5 hd

/-- Permutation averaging identity: summing `evalCert6Raw` over all ordered distinct 6-tuples
    in `H` equals `720 * sumDist6 (tupleVal H)`. -/
theorem sumDist6_perm_avg {n : Nat} (S : Nat) (Q4 : Nat → Nat → Nat → Int) (Q2 : Nat → Nat → Int)
    (H : Hypergraph3 n) :
    sumDist6 (fun a b c d u w => evalCert6Raw S Q4 Q2 (H.pull (vec6 a b c d u w))) =
    720 * sumDist6 (tupleVal S Q4 Q2 H) := by
  have hswap6 : ∀ (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n →
                       Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int),
      sumDist6 (n := n) (fun a b c d u w => sumDist6 (n := 6) (fun i0 i1 i2 i3 i4 i5 => F a b c d u w i0 i1 i2 i3 i4 i5)) =
      sumDist6 (n := 6) (fun i0 i1 i2 i3 i4 i5 => sumDist6 (n := n) (fun a b c d u w => F a b c d u w i0 i1 i2 i3 i4 i5)) := by
    intro F
    have h1 : ∀ (G : Fin n → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int),
        (sumFinInt n fun x => sumDist6 (n := 6) (G x)) =
        sumDist6 (n := 6) (fun i0 i1 i2 i3 i4 i5 => sumFinInt n fun x => G x i0 i1 i2 i3 i4 i5) := by
      intro G
      unfold sumDist6
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i0; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i1; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i2; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i3; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i4; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro i5
      cases dist6 i0 i1 i2 i3 i4 i5
      · simp [sumFinInt_const]
      · simp
    have hpush : ∀ (a b c d u w : Fin n),
        (if dist6 a b c d u w then sumDist6 (n := 6) (F a b c d u w) else 0) =
        sumDist6 (n := 6) (fun i0 i1 i2 i3 i4 i5 => if dist6 a b c d u w then F a b c d u w i0 i1 i2 i3 i4 i5 else 0) := by
      intro a b c d u w
      cases dist6 a b c d u w
      · unfold sumDist6; simp [sumFinInt_const]
      · rfl
    change (sumFinInt n fun a => sumFinInt n fun b => sumFinInt n fun c =>
      sumFinInt n fun d => sumFinInt n fun u => sumFinInt n fun w =>
        if dist6 a b c d u w then sumDist6 (n := 6) (F a b c d u w) else 0) = _
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c =>
        sumFinInt_congr (fun d => sumFinInt_congr (fun u => sumFinInt_congr (fun w => hpush a b c d u w))))))]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c =>
        sumFinInt_congr (fun d => sumFinInt_congr (fun u => h1 (fun w => _))))))]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c =>
        sumFinInt_congr (fun d => h1 (fun u => _)))))]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => sumFinInt_congr (fun c => h1 (fun d => _))))]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => h1 (fun c => _)))]
    rw [sumFinInt_congr (fun a => h1 (fun b => _))]
    rw [h1 (fun a => _)]
    rfl
  unfold evalCert6Raw
  rw [hswap6]
  have hinner : ∀ i0 i1 i2 i3 i4 i5 : Fin 6, dist6 i0 i1 i2 i3 i4 i5 = true →
      sumDist6 (fun a b c d u w => tupleVal S Q4 Q2 (H.pull (vec6 a b c d u w)) i0 i1 i2 i3 i4 i5) =
      sumDist6 (tupleVal S Q4 Q2 H) := by
    intro i0 i1 i2 i3 i4 i5 hd
    exact sumDist6_reindex (tupleVal S Q4 Q2 H) i0 i1 i2 i3 i4 i5 hd
  rw [sumDist6_congr hinner]
  have hconst : sumDist6 (n := 6) (fun _ _ _ _ _ _ => sumDist6 (tupleVal S Q4 Q2 H)) =
      sumDist6 (tupleVal S Q4 Q2 H) * sumDist6 (n := 6) (fun _ _ _ _ _ _ => (1 : Int)) := by
    rw [← sumDist6_mul_left]
    apply sumDist6_congr; intro _ _ _ _ _ _ _; simp
  rw [hconst, sumDist6_const_one 6]
  have h720 : ((6 * choose3 6 * ((6 - 3) * (6 - 4) * (6 - 5)) : Nat) : Int) = 720 := by decide
  rw [h720, Int.mul_comm]

/-- Elementary `n ≥ 6` error-ratio bounds for cancelling `(n-3)(n-4)(n-5)`. -/
private theorem err4_ratio_bound (n : Nat) (hn : 6 ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 4 * (n * n) * ((n - 3) * (n - 4) * (n - 5)) := by
  have h1 : n - 1 ≤ n := by omega
  have h2 : n - 2 ≤ 4 * (n - 5) := by omega
  have h12 : n * (n - 1) * (n - 2) ≤ 4 * (n * n) * (n - 5) := by
    calc n * (n - 1) * (n - 2)
        ≤ n * n * (4 * (n - 5)) := Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
      _ = 4 * (n * n) * (n - 5) := by
        rw [Nat.mul_comm (n * n) (4 * (n - 5)), Nat.mul_assoc 4 (n - 5),
            Nat.mul_comm (n - 5) (n * n), ← Nat.mul_assoc 4]
  calc n * (n - 1) * (n - 2) * (n - 3) * (n - 4)
      = (n * (n - 1) * (n - 2)) * ((n - 3) * (n - 4)) := by simp only [Nat.mul_assoc]
    _ ≤ (4 * (n * n) * (n - 5)) * ((n - 3) * (n - 4)) := Nat.mul_le_mul_right _ h12
    _ = 4 * (n * n) * ((n - 3) * (n - 4) * (n - 5)) := by
      simp only [Nat.mul_assoc]
      congr 1; congr 1
      rw [Nat.mul_comm (n - 5), Nat.mul_assoc]

private theorem err2_ratio_bound (n : Nat) (hn : 6 ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 3) ≤ 6 * (n * n) * ((n - 3) * (n - 4) * (n - 5)) := by
  have h1 : n - 1 ≤ n := by omega
  have h2 : n - 2 ≤ 2 * (n - 4) := by omega
  have h3 : n - 3 ≤ 3 * (n - 5) := by omega
  calc n * (n - 1) * (n - 2) * (n - 3) * (n - 3)
      = (n * (n - 1)) * (n - 2) * (n - 3) * (n - 3) := by simp only [Nat.mul_assoc]
    _ ≤ (n * n) * (2 * (n - 4)) * (n - 3) * (3 * (n - 5)) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
        · exact h3
    _ = 6 * (n * n) * ((n - 3) * (n - 4) * (n - 5)) := by
        have h23 : 2 * 3 = 6 := rfl
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm (n - 3) 3, Nat.mul_left_comm (n - 4) 3,
            Nat.mul_left_comm (n - 4) (n - 3), ← Nat.mul_assoc 2 3, h23,
            Nat.mul_left_comm n 6, Nat.mul_left_comm n 6]

/-- **Master All-`n` Finite Cauchy–Schwarz Lifting Theorem**:
    Given ANY scale `S`, upper bound `U : Nat`, type-4 SOS factors `W4`, and type-2 SOS
    factors `W2`, if every injective 6-vertex induced subhypergraph `H.pull v` satisfies
    `evalCert6Raw S (q4FromW W4) (q2FromW W2) (H.pull v) ≤ U`, then for EVERY `n ≥ 6`:

      `720 * (S * S) * H.edgeCount ≤ U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n)`. -/
theorem flag_sdp_cert_all_n_bound
    (S U : Nat) (W4 : List (Nat × BTree Int)) (W2 : List (BTree Int))
    (n : Nat) (hn : 6 ≤ n) (H : Hypergraph3 n)
    (h6 : ∀ v : Fin 6 → Fin n, Function.Injective v →
      evalCert6Raw S (q4FromW W4) (q2FromW W2) (H.pull v) ≤ (U : Int)) :
    720 * (S * S) * H.edgeCount ≤
      U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n) := by
  let Q4 := q4FromW W4
  let Q2 := q2FromW W2
  let K : Nat := (n - 3) * (n - 4) * (n - 5)
  have hKpos : 0 < K := by
    dsimp only [K]
    have h1 : 0 < n - 3 := by omega
    have h2 : 0 < n - 4 := by omega
    have h3 : 0 < n - 5 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  -- 1. Upper bound from 6-vertex certificate averaged over all n^{underline 6} distinct 6-tuples:
  have hupper : 720 * sumDist6 (tupleVal S Q4 Q2 H) ≤
      (U : Int) * ((6 * choose3 n * K : Nat) : Int) := by
    rw [← sumDist6_perm_avg S Q4 Q2 H]
    have hle : sumDist6 (fun a b c d u w => evalCert6Raw S Q4 Q2 (H.pull (vec6 a b c d u w))) ≤
        sumDist6 (n := n) (fun _ _ _ _ _ _ => (U : Int)) := by
      apply sumDist6_le; intro a b c d u w hd
      exact h6 (vec6 a b c d u w) (vec6_injective_of_dist6 hd)
    have hconst : sumDist6 (n := n) (fun _ _ _ _ _ _ => (U : Int)) =
        (U : Int) * sumDist6 (n := n) (fun _ _ _ _ _ _ => (1 : Int)) := by
      rw [← sumDist6_mul_left]; apply sumDist6_congr; intro _ _ _ _ _ _ _; simp
    rw [hconst, sumDist6_const_one n] at hle
    exact hle
  -- 2. Lower bound from edge term + Cauchy–Schwarz on W4 and W2:
  have hsplit : sumDist6 (tupleVal S Q4 Q2 H) =
      (S * S : Int) * ((6 * H.edgeCount * K : Nat) : Int) +
      sumDist6 (fun a b c d u w => Q4 (mask4 H a b c d) (flag4 H a b c d u) (flag4 H a b c d w)) +
      sumDist6 (fun a b c d u w => Q2 (flag2 H a b c d) (flag2 H a b u w)) := by
    unfold tupleVal
    rw [sumDist6_add, sumDist6_add, sumDist6_mul_left, sumDist6_edge H]
  have hlb4 := sumDist6_q4FromW H W4
  have hlb2 := sumDist6_q2FromW H W2
  have herr4 : (err4W W4 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 4) : Nat) : Int) ≤
      (err4W W4 : Int) * ((4 * (n * n) * K : Nat) : Int) := by
    have hr := err4_ratio_bound n hn
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr) (Int.natCast_nonneg _)
  have herr2 : 4 * (err2W W2 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) ≤
      4 * (err2W W2 : Int) * ((6 * (n * n) * K : Nat) : Int) := by
    have hr := err2_ratio_bound n hn
    have hnn : (0 : Int) ≤ 4 * (err2W W2 : Int) := Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr) hnn
  -- Combine upper and lower bounds into a single Int inequality divisible by 6 * K > 0:
  have hcomb :
      720 * ((S * S : Int) * ((6 * H.edgeCount * K : Nat) : Int)) ≤
      (U : Int) * ((6 * choose3 n * K : Nat) : Int) +
      720 * ((err4W W4 : Int) * ((4 * (n * n) * K : Nat) : Int) +
             4 * (err2W W2 : Int) * ((6 * (n * n) * K : Nat) : Int)) := by
    dsimp only [Q4, Q2] at hupper hsplit
    rw [Int.neg_mul] at hlb4
    have hh : -4 * (err2W W2 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int) =
        -(4 * (err2W W2 : Int) * ((n * (n - 1) * (n - 2) * (n - 3) * (n - 3) : Nat) : Int)) := by
      have h4 : (-4 : Int) = -(4 : Int) := rfl
      rw [h4, Int.neg_mul, Int.neg_mul]
    rw [hh] at hlb2
    omega
  -- Cast back to Nat and cancel `6 * K > 0`!
  have hnat_mul :
      (720 * (S * S) * H.edgeCount) * (6 * K) ≤
      (U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n)) * (6 * K) := by
    have hlhs_eq :
        ((720 * (S * S) * H.edgeCount * (6 * K) : Nat) : Int) =
        720 * ((S * S : Int) * ((6 * H.edgeCount * K : Nat) : Int)) := by
      have hnat : 720 * (S * S) * H.edgeCount * (6 * K) = 720 * ((S * S) * (6 * H.edgeCount * K)) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm H.edgeCount 6]
      rw [hnat]; simp only [Int.natCast_mul]; rfl
    have hrhs_eq :
        (((U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n)) * (6 * K) : Nat) : Int) =
        (U : Int) * ((6 * choose3 n * K : Nat) : Int) +
        720 * ((err4W W4 : Int) * ((4 * (n * n) * K : Nat) : Int) +
               4 * (err2W W2 : Int) * ((6 * (n * n) * K : Nat) : Int)) := by
      have hnat :
          (U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n)) * (6 * K) =
          U * (6 * choose3 n * K) +
          720 * (err4W W4 * (4 * (n * n) * K) + 4 * err2W W2 * (6 * (n * n) * K)) := by
        simp only [Nat.add_mul, Nat.mul_add]
        congr 1
        · simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (choose3 n) 6]
        · congr 1
          · simp only [Nat.mul_assoc]
            rw [Nat.mul_left_comm n 6, Nat.mul_left_comm n 6,
                Nat.mul_left_comm (err4W W4) 6, Nat.mul_left_comm 4 6, ← Nat.mul_assoc 120 6,
                Nat.mul_left_comm (err4W W4) 4]
          · simp only [Nat.mul_assoc]
            rw [Nat.mul_left_comm n 6, Nat.mul_left_comm n 6,
                ← Nat.mul_assoc 120 24, ← Nat.mul_assoc 720 4]
      rw [hnat]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    have hcast : ((720 * (S * S) * H.edgeCount * (6 * K) : Nat) : Int) ≤
        (((U * choose3 n + 120 * (4 * err4W W4 + 24 * err2W W2) * (n * n)) * (6 * K) : Nat) : Int) := by
      rw [hlhs_eq, hrhs_eq]; exact hcomb
    exact Int.ofNat_le.mp hcast
  exact Nat.le_of_mul_le_mul_right hnat_mul (Nat.mul_pos (by decide) hKpos)

end DiscreteMath.HypergraphTuran

