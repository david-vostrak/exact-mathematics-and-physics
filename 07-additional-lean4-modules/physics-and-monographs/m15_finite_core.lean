import Init
-- SPDX-License-Identifier: Apache-2.0
-- Standalone Init-only Lean 4.34.1 finite-core formalization for Monograph M15 (Conformal Bootstrap):
--   (1) Finite Positive-Combination Obstruction Lemma, plus
--       residual bound and cleared-denominator strict-shift perturbation lemma;
--   (2) Orthant Box-Uncertainty Soundness: if every orthant corner
--       admits a nonnegative conic representation of `b - r_b * sigma`, then NO
--       linear separator exists anywhere in the perturbation box;
--   (3) Exact Finite False-Exclusion Witness: `F_id = (1, 0)`, `alpha = (1, 1)`,
--       `F_k(u) = (5(k-5)^2 + 2(u-1)^2 - 2, -3(k-5)^2 + 1)` has `alpha . F_id = 1`
--       and `alpha . F_k(u) >= 1` for EVERY `k != 5` and ALL `u : Int`, YET
--       `25 * F_id + 1 * F_0(1) + 74 * F_5(1) = (0, 0)` (exact positive 2-operator
--       crossing solution at omitted spin `k = 5`), proving NO global separator exists.
--
-- Verification profile:
--   - Pure Lean 4.34.1 `Init` only (no Mathlib, no Classical.choice, no Real, no sorry, no native_decide).

namespace M15FiniteCore

/-! ## Part 0: Exact Finite Integer-Vector Operations (Pure `List Int`) -/

def vecZero : Nat → List Int
  | 0 => []
  | m + 1 => 0 :: vecZero m

def vecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def vecScale (w : Int) : List Int → List Int
  | [] => []
  | a :: as => (w * a) :: vecScale w as

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def conicSum (m : Nat) : List (Int × List Int) → List Int
  | [] => vecZero m
  | (w, v) :: rest => vecAdd (vecScale w v) (conicSum m rest)

theorem vecZero_length (m : Nat) : (vecZero m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (vecZero m).length + 1 = m + 1
    rw [ih]

theorem vecScale_length (w : Int) (v : List Int) : (vecScale w v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    change (vecScale w as).length + 1 = as.length + 1
    rw [ih]

theorem vecAdd_length (u v : List Int) (h : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    cases v with
    | nil => cases h
    | cons b bs =>
      change (vecAdd as bs).length + 1 = as.length + 1
      have hlen : as.length = bs.length := by
        simp only [List.length_cons] at h
        omega
      rw [ih bs hlen]

theorem dot_vecZero_right (a : List Int) (m : Nat) :
    dot a (vecZero m) = 0 := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change x * 0 + dot xs (vecZero m) = 0
      rw [Int.mul_zero, ih m]
      rfl

theorem dot_vecScale_right (a v : List Int) (w : Int) :
    dot a (vecScale w v) = w * dot a v := by
  induction a generalizing v with
  | nil =>
    change 0 = w * 0
    rw [Int.mul_zero]
  | cons x xs ih =>
    cases v with
    | nil =>
      change 0 = w * 0
      rw [Int.mul_zero]
    | cons y ys =>
      change x * (w * y) + dot xs (vecScale w ys) = w * (x * y + dot xs ys)
      rw [ih ys, Int.mul_add]
      have hmul : x * (w * y) = w * (x * y) := by ac_rfl
      rw [hmul]

theorem dot_vecAdd_right (a u v : List Int) (hu : u.length = a.length) (hv : v.length = a.length) :
    dot a (vecAdd u v) = dot a u + dot a v := by
  induction a generalizing u v with
  | nil =>
    cases u <;> cases v <;> rfl
  | cons x xs ih =>
    cases u with
    | nil => cases hu
    | cons y ys =>
      cases v with
      | nil => cases hv
      | cons z zs =>
        have hy : ys.length = xs.length := by simp only [List.length_cons] at hu; omega
        have hz : zs.length = xs.length := by simp only [List.length_cons] at hv; omega
        change x * (y + z) + dot xs (vecAdd ys zs) = (x * y + dot xs ys) + (x * z + dot xs zs)
        rw [ih ys zs hy hz, Int.mul_add]
        omega

/-! ## Part 1: Finite Positive-Combination Obstruction Lemma -/

/-- All terms `(w, v)` in a conic list have matching length `m`, nonnegative weight `0 <= w`,
    and nonnegative pairing `0 <= dot alpha v`. -/
def ConicValid (m : Nat) (alpha : List Int) : List (Int × List Int) → Prop
  | [] => True
  | (w, v) :: rest => v.length = m ∧ 0 ≤ w ∧ 0 ≤ dot alpha v ∧ ConicValid m alpha rest

theorem conicSum_length (m : Nat) (terms : List (Int × List Int))
    (hlen : ∀ p, p ∈ terms → p.2.length = m) :
    (conicSum m terms).length = m := by
  induction terms with
  | nil => exact vecZero_length m
  | cons hd tl ih =>
    cases hd with
    | mk w v =>
      change (vecAdd (vecScale w v) (conicSum m tl)).length = m
      have hv : v.length = m := hlen (w, v) (List.Mem.head tl)
      have htl : (conicSum m tl).length = m :=
        ih (fun p hp => hlen p (List.Mem.tail (w, v) hp))
      have hsc : (vecScale w v).length = m := by rw [vecScale_length, hv]
      have heq : (vecScale w v).length = (conicSum m tl).length := by rw [hsc, htl]
      rw [vecAdd_length _ _ heq, hsc]

theorem conicValid_lengths {m : Nat} {alpha : List Int} {terms : List (Int × List Int)}
    (hv : ConicValid m alpha terms) :
    ∀ p, p ∈ terms → p.2.length = m := by
  induction terms with
  | nil =>
    intro p hp
    cases hp
  | cons hd tl ih =>
    cases hd with
    | mk w v =>
      intro p hp
      cases hp with
      | head _ => exact hv.1
      | tail _ hmem => exact ih hv.2.2.2 p hmem

/-- Exact pairing identity for `conicSum`: nonnegative weights and nonnegative terms yield
    a nonnegative total pairing `0 <= dot alpha (conicSum m terms)`. -/
theorem dot_conicSum_nonneg (m : Nat) (alpha : List Int) (ha : alpha.length = m)
    (terms : List (Int × List Int)) (hvalid : ConicValid m alpha terms) :
    0 ≤ dot alpha (conicSum m terms) := by
  induction terms with
  | nil =>
    rw [conicSum, dot_vecZero_right]
    exact Int.le_refl 0
  | cons hd tl ih =>
    cases hd with
    | mk w v =>
      rcases hvalid with ⟨hvlen, hw, hdv, hrest⟩
      have htl_len : (conicSum m tl).length = m :=
        conicSum_length m tl (conicValid_lengths hrest)
      have hsc_len : (vecScale w v).length = alpha.length := by
        rw [vecScale_length, hvlen, ha]
      have hcs_len : (conicSum m tl).length = alpha.length := by
        rw [htl_len, ha]
      change 0 ≤ dot alpha (vecAdd (vecScale w v) (conicSum m tl))
      rw [dot_vecAdd_right alpha (vecScale w v) (conicSum m tl) hsc_len hcs_len,
          dot_vecScale_right]
      have hterm : 0 ≤ w * dot alpha v := Int.mul_nonneg hw hdv
      have htail : 0 ≤ dot alpha (conicSum m tl) := ih hrest
      omega

/-- MAIN THEOREM 1A (Finite Obstruction):
    If `b = conicSum m terms` with nonnegative weights and every term has `0 <= dot alpha v`,
    then `0 <= dot alpha b` (ruling out any separator `dot alpha b < 0`). -/
theorem obstruction_no_separator (m : Nat) (alpha b : List Int) (ha : alpha.length = m)
    (terms : List (Int × List Int)) (hrep : b = conicSum m terms)
    (hvalid : ConicValid m alpha terms) :
    ¬ (dot alpha b < 0) := by
  have hnn : 0 ≤ dot alpha b := by
    rw [hrep]
    exact dot_conicSum_nonneg m alpha ha terms hvalid
  omega

/-- MAIN THEOREM 1B (Residual Bound):
    If `b = vecAdd (conicSum m terms) e` with residual `e`, then `dot alpha e <= dot alpha b`;
    in particular, a separator normalized by `dot alpha b <= -c` (`c > 0`) forces
    `c <= -(dot alpha e)`. -/
theorem obstruction_residual_bound (m : Nat) (alpha b e : List Int)
    (ha : alpha.length = m) (he : e.length = m)
    (terms : List (Int × List Int)) (hrep : b = vecAdd (conicSum m terms) e)
    (hvalid : ConicValid m alpha terms) :
    dot alpha e ≤ dot alpha b := by
  have hcs_len : (conicSum m terms).length = alpha.length := by
    rw [conicSum_length m terms (conicValid_lengths hvalid), ha]
  have he_len : e.length = alpha.length := by rw [he, ha]
  have hnn := dot_conicSum_nonneg m alpha ha terms hvalid
  rw [hrep, dot_vecAdd_right alpha (conicSum m terms) e hcs_len he_len]
  omega

/-- MAIN THEOREM 1C (Strict-Shift Perturbation):
    Cleared-denominator integer form of `eps = c / (2 * (1 + R))`:
    if `Ly = -c` (`0 < c`) and `0 <= Lr`, then `2 * (1 + Lr) * Ly + c * Lr < 0`. -/
theorem strict_shift_perturbation (Ly Lr c : Int) (hc : 0 < c) (hLy : Ly = -c) (hLr : 0 ≤ Lr) :
    2 * (1 + Lr) * Ly + c * Lr < 0 := by
  rw [hLy]
  have hprod : 0 ≤ c * Lr := Int.mul_nonneg (by omega) hLr
  have hexp : 2 * (1 + Lr) * -c + c * Lr = -(2 * c + c * Lr) := by
    rw [Int.mul_neg, Int.mul_add, Int.add_mul]
    have h1 : 2 * Lr * c = 2 * (c * Lr) := by ac_rfl
    have h2 : 2 * 1 * c = 2 * c := by omega
    rw [h1, h2]
    omega
  rw [hexp]
  omega

/-! ## Part 2: Orthant Box-Uncertainty Soundness -/

/-- Exact sign vector predicate: every coordinate is `+1` or `-1`. -/
def IsSignVec : List Int → Prop
  | [] => True
  | s :: ss => (s = 1 ∨ s = -1) ∧ IsSignVec ss

/-- Orthant membership: `0 <= alpha_j * sigma_j` at every coordinate. -/
def InOrthant : List Int → List Int → Prop
  | [], [] => True
  | a :: as, s :: ss => 0 ≤ a * s ∧ InOrthant as ss
  | _, _ => False

/-- Coordinatewise uncertainty box `|p'_j - p_j| <= r_j` (`0 <= r_j`). -/
def InBox : List Int → List Int → List Int → Prop
  | [], [], [] => True
  | p' :: p's, p :: ps, r :: rs =>
      0 ≤ r ∧ p - r ≤ p' ∧ p' ≤ p + r ∧ InBox p's ps rs
  | _, _, _ => False

/-- Entrywise corner shifts `p + r ⊙ sigma` and `b - r_b ⊙ sigma`. -/
def vecAddRadius : List Int → List Int → List Int → List Int
  | p :: ps, r :: rs, s :: ss => (p + r * s) :: vecAddRadius ps rs ss
  | _, _, _ => []

def vecSubRadius : List Int → List Int → List Int → List Int
  | b :: bs, r :: rs, s :: ss => (b - r * s) :: vecSubRadius bs rs ss
  | _, _, _ => []

/-- Signed coordinate column sum `sum_j h_j * sigma_j * e_j`. -/
def vecSignedCoords : List Int → List Int → List Int
  | h :: hs, s :: ss => (h * s) :: vecSignedCoords hs ss
  | _, _ => []

def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

/-- Choice-free computable sign vector of `alpha` (giving `0` the `+1` sign). -/
def signVec : List Int → List Int
  | [] => []
  | a :: as => (if 0 ≤ a then 1 else -1) :: signVec as

theorem signVec_length (alpha : List Int) : (signVec alpha).length = alpha.length := by
  induction alpha with
  | nil => rfl
  | cons a as ih =>
    change (signVec as).length + 1 = as.length + 1
    rw [ih]

theorem signVec_isSignVec (alpha : List Int) : IsSignVec (signVec alpha) := by
  induction alpha with
  | nil => trivial
  | cons a as ih =>
    change ((if 0 ≤ a then (1 : Int) else -1) = 1 ∨ (if 0 ≤ a then (1 : Int) else -1) = -1)
             ∧ IsSignVec (signVec as)
    refine ⟨?_, ih⟩
    cases Int.decLe 0 a with
    | isTrue ha =>
      rw [if_pos ha]
      exact Or.inl rfl
    | isFalse ha =>
      rw [if_neg ha]
      exact Or.inr rfl

theorem signVec_inOrthant (alpha : List Int) : InOrthant alpha (signVec alpha) := by
  induction alpha with
  | nil => trivial
  | cons a as ih =>
    change (0 ≤ a * (if 0 ≤ a then (1 : Int) else -1)) ∧ InOrthant as (signVec as)
    refine ⟨?_, ih⟩
    cases Int.decLe 0 a with
    | isTrue ha =>
      rw [if_pos ha]
      omega
    | isFalse ha =>
      rw [if_neg ha]
      omega

theorem coord_le_addRadius (a s p' p r : Int)
    (hs : s = 1 ∨ s = -1) (ho : 0 ≤ a * s) (hlo : p - r ≤ p') (hhi : p' ≤ p + r) :
    a * p' ≤ a * (p + r * s) := by
  cases hs with
  | inl h1 =>
    rw [h1] at ho ⊢
    have ha : 0 ≤ a := by omega
    have hle : p' ≤ p + r * 1 := by omega
    exact Int.mul_le_mul_of_nonneg_left hle ha
  | inr hm1 =>
    rw [hm1] at ho ⊢
    have ha : 0 ≤ -a := by omega
    have hle : p + r * -1 ≤ p' := by omega
    have hmul : (-a) * (p + r * -1) ≤ (-a) * p' := Int.mul_le_mul_of_nonneg_left hle ha
    rw [Int.neg_mul, Int.neg_mul] at hmul
    omega

theorem coord_subRadius_le (a s b' b r : Int)
    (hs : s = 1 ∨ s = -1) (ho : 0 ≤ a * s) (hlo : b - r ≤ b') (hhi : b' ≤ b + r) :
    a * (b - r * s) ≤ a * b' := by
  cases hs with
  | inl h1 =>
    rw [h1] at ho ⊢
    have ha : 0 ≤ a := by omega
    have hle : b - r * 1 ≤ b' := by omega
    exact Int.mul_le_mul_of_nonneg_left hle ha
  | inr hm1 =>
    rw [hm1] at ho ⊢
    have ha : 0 ≤ -a := by omega
    have hle : b' ≤ b - r * -1 := by omega
    have hmul : (-a) * b' ≤ (-a) * (b - r * -1) := Int.mul_le_mul_of_nonneg_left hle ha
    rw [Int.neg_mul, Int.neg_mul] at hmul
    omega

/-- Orthant corner maximizes every `dot alpha p'` simultaneously across the box. -/
theorem dot_le_corner_add (alpha sigma p' p r : List Int)
    (hs : IsSignVec sigma) (ho : InOrthant alpha sigma) (hb : InBox p' p r) :
    dot alpha p' ≤ dot alpha (vecAddRadius p r sigma) := by
  induction alpha generalizing sigma p' p r with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    cases sigma with
    | nil => cases ho
    | cons s ss =>
      cases p' with
      | nil =>
        cases p <;> cases r <;> (try cases hb)
        exact Int.le_refl 0
      | cons x xs =>
        cases p with
        | nil => cases hb
        | cons y ys =>
          cases r with
          | nil => cases hb
          | cons rad rads =>
            rcases hs with ⟨hs1, hss⟩
            rcases ho with ⟨ho1, hoo⟩
            rcases hb with ⟨_, hlo, hhi, hbb⟩
            change a * x + dot as xs ≤ a * (y + rad * s) + dot as (vecAddRadius ys rads ss)
            have hc := coord_le_addRadius a s x y rad hs1 ho1 hlo hhi
            have hrest := ih ss xs ys rads hss hoo hbb
            omega

/-- Orthant corner minimizes `dot alpha b'` across the target box. -/
theorem corner_sub_le_dot (alpha sigma b' b r : List Int)
    (hs : IsSignVec sigma) (ho : InOrthant alpha sigma) (hb : InBox b' b r) :
    dot alpha (vecSubRadius b r sigma) ≤ dot alpha b' := by
  induction alpha generalizing sigma b' b r with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    cases sigma with
    | nil => cases ho
    | cons s ss =>
      cases b' with
      | nil =>
        cases b <;> cases r <;> (try cases hb)
        exact Int.le_refl 0
      | cons x xs =>
        cases b with
        | nil => cases hb
        | cons y ys =>
          cases r with
          | nil => cases hb
          | cons rad rads =>
            rcases hs with ⟨hs1, hss⟩
            rcases ho with ⟨ho1, hoo⟩
            rcases hb with ⟨_, hlo, hhi, hbb⟩
            change a * (y - rad * s) + dot as (vecSubRadius ys rads ss) ≤ a * x + dot as xs
            have hc := coord_subRadius_le a s x y rad hs1 ho1 hlo hhi
            have hrest := ih ss xs ys rads hss hoo hbb
            omega

theorem dot_vecSignedCoords_nonneg (alpha sigma h : List Int)
    (ho : InOrthant alpha sigma) (hh : AllNonneg h) :
    0 ≤ dot alpha (vecSignedCoords h sigma) := by
  induction alpha generalizing sigma h with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    cases sigma with
    | nil => cases ho
    | cons s ss =>
      cases h with
      | nil => exact Int.le_refl 0
      | cons hj hjs =>
        rcases ho with ⟨ho1, hoo⟩
        rcases hh with ⟨hh1, hhs⟩
        change 0 ≤ a * (hj * s) + dot as (vecSignedCoords hjs ss)
        have hterm : 0 ≤ a * (hj * s) := by
          have heq : a * (hj * s) = hj * (a * s) := by ac_rfl
          rw [heq]
          exact Int.mul_nonneg hh1 ho1
        have hrest := ih ss hjs hoo hhs
        omega

/-- List of box-perturbed columns `p'_i` paired with nominal `(p_i, r_i)` and corner weight `w_i`. -/
def BoxColumnsValid (m : Nat) (alpha sigma : List Int) :
    List (Int × List Int × List Int × List Int) → Prop
  | [] => True
  | (w, p', p, r) :: rest =>
      0 ≤ w ∧ (vecAddRadius p r sigma).length = m ∧ InBox p' p r ∧ 0 ≤ dot alpha p'
        ∧ BoxColumnsValid m alpha sigma rest

def cornerTerms (sigma : List Int) :
    List (Int × List Int × List Int × List Int) → List (Int × List Int)
  | [] => []
  | (w, _, p, r) :: rest => (w, vecAddRadius p r sigma) :: cornerTerms sigma rest

theorem boxColumns_to_conicValid (m : Nat) (alpha sigma : List Int)
    (hs : IsSignVec sigma) (ho : InOrthant alpha sigma)
    (cols : List (Int × List Int × List Int × List Int))
    (hcols : BoxColumnsValid m alpha sigma cols) :
    ConicValid m alpha (cornerTerms sigma cols) := by
  induction cols with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨w, p', p, r⟩
    rcases hcols with ⟨hw, hlen, hbox, hdp', hrest⟩
    refine ⟨hlen, hw, ?_, ih hrest⟩
    have hle := dot_le_corner_add alpha sigma p' p r hs ho hbox
    omega

/-- MAIN THEOREM 2 (Orthant Box-Uncertainty Soundness):
    If for every sign vector `sigma` of length `m` (in particular `sigma = signVec alpha`)
    the orthant corner target `b - r_b ⊙ sigma` equals a nonnegative conic combination of the
    corner columns `p_i + r_i ⊙ sigma` plus nonnegative signed coordinate vectors `h_j sigma_j e_j`,
    then for EVERY perturbed `p'_i` in `InBox p'_i p_i r_i` and `b'` in `InBox b' b r_b`,
    any functional `alpha` with `0 <= dot alpha p'_i` satisfies `0 <= dot alpha b'`
    (NO linear separator `dot alpha b' < 0` exists anywhere in the box!). -/
theorem robust_orthant_box_soundness (m : Nat) (alpha b' b rb : List Int)
    (ha : alpha.length = m) (hb_box : InBox b' b rb)
    (cols : List (Int × List Int × List Int × List Int))
    (h_vec : List Int)
    (h_len : (vecSignedCoords h_vec (signVec alpha)).length = m)
    (hh : AllNonneg h_vec)
    (hcols : BoxColumnsValid m alpha (signVec alpha) cols)
    (hcorner : vecSubRadius b rb (signVec alpha)
      = vecAdd (conicSum m (cornerTerms (signVec alpha) cols))
               (vecSignedCoords h_vec (signVec alpha))) :
    0 ≤ dot alpha b' := by
  have hs : IsSignVec (signVec alpha) := signVec_isSignVec alpha
  have ho : InOrthant alpha (signVec alpha) := signVec_inOrthant alpha
  have hcv : ConicValid m alpha (cornerTerms (signVec alpha) cols) :=
    boxColumns_to_conicValid m alpha (signVec alpha) hs ho cols hcols
  have hcs_nn : 0 ≤ dot alpha (conicSum m (cornerTerms (signVec alpha) cols)) :=
    dot_conicSum_nonneg m alpha ha (cornerTerms (signVec alpha) cols) hcv
  have hsc_nn : 0 ≤ dot alpha (vecSignedCoords h_vec (signVec alpha)) :=
    dot_vecSignedCoords_nonneg alpha (signVec alpha) h_vec ho hh
  have hcs_len : (conicSum m (cornerTerms (signVec alpha) cols)).length = alpha.length := by
    rw [conicSum_length m _ (conicValid_lengths hcv), ha]
  have hsc_len : (vecSignedCoords h_vec (signVec alpha)).length = alpha.length := by
    rw [h_len, ha]
  have hcorner_nn : 0 ≤ dot alpha (vecSubRadius b rb (signVec alpha)) := by
    rw [hcorner, dot_vecAdd_right alpha _ _ hcs_len hsc_len]
    omega
  have hle := corner_sub_le_dot alpha (signVec alpha) b' b rb hs ho hb_box
  omega

/-! ## Part 3: Exact Finite False-Exclusion Witness -/

def F_id : List Int := [1, 0]
def alpha_sep : List Int := [1, 1]

/-- Spin-`2k` crossing vector `F_k(u) = (5*(k-5)^2 + 2*(u-1)^2 - 2, -3*(k-5)^2 + 1)`. -/
def F_spin (k u : Int) : List Int :=
  [5 * (k - 5) * (k - 5) + 2 * (u - 1) * (u - 1) - 2, -3 * (k - 5) * (k - 5) + 1]

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx =>
    exact Int.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

theorem sq_ge_one_of_ne_zero (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h0 =>
    have hpos : 1 ≤ x := by omega
    have h1 : 1 * 1 ≤ x * x := by
      have m1 : 1 * 1 ≤ x * 1 := Int.mul_le_mul_of_nonneg_right hpos (by omega)
      have m2 : x * 1 ≤ x * x := Int.mul_le_mul_of_nonneg_left hpos (by omega)
      exact Int.le_trans m1 m2
    omega
  | inr h0 =>
    have hneg : 1 ≤ -x := by omega
    have h1 : 1 * 1 ≤ (-x) * (-x) := by
      have m1 : 1 * 1 ≤ (-x) * 1 := Int.mul_le_mul_of_nonneg_right hneg (by omega)
      have m2 : (-x) * 1 ≤ (-x) * (-x) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
      exact Int.le_trans m1 m2
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1
    omega

/-- MAIN THEOREM 3A: `alpha_sep . F_id = 1 > 0`. -/
theorem false_excl_id_pos : dot alpha_sep F_id = 1 := rfl

/-- MAIN THEOREM 3B: For EVERY spin `k != 5` (ALL checked finite spins `ell <= 8` AND
    ALL asymptotic spins `ell >= 12`) and EVERY `u : Int`, `1 <= alpha_sep . F_spin k u`! -/
theorem false_excl_pos_off_omitted_spin (k u : Int) (hk : k ≠ 5) :
    1 ≤ dot alpha_sep (F_spin k u) := by
  change 1 ≤ 1 * (5 * (k - 5) * (k - 5) + 2 * (u - 1) * (u - 1) - 2)
             + (1 * (-3 * (k - 5) * (k - 5) + 1) + 0)
  have hksq : 1 ≤ (k - 5) * (k - 5) := sq_ge_one_of_ne_zero (k - 5) (by omega)
  have husq : 0 ≤ (u - 1) * (u - 1) := sq_nonneg_int (u - 1)
  have h1 : 5 * (k - 5) * (k - 5) = 5 * ((k - 5) * (k - 5)) := Int.mul_assoc 5 (k - 5) (k - 5)
  have h2 : 2 * (u - 1) * (u - 1) = 2 * ((u - 1) * (u - 1)) := Int.mul_assoc 2 (u - 1) (u - 1)
  have h3 : -3 * (k - 5) * (k - 5) = -3 * ((k - 5) * (k - 5)) := Int.mul_assoc (-3) (k - 5) (k - 5)
  have h4 : 1 * (5 * (k - 5) * (k - 5) + 2 * (u - 1) * (u - 1) - 2)
          = 5 * (k - 5) * (k - 5) + 2 * (u - 1) * (u - 1) - 2 := Int.one_mul _
  have h5 : 1 * (-3 * (k - 5) * (k - 5) + 1) = -3 * (k - 5) * (k - 5) + 1 := Int.one_mul _
  rw [h4, h5, h1, h2, h3]
  omega

/-- MAIN THEOREM 3C: At the omitted spin `k = 5, u = 1`, `alpha_sep` is negative (`-1`),
    and the exact positive 2-operator spectrum `w_0 = 1, w_5 = 74` solves crossing
    identically (`1 * F_0(1) + 74 * F_5(1) = (-25, 0) = -25 * F_id`, i.e.
    `25 * F_id + 1 * F_0(1) + 74 * F_5(1) = (0, 0)`). -/
theorem false_excl_exact_crossing_solution :
    dot alpha_sep (F_spin 5 1) = -1
      ∧ conicSum 2 [(1, F_spin 0 1), (74, F_spin 5 1)] = [-25, 0]
      ∧ vecAdd (vecScale 25 F_id) (conicSum 2 [(1, F_spin 0 1), (74, F_spin 5 1)]) = [0, 0] :=
  ⟨rfl, rfl, rfl⟩

/-- MAIN THEOREM 3D (No Global Separator Exists — False Exclusion Certified):
    Combining the exact 2-operator crossing solution with `obstruction_no_separator`:
    NO functional `beta` of length 2 can satisfy `0 < dot beta F_id` AND
    `0 <= dot beta (F_spin k u)` for all `k, u : Int`. -/
theorem false_excl_no_global_separator (beta : List Int) (hb : beta.length = 2)
    (hall : ∀ k u : Int, 0 ≤ dot beta (F_spin k u)) :
    ¬ (0 < dot beta F_id) := by
  have hrep : [-25, 0] = conicSum 2 [(1, F_spin 0 1), (74, F_spin 5 1)] := rfl
  have hcv : ConicValid 2 beta [(1, F_spin 0 1), (74, F_spin 5 1)] :=
    ⟨rfl, by omega, hall 0 1, ⟨rfl, by omega, hall 5 1, trivial⟩⟩
  have hno := obstruction_no_separator 2 beta [-25, 0] hb
    [(1, F_spin 0 1), (74, F_spin 5 1)] hrep hcv
  have hscale : dot beta [-25, 0] = (-25) * dot beta F_id := by
    change dot beta (vecScale (-25) F_id) = (-25) * dot beta F_id
    exact dot_vecScale_right beta F_id (-25)
  rw [hscale] at hno
  omega

#print axioms vecZero_length
#print axioms vecScale_length
#print axioms vecAdd_length
#print axioms dot_vecZero_right
#print axioms dot_vecScale_right
#print axioms dot_vecAdd_right
#print axioms conicSum_length
#print axioms conicValid_lengths
#print axioms dot_conicSum_nonneg
#print axioms obstruction_no_separator
#print axioms obstruction_residual_bound
#print axioms strict_shift_perturbation
#print axioms signVec_length
#print axioms signVec_isSignVec
#print axioms signVec_inOrthant
#print axioms coord_le_addRadius
#print axioms coord_subRadius_le
#print axioms dot_le_corner_add
#print axioms corner_sub_le_dot
#print axioms dot_vecSignedCoords_nonneg
#print axioms boxColumns_to_conicValid
#print axioms robust_orthant_box_soundness
#print axioms sq_nonneg_int
#print axioms sq_ge_one_of_ne_zero
#print axioms false_excl_id_pos
#print axioms false_excl_pos_off_omitted_spin
#print axioms false_excl_exact_crossing_solution
#print axioms false_excl_no_global_separator

end M15FiniteCore
