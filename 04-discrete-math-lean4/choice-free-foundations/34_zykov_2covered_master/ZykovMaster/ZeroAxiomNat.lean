-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# Literal Zero-Axiom (`[]`) Constructive Finite Summations over `Nat`

Pure `Init`-only finite sums using `Nat.beq`, `cond`, and `natDist` with
ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`, ZERO `omega`,
and ZERO `simp` (100% literal `[]` axiom footprint).
-/

namespace ZykovMaster

/-- Pure non-overlapping recursive `Nat` Boolean equality (literal `[]`!). -/
def beqN : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => beqN a b

theorem beqN_refl : ∀ a : Nat, beqN a a = true
  | 0 => rfl
  | a + 1 => beqN_refl a

theorem beqN_symm : ∀ a b : Nat, beqN a b = beqN b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beqN_symm a b

theorem eq_of_beqN : ∀ {a b : Nat}, beqN a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (eq_of_beqN (a := a) (b := b) h)

theorem beqN_false_of_ne {a b : Nat} (h : a ≠ b) : beqN a b = false := by
  cases hb : beqN a b
  · rfl
  · exact absurd (eq_of_beqN hb) h

/-- Pure Boolean `or` helper avoiding `simp`. -/
theorem or_true_left (b : Bool) : (true || b) = true := rfl
theorem or_false_left (b : Bool) : (false || b) = b := rfl
theorem or_true_right : ∀ b : Bool, (b || true) = true
  | true => rfl
  | false => rfl
theorem or_false_right : ∀ b : Bool, (b || false) = b
  | true => rfl
  | false => rfl

/-- Literal-`[]` arithmetic replacements for Lean 4.34 `Init` lemmas that pull `propext`. -/
theorem mul_assoc_z (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [mul_assoc_z a b c, Nat.mul_add]

theorem le_of_add_le_add_left_z : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact le_of_add_le_add_left_z (Nat.le_of_succ_le_succ h)

theorem sub_zero_z (a : Nat) : a - 0 = a := rfl

theorem succ_sub_succ_z (a b : Nat) : (a + 1) - (b + 1) = a - b := Nat.succ_sub_succ_eq_sub a b

theorem sub_eq_zero_of_le_z : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | _ + 1, _ + 1, h => by
    rw [succ_sub_succ_z]
    exact sub_eq_zero_of_le_z (Nat.le_of_succ_le_succ h)

theorem sub_add_cancel_z : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => by rw [sub_zero_z, Nat.add_zero]
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | _ + 1, _ + 1, h => by
    rw [succ_sub_succ_z, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel_z (Nat.le_of_succ_le_succ h))

theorem le_sub_of_add_le_z : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => by rw [Nat.add_zero] at h; exact h
  | a, b + 1, 0, h => absurd h (Nat.not_succ_le_zero (a + b))
  | _, _ + 1, _ + 1, h => by
    rw [succ_sub_succ_z]
    rw [Nat.add_succ] at h
    exact le_sub_of_add_le_z (Nat.le_of_succ_le_succ h)

theorem sub_le_of_le_add_z : ∀ {a b c : Nat}, a ≤ b + c → a - b ≤ c
  | _, 0, _, h => by rw [Nat.zero_add] at h; exact h
  | 0, _ + 1, c, _ => by rw [Nat.zero_sub]; exact Nat.zero_le c
  | _ + 1, _ + 1, _, h => by
    rw [succ_sub_succ_z]
    rw [Nat.succ_add] at h
    exact sub_le_of_le_add_z (Nat.le_of_succ_le_succ h)

/-- Finite sum `∑_{i < n} f i` over `Nat`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (f : Nat → Nat) : sumN 0 f = 0 := rfl
theorem sumN_succ (n : Nat) (f : Nat → Nat) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumN_succ, sumN_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem add_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem sumN_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumN_succ, sumN_succ, sumN_succ, ih]
    exact add_four_swap (sumN m f) (sumN m g) (f m) (g m)

theorem sumN_const (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ m ih => rw [sumN_succ, ih, Nat.succ_mul]

theorem sumN_mul_left (n c : Nat) (f : Nat → Nat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => exact (Nat.mul_zero c).symm
  | succ m ih => rw [sumN_succ, sumN_succ, ih, Nat.mul_add]

theorem sumN_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [sumN_succ, sumN_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem sumN_comm (m n : Nat) (f : Nat → Nat → Nat) :
    sumN m (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumN_zero]
    induction n with
    | zero => rfl
    | succ k ihk => rw [sumN_succ, ← ihk, sumN_zero, Nat.add_zero]
  | succ k ih =>
    rw [sumN_succ, ih, ← sumN_add]
    exact sumN_congr (fun _ _ => rfl)

theorem sumN_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) :
    sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumN_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- Pure `Bool` Kronecker delta sum (literal `[]`!). -/
theorem sumN_cond_eq {n u : Nat} (hu : u < n) (f : Nat → Nat) :
    sumN n (fun i => cond (beqN i u) (f i) 0) = f u := by
  induction n with
  | zero => exact absurd hu (Nat.not_lt_zero u)
  | succ m ih =>
    rw [sumN_succ]
    cases hmu : beqN m u
    · have hne : m ≠ u := fun h => by rw [h, beqN_refl] at hmu; exact Bool.noConfusion hmu
      have hu' : u < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) (fun h => hne h.symm)
      rw [ih hu']
      exact Nat.add_zero (f u)
    · have heq : m = u := eq_of_beqN hmu
      subst heq
      have h0 : sumN m (fun i => cond (beqN i m) (f i) 0) = 0 := by
        apply sumN_eq_zero
        intro i hi
        have hne : beqN i m = false := beqN_false_of_ne (Nat.ne_of_lt hi)
        rw [hne]; rfl
      rw [h0, Nat.zero_add]; rfl

/-- Splitting a finite `Nat` sum at one index `u < n` (literal `[]`!). -/
theorem sumN_split_one {n u : Nat} (hu : u < n) (f : Nat → Nat) :
    sumN n f = f u + sumN n (fun i => cond (beqN i u) 0 (f i)) := by
  have h1 : sumN n f = sumN n (fun i => cond (beqN i u) (f i) 0 + cond (beqN i u) 0 (f i)) := by
    apply sumN_congr
    intro i _
    cases beqN i u
    · exact (Nat.zero_add (f i)).symm
    · exact (Nat.add_zero (f i)).symm
  rw [h1, sumN_add, sumN_cond_eq hu]

/-- Bound on `{0, 1}`-indicators vanishing at 2 distinct indices `u, v < n` (literal `[]`!). -/
theorem sumN_le_sub_two {n u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (f : Nat → Nat) (hf : ∀ i, i < n → f i ≤ 1) (hfu : f u = 0) (hfv : f v = 0) :
    sumN n f ≤ n - 2 := by
  have hsplit1 := sumN_split_one hu f
  rw [hfu, Nat.zero_add] at hsplit1
  let g : Nat → Nat := fun i => cond (beqN i u) 0 (f i)
  have hgv : g v = 0 := by
    show cond (beqN v u) 0 (f v) = 0
    rw [beqN_false_of_ne huv.symm]; exact hfv
  have hsplit2 := sumN_split_one hv g
  rw [hgv, Nat.zero_add] at hsplit2
  let h : Nat → Nat := fun i => cond (beqN i v) 0 (g i)
  have h_eq : sumN n f = sumN n h := by rw [hsplit1, hsplit2]
  have h_le : sumN n h ≤ sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 1)) := by
    apply sumN_le
    intro i hi
    show cond (beqN i v) 0 (cond (beqN i u) 0 (f i)) ≤ cond (beqN i u) 0 (cond (beqN i v) 0 1)
    cases beqN i u
    · cases beqN i v
      · exact hf i hi
      · exact Nat.le_refl 0
    · cases beqN i v
      · exact Nat.le_refl 0
      · exact Nat.le_refl 0
  have h_ones : sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 1)) + 2 = n := by
    have ha := sumN_split_one hu (fun _ => 1)
    rw [sumN_const, Nat.mul_one] at ha
    have hb := sumN_split_one hv (fun i => cond (beqN i u) 0 1)
    have hvu : beqN v u = false := beqN_false_of_ne huv.symm
    have hbv : cond (beqN v u) 0 1 = 1 := by rw [hvu]; rfl
    rw [hbv] at hb
    have hc : sumN n (fun i => cond (beqN i v) 0 (cond (beqN i u) 0 1)) =
              sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 1)) := by
      apply sumN_congr
      intro i _
      cases beqN i u <;> cases beqN i v <;> rfl
    rw [hc] at hb
    rw [hb] at ha
    rw [← Nat.add_assoc 1 1] at ha
    rw [Nat.add_comm _ 2]
    exact ha.symm
  have h_le2 : sumN n f + 2 ≤ n := by
    rw [h_eq]
    have hstep := Nat.add_le_add_right h_le 2
    rw [h_ones] at hstep
    exact hstep
  exact le_sub_of_add_le_z h_le2

/-- Bound on `{0, 1}`-indicators vanishing at 3 pairwise distinct indices `u, v, w < n` (literal `[]`!). -/
theorem sumN_le_sub_three {n u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (f : Nat → Nat) (hf : ∀ i, i < n → f i ≤ 1) (hfu : f u = 0) (hfv : f v = 0) (hfw : f w = 0) :
    sumN n f ≤ n - 3 := by
  have hs1 := sumN_split_one hu f
  rw [hfu, Nat.zero_add] at hs1
  let g1 : Nat → Nat := fun i => cond (beqN i u) 0 (f i)
  have hg1v : g1 v = 0 := by show cond (beqN v u) 0 (f v) = 0; rw [beqN_false_of_ne huv.symm]; exact hfv
  have hs2 := sumN_split_one hv g1
  rw [hg1v, Nat.zero_add] at hs2
  let g2 : Nat → Nat := fun i => cond (beqN i v) 0 (g1 i)
  have hg2w : g2 w = 0 := by
    show cond (beqN w v) 0 (cond (beqN w u) 0 (f w)) = 0
    rw [beqN_false_of_ne hvw.symm, beqN_false_of_ne huw.symm]; exact hfw
  have hs3 := sumN_split_one hw g2
  rw [hg2w, Nat.zero_add] at hs3
  let g3 : Nat → Nat := fun i => cond (beqN i w) 0 (g2 i)
  have h_eq : sumN n f = sumN n g3 := by rw [hs1, hs2, hs3]
  have h_le : sumN n g3 ≤ sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 (cond (beqN i w) 0 1))) := by
    apply sumN_le; intro i hi
    show cond (beqN i w) 0 (cond (beqN i v) 0 (cond (beqN i u) 0 (f i))) ≤
         cond (beqN i u) 0 (cond (beqN i v) 0 (cond (beqN i w) 0 1))
    cases beqN i u <;> cases beqN i v <;> cases beqN i w
    · exact hf i hi
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
  have h_ones : sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 (cond (beqN i w) 0 1))) + 3 = n := by
    have ha := sumN_split_one hu (fun _ => 1)
    rw [sumN_const, Nat.mul_one] at ha
    have hb := sumN_split_one hv (fun i => cond (beqN i u) 0 1)
    have hbv : cond (beqN v u) 0 1 = 1 := by rw [beqN_false_of_ne huv.symm]; rfl
    rw [hbv] at hb
    have hc := sumN_split_one hw (fun i => cond (beqN i v) 0 (cond (beqN i u) 0 1))
    have hcw : cond (beqN w v) 0 (cond (beqN w u) 0 1) = 1 := by
      rw [beqN_false_of_ne hvw.symm, beqN_false_of_ne huw.symm]; rfl
    rw [hcw] at hc
    have hswap : sumN n (fun i => cond (beqN i w) 0 (cond (beqN i v) 0 (cond (beqN i u) 0 1))) =
                 sumN n (fun i => cond (beqN i u) 0 (cond (beqN i v) 0 (cond (beqN i w) 0 1))) := by
      apply sumN_congr; intro i _
      cases beqN i u <;> cases beqN i v <;> cases beqN i w <;> rfl
    rw [hswap] at hc
    rw [hc] at hb
    rw [hb] at ha
    rw [← Nat.add_assoc 1 1, ← Nat.add_assoc 2 1] at ha
    rw [Nat.add_comm _ 3]
    exact ha.symm
  have h_le3 : sumN n f + 3 ≤ n := by
    rw [h_eq]
    have hstep := Nat.add_le_add_right h_le 3
    rw [h_ones] at hstep
    exact hstep
  exact le_sub_of_add_le_z h_le3

/-- Pure `Nat` `≤` Boolean helper avoiding `Nat.ble_eq` (`propext`). -/
def bleN : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => bleN a b

theorem le_of_bleN_true : ∀ {a b : Nat}, bleN a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (le_of_bleN_true h)

theorem lt_of_bleN_false : ∀ {a b : Nat}, bleN a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (lt_of_bleN_false h)

/-- Pure `Nat` absolute distance `|a - b|` (zero `Int`, zero `Quot.sound`, literal `[]`!). -/
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a :=
  Nat.add_comm (a - b) (b - a)

theorem natDist_le_of_bounds {a b d : Nat} (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    natDist a b ≤ d := by
  unfold natDist
  cases hba : bleN b a
  · have hlt : a < b := lt_of_bleN_false hba
    have h0 : a - b = 0 := sub_eq_zero_of_le_z (Nat.le_of_lt hlt)
    rw [h0, Nat.zero_add]
    exact sub_le_of_le_add_z h2
  · have hle : b ≤ a := le_of_bleN_true hba
    have h0 : b - a = 0 := sub_eq_zero_of_le_z hle
    rw [h0, Nat.add_zero]
    exact sub_le_of_le_add_z h1

theorem natDist_bounds {a b : Nat} : a ≤ b + natDist a b ∧ b ≤ a + natDist a b := by
  unfold natDist
  cases hba : bleN b a
  · have hab : a ≤ b := Nat.le_of_lt (lt_of_bleN_false hba)
    have h0 : a - b = 0 := sub_eq_zero_of_le_z hab
    rw [h0, Nat.zero_add]
    exact ⟨Nat.le_trans hab (Nat.le_add_right b _), by rw [Nat.add_comm, sub_add_cancel_z hab]; exact Nat.le_refl b⟩
  · have hle : b ≤ a := le_of_bleN_true hba
    have h0 : b - a = 0 := sub_eq_zero_of_le_z hle
    rw [h0, Nat.add_zero]
    exact ⟨by rw [Nat.add_comm, sub_add_cancel_z hle]; exact Nat.le_refl a, Nat.le_trans hle (Nat.le_add_right a _)⟩

/-- Triangle inequality for `natDist` over finite sums `sumN` (literal `[]`!). -/
theorem natDist_sumN_le (n : Nat) (f g : Nat → Nat) :
    natDist (sumN n f) (sumN n g) ≤ sumN n (fun i => natDist (f i) (g i)) := by
  apply natDist_le_of_bounds
  · rw [← sumN_add]
    exact sumN_le (fun i _ => (natDist_bounds (a := f i) (b := g i)).1)
  · rw [← sumN_add]
    exact sumN_le (fun i _ => (natDist_bounds (a := f i) (b := g i)).2)

end ZykovMaster
