/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
THEOREM 4: Universal Plotkin Bound — both general q-ary Plotkin bound
(q * d > (q - 1) * n -> |C| * (q * d - (q - 1) * n) <= q * d) and
sharpened binary Plotkin bounds (even/odd parity refinement and
|C| <= 2 * floor(d / (2d - n)) for all d <= n < 2d).
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.Basic

namespace CodingTheory

/-! ### Part 1: Pure-`Nat` quadratic inequalities (Cauchy-Schwarz & binary AM-GM) -/

/-- Pure `Nat` AM-GM: `2 * a * b ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : (a + k) * (a + k) = a * a + 2 * a * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : a * k + k * a = 2 * a * k := by
        rw [Nat.mul_comm k a, Nat.two_mul, Nat.add_mul]
      rw [← Nat.add_assoc, Nat.add_assoc (a * a), h2]
    have hL : 2 * a * (a + k) = 2 * a * a + 2 * a * k := Nat.mul_add (2 * a) a k
    have h2a : 2 * a * a = a * a + a * a := by rw [Nat.two_mul, Nat.add_mul]
    rw [hEq, hL, h2a]
    omega
  · have hle : b ≤ a := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hEq : (b + k) * (b + k) = b * b + 2 * b * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : b * k + k * b = 2 * b * k := by
        rw [Nat.mul_comm k b, Nat.two_mul, Nat.add_mul]
      rw [← Nat.add_assoc, Nat.add_assoc (b * b), h2]
    have hL : 2 * (b + k) * b = 2 * b * b + 2 * b * k := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (2 * k) b, Nat.mul_left_comm, ← Nat.mul_assoc]
    have h2b : 2 * b * b = b * b + b * b := by rw [Nat.two_mul, Nat.add_mul]
    rw [hEq, hL, h2b]
    omega

/-- Pure `Nat` Cauchy-Schwarz inequality over finite lists:
`(l.sum)^2 ≤ l.length * ∑ x ∈ l, x^2`. -/
theorem cauchy_schwarz_nat (l : List Nat) :
    l.sum * l.sum ≤ l.length * (l.map (fun x => x * x)).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hcross : 2 * a * xs.sum ≤ xs.length * (a * a) + (xs.map (fun x => x * x)).sum := by
      clear ih
      induction xs with
      | nil => simp
      | cons b ys ihy =>
        simp only [List.sum_cons, List.length_cons, List.map_cons]
        have hab := two_mul_le_sq_add_sq a b
        have hstep : 2 * a * (b + ys.sum) = 2 * a * b + 2 * a * ys.sum := Nat.mul_add (2 * a) b ys.sum
        have hrhs : (ys.length + 1) * (a * a) + (b * b + (ys.map (fun x => x * x)).sum) =
            (a * a + b * b) + (ys.length * (a * a) + (ys.map (fun x => x * x)).sum) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hstep, hrhs]
        exact Nat.add_le_add hab ihy
    have hlhs : (a + xs.sum) * (a + xs.sum) = a * a + 2 * a * xs.sum + xs.sum * xs.sum := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : a * xs.sum + xs.sum * a = 2 * a * xs.sum := by
        rw [Nat.mul_comm xs.sum a, Nat.two_mul, Nat.add_mul]
      rw [← Nat.add_assoc, Nat.add_assoc (a * a), h2]
    have hrhs : (xs.length + 1) * (a * a + (xs.map (fun x => x * x)).sum) =
        a * a + (xs.length * (a * a) + (xs.map (fun x => x * x)).sum) +
          xs.length * (xs.map (fun x => x * x)).sum := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    rw [hlhs, hrhs]
    have h1 := Nat.add_le_add_left hcross (a * a)
    exact Nat.add_le_add h1 ih

/-- Sharpened binary AM-GM for odd totals: if `a + b = M` and `M % 2 = 1`,
then `4 * a * b + 1 ≤ M * M`. -/
theorem four_mul_le_sq_sub_one_of_odd {a b M : Nat} (hsum : a + b = M) (hodd : M % 2 = 1) :
    4 * a * b + 1 ≤ M * M := by
  have hne : a ≠ b := by omega
  by_cases h : a < b
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have hsq : M * M = 4 * a * b + (k + 1) * (k + 1) := by
      rw [← hsum, hk]
      have h1 : a + (a + 1 + k) = 2 * a + (k + 1) := by omega
      rw [h1]
      have hL : (2 * a + (k + 1)) * (2 * a + (k + 1)) =
          4 * a * a + 4 * a * (k + 1) + (k + 1) * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add (2 * a), Nat.mul_add (k + 1)]
        have h4a : 2 * a * (2 * a) = 4 * a * a := by
          rw [Nat.mul_comm (2 * a) (2 * a)]
          have hstep : 2 * a * (2 * a) = (2 * 2) * (a * a) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
          rw [hstep, ← Nat.mul_assoc]
        have hmid : 2 * a * (k + 1) + (k + 1) * (2 * a) = 4 * a * (k + 1) := by
          rw [Nat.mul_comm (k + 1) (2 * a), ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [h4a, ← Nat.add_assoc, Nat.add_assoc (4 * a * a), hmid]
      have hR : 4 * a * (a + 1 + k) = 4 * a * a + 4 * a * (k + 1) := by
        have h2 : a + 1 + k = a + (k + 1) := by omega
        rw [h2, Nat.mul_add]
      rw [hL, hR]
    have hpos : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    rw [hsq]
    exact Nat.add_le_add_left hpos _
  · have hlt : b < a := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsq : M * M = 4 * a * b + (k + 1) * (k + 1) := by
      rw [← hsum, hk]
      have h1 : b + 1 + k + b = 2 * b + (k + 1) := by omega
      rw [h1]
      have hL : (2 * b + (k + 1)) * (2 * b + (k + 1)) =
          4 * b * b + 4 * b * (k + 1) + (k + 1) * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add (2 * b), Nat.mul_add (k + 1)]
        have h4b : 2 * b * (2 * b) = 4 * b * b := by
          have hstep : 2 * b * (2 * b) = (2 * 2) * (b * b) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm b 2 b, ← Nat.mul_assoc]
          rw [hstep, ← Nat.mul_assoc]
        have hmid : 2 * b * (k + 1) + (k + 1) * (2 * b) = 4 * b * (k + 1) := by
          rw [Nat.mul_comm (k + 1) (2 * b), ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [h4b, ← Nat.add_assoc, Nat.add_assoc (4 * b * b), hmid]
      have hR : 4 * (b + 1 + k) * b = 4 * b * b + 4 * b * (k + 1) := by
        have h2 : b + 1 + k = b + (k + 1) := by omega
        rw [h2, Nat.mul_add, Nat.add_mul, Nat.mul_comm (4 * (k + 1)) b, Nat.mul_left_comm, ← Nat.mul_assoc]
      rw [hL, hR]
    have hpos : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    rw [hsq]
    exact Nat.add_le_add_left hpos _

/-! ### Part 2: Pairwise Hamming distance double-counting -/

/-- Total sum of Hamming distances over all ordered pairs `(u, v) ∈ C × C`. -/
def sumPairDist {q n : Nat} (C : List (Word q n)) : Nat :=
  (C.map (fun u => (C.map (fun v => Word.hammingDist u v)).sum)).sum

private theorem sum_perm_nat {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm y x]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Lower bound on `sumPairDist C` from minimum distance `d` and duplicate-freeness. -/
theorem sumPairDist_ge_minDist {q n d : Nat}
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length * ((C.length - 1) * d) ≤ sumPairDist C := by
  unfold sumPairDist
  have hrow : ∀ u ∈ C, (C.length - 1) * d ≤ (C.map (fun v => Word.hammingDist u v)).sum := by
    intro u hu
    have hperm : (u :: eraseElem u C).Perm C := perm_cons_eraseElem hu
    have hsum_eq : (C.map (fun v => Word.hammingDist u v)).sum =
        ((eraseElem u C).map (fun v => Word.hammingDist u v)).sum := by
      rw [← sum_perm_nat (hperm.map (fun v => Word.hammingDist u v)),
          List.map_cons, List.sum_cons, Word.hammingDist_self, Nat.zero_add]
    rw [hsum_eq]
    have hlen : (eraseElem u C).length = C.length - 1 := by
      have h := length_eraseElem_of_mem hu
      omega
    have hle : ((eraseElem u C).map (fun _ => d)).sum ≤
        ((eraseElem u C).map (fun v => Word.hammingDist u v)).sum := by
      refine sum_map_le_nat ?_
      intro v hv
      have hvC : v ∈ C := mem_of_mem_eraseElem hv
      have hne : u ≠ v := by
        intro hEq
        subst hEq
        have hnot : u ∉ eraseElem u C := by
          clear hv hvC hperm hsum_eq hlen hdist
          induction C with
          | nil => cases hu
          | cons y ys ih =>
            have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
            simp only [eraseElem]
            by_cases hyu : y = u
            · subst hyu
              simp only [↓reduceIte]
              exact hy_not
            · simp only [hyu, ↓reduceIte]
              cases hu with
              | head => exact absurd rfl hyu
              | tail _ hu_ys =>
                intro hmem
                cases hmem with
                | head => exact hyu rfl
                | tail _ hmem' => exact ih hys_nd hu_ys hmem'
        exact hnot hv
      exact hdist u hu v hvC hne
    rw [sum_map_const_nat, hlen] at hle
    exact hle
  have htotal : (C.map (fun _ => (C.length - 1) * d)).sum ≤
      (C.map (fun u => (C.map (fun v => Word.hammingDist u v)).sum)).sum :=
    sum_map_le_nat hrow
  rw [sum_map_const_nat] at htotal
  exact htotal

/-- Head symbol and tail word projections for `Word q (n + 1)`. -/
def headSym {q n : Nat} : Word q (n + 1) → Fin q
  | .cons a _ => a

def tailWord {q n : Nat} : Word q (n + 1) → Word q n
  | .cons _ u => u

/-- Pairwise disagreement count on the first coordinate of `C`. -/
def headPairDist {q n : Nat} (C : List (Word q (n + 1))) : Nat :=
  (C.map (fun u => (C.map (fun v => if headSym u = headSym v then 0 else 1)).sum)).sum

/-- Pairwise agreement count on the first coordinate of `C`. -/
def headPairEq {q n : Nat} (C : List (Word q (n + 1))) : Nat :=
  (C.map (fun u => (C.map (fun v => if headSym u = headSym v then 1 else 0)).sum)).sum

/-- Number of words in `C` whose first coordinate equals `a`. -/
def countHead {q n : Nat} (a : Fin q) (C : List (Word q (n + 1))) : Nat :=
  (C.map (fun w => if headSym w = a then 1 else 0)).sum

theorem sumPairDist_zero {q : Nat} (C : List (Word q 0)) : sumPairDist C = 0 := by
  unfold sumPairDist
  have h1 : ∀ u ∈ C, (C.map (fun v => Word.hammingDist u v)).sum = 0 := by
    intro u _
    have h2 : (C.map (fun v => Word.hammingDist u v)).sum = (C.map (fun _ => 0)).sum := by
      refine sum_map_congr ?_
      intro v _
      cases u; cases v; rfl
    rw [h2, sum_map_const_nat, Nat.mul_zero]
  rw [sum_map_congr h1, sum_map_const_nat, Nat.mul_zero]

theorem sumPairDist_succ {q n : Nat} (C : List (Word q (n + 1))) :
    sumPairDist C = headPairDist C + sumPairDist (C.map tailWord) := by
  unfold sumPairDist headPairDist
  have hinner : ∀ u ∈ C,
      (C.map (fun v => Word.hammingDist u v)).sum =
        (C.map (fun v => if headSym u = headSym v then 0 else 1)).sum +
        ((C.map tailWord).map (fun v' => Word.hammingDist (tailWord u) v')).sum := by
    intro u _
    rw [List.map_map]
    rw [← sum_map_add_nat]
    refine sum_map_congr ?_
    intro v _
    cases u; cases v; rfl
  rw [sum_map_congr hinner, sum_map_add_nat, List.map_map]
  rfl

theorem headPairDist_add_headPairEq {q n : Nat} (C : List (Word q (n + 1))) :
    headPairDist C + headPairEq C = C.length * C.length := by
  unfold headPairDist headPairEq
  rw [← sum_map_add_nat]
  have hrow : ∀ u ∈ C,
      (C.map (fun v => if headSym u = headSym v then 0 else 1)).sum +
      (C.map (fun v => if headSym u = headSym v then 1 else 0)).sum = C.length := by
    intro u _
    rw [← sum_map_add_nat]
    have h1 : (C.map (fun v => (if headSym u = headSym v then 0 else 1) +
        (if headSym u = headSym v then 1 else 0))).sum = (C.map (fun _ => 1)).sum := by
      refine sum_map_congr ?_
      intro v _
      by_cases h : headSym u = headSym v <;> simp [h]
    rw [h1, sum_map_const_nat, Nat.mul_one]
  rw [sum_map_congr hrow, sum_map_const_nat]

private theorem sum_map_swap_nat {α : Type u} {β : Type v}
    (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons b bs ih2 => rw [List.map_cons, List.sum_cons, ← ih2, Nat.add_zero]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add_nat]

private theorem sum_finRange_ite_eq {q : Nat} (x : Fin q) (c : Nat) :
    ((List.finRange q).map (fun a => if x = a then c else 0)).sum = c := by
  have hperm : (x :: eraseElem x (List.finRange q)).Perm (List.finRange q) :=
    perm_cons_eraseElem (finRange_mem x)
  rw [← sum_perm_nat (hperm.map (fun a => if x = a then c else 0)),
      List.map_cons, List.sum_cons]
  simp only [↓reduceIte]
  have hzero : ((eraseElem x (List.finRange q)).map (fun a => if x = a then c else 0)).sum = 0 := by
    have hnd := finRange_nodup q
    have hnot : x ∉ eraseElem x (List.finRange q) := by
      -- Prove from nodup of finRange q
      have hgen : ∀ (l : List (Fin q)), l.Nodup → x ∈ l → x ∉ eraseElem x l := by
        intro l hl hmem
        induction l with
        | nil => cases hmem
        | cons y ys ih =>
          have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hl
          simp only [eraseElem]
          by_cases hyx : y = x
          · subst hyx; simp [hy_not]
          · simp only [hyx, ↓reduceIte]
            cases hmem with
            | head => exact absurd rfl hyx
            | tail _ hm =>
              intro hx'
              cases hx' with
              | head => exact hyx rfl
              | tail _ hx'' => exact ih hys_nd hm hx''
      exact hgen (List.finRange q) hnd (finRange_mem x)
    have hcongr : ((eraseElem x (List.finRange q)).map (fun a => if x = a then c else 0)).sum =
        ((eraseElem x (List.finRange q)).map (fun _ => 0)).sum := by
      refine sum_map_congr ?_
      intro a ha
      have hne : x ≠ a := fun h => hnot (h ▸ ha)
      simp [hne]
    rw [hcongr, sum_map_const_nat, Nat.mul_zero]
  rw [hzero, Nat.add_zero]

theorem sum_countHead {q n : Nat} (C : List (Word q (n + 1))) :
    ((List.finRange q).map (fun a => countHead a C)).sum = C.length := by
  unfold countHead
  rw [← sum_map_swap_nat]
  have h1 : ∀ w ∈ C, ((List.finRange q).map (fun a => if headSym w = a then 1 else 0)).sum = 1 :=
    fun w _ => sum_finRange_ite_eq (headSym w) 1
  rw [sum_map_congr h1, sum_map_const_nat, Nat.mul_one]

theorem sum_countHead_sq {q n : Nat} (C : List (Word q (n + 1))) :
    ((List.finRange q).map (fun a => countHead a C * countHead a C)).sum = headPairEq C := by
  have hmul : ∀ a : Fin q,
      countHead a C * countHead a C =
        (C.map (fun u => if headSym u = a then countHead a C else 0)).sum := by
    intro a
    have hstep : (C.map (fun u => if headSym u = a then countHead a C else 0)).sum =
        (C.map (fun u => (if headSym u = a then 1 else 0) * countHead a C)).sum := by
      refine sum_map_congr ?_
      intro u _
      by_cases h : headSym u = a <;> simp [h]
    rw [hstep]
    have hmul_sum : ∀ (l : List (Word q (n + 1))) (k : Nat),
        (l.map (fun u => if headSym u = a then 1 else 0)).sum * k =
          (l.map (fun u => (if headSym u = a then 1 else 0) * k)).sum := by
      intro l k
      induction l with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]
    exact hmul_sum C (countHead a C)
  rw [sum_map_congr (fun a _ => hmul a), ← sum_map_swap_nat]
  unfold headPairEq
  refine sum_map_congr ?_
  intro u _
  have hcongr :
      ((List.finRange q).map (fun a => if headSym u = a then countHead a C else 0)).sum =
      ((List.finRange q).map (fun a => if headSym u = a then countHead (headSym u) C else 0)).sum := by
    refine sum_map_congr ?_
    intro a _
    by_cases h : headSym u = a
    · rw [h]
    · simp [h]
  rw [hcongr, sum_finRange_ite_eq (headSym u) (countHead (headSym u) C)]
  unfold countHead
  refine sum_map_congr ?_
  intro v _
  by_cases h : headSym u = headSym v
  · rw [h]
  · have h' : headSym v ≠ headSym u := fun hv => h hv.symm
    simp [h, h']

/-- Column upper bound (general `q`): `q * headPairDist C ≤ (q - 1) * |C|^2`. -/
theorem q_mul_headPairDist_le {q n : Nat} (hq : 1 ≤ q) (C : List (Word q (n + 1))) :
    q * headPairDist C ≤ (q - 1) * (C.length * C.length) := by
  have hcs := cauchy_schwarz_nat ((List.finRange q).map (fun a => countHead a C))
  rw [sum_countHead, List.length_map, finRange_length, List.map_map] at hcs
  have hsq : ((List.finRange q).map ((fun x => x * x) ∘ fun a => countHead a C)).sum =
      headPairEq C := sum_countHead_sq C
  rw [hsq] at hcs
  have htot := headPairDist_add_headPairEq C
  have hmul : q * headPairDist C + q * headPairEq C = q * (C.length * C.length) := by
    rw [← Nat.mul_add, htot]
  have hsplit : q * (C.length * C.length) = (q - 1) * (C.length * C.length) + C.length * C.length := by
    have hq_eq : (q - 1) + 1 = q := Nat.sub_add_cancel hq
    calc q * (C.length * C.length)
        = ((q - 1) + 1) * (C.length * C.length) := by rw [hq_eq]
      _ = (q - 1) * (C.length * C.length) + 1 * (C.length * C.length) := Nat.add_mul _ _ _
      _ = (q - 1) * (C.length * C.length) + C.length * C.length := by rw [Nat.one_mul]
  omega

/-- Total pairwise distance upper bound (general `q`):
`q * sumPairDist C ≤ n * (q - 1) * |C|^2`. -/
theorem q_mul_sumPairDist_le {q : Nat} (hq : 1 ≤ q) :
    ∀ {n : Nat} (C : List (Word q n)),
      q * sumPairDist C ≤ n * (q - 1) * (C.length * C.length)
  | 0, C => by
    rw [sumPairDist_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | n + 1, C => by
    rw [sumPairDist_succ, Nat.mul_add]
    have hhead := q_mul_headPairDist_le hq C
    have htail := q_mul_sumPairDist_le hq (C.map tailWord)
    rw [List.length_map] at htail
    have hsum := Nat.add_le_add hhead htail
    have hrhs : (q - 1) * (C.length * C.length) + n * (q - 1) * (C.length * C.length) =
        (n + 1) * (q - 1) * (C.length * C.length) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm]
    rw [hrhs] at hsum
    exact hsum

/-! ### Part 3: Universal `q`-ary & Binary Plotkin Bounds -/

/-- **THEOREM 4A — Universal `q`-ary Plotkin Bound (all `q ≥ 1, n, d` with `q * d > (q - 1) * n`)**:
Any duplicate-free code `C ⊆ (Fin q)^n` of minimum distance `≥ d` satisfies
`|C| * (q * d - (q - 1) * n) ≤ q * d`. -/
theorem plotkin_bound_qary_all_qnd {q n d : Nat}
    (hq : 1 ≤ q) (hregime : (q - 1) * n < q * d)
    (C : List (Word q n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length * (q * d - (q - 1) * n) ≤ q * d := by
  cases hlen : C.length with
  | zero => simp
  | succ m =>
    have hlow := sumPairDist_ge_minDist C hnd hdist
    have hup := q_mul_sumPairDist_le hq C
    rw [hlen] at hlow hup
    have hchain : q * ((m + 1) * (m * d)) ≤ n * (q - 1) * ((m + 1) * (m + 1)) := by
      have h1 : q * ((m + 1) * (m * d)) ≤ q * sumPairDist C := by
        simpa [Nat.add_sub_cancel] using Nat.mul_le_mul_left q hlow
      exact Nat.le_trans h1 hup
    have hcancel : (m + 1) * (q * (m * d)) ≤ (m + 1) * (n * (q - 1) * (m + 1)) := by
      have hL : (m + 1) * (q * (m * d)) = q * ((m + 1) * (m * d)) := by
        rw [Nat.mul_left_comm]
      have hR : (m + 1) * (n * (q - 1) * (m + 1)) = n * (q - 1) * ((m + 1) * (m + 1)) := by
        rw [Nat.mul_comm (m + 1), Nat.mul_assoc]
      rw [hL, hR]
      exact hchain
    have hcore : q * (m * d) ≤ n * (q - 1) * (m + 1) :=
      Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos m)
    -- Rewrite in terms of M = m + 1: q * d * m ≤ (q - 1) * n * (m + 1)
    have h1 : (m + 1) * (q * d) = q * (m * d) + q * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (q * d), Nat.mul_assoc q d m, Nat.mul_comm d m]
    have h2 : (m + 1) * ((q - 1) * n) = n * (q - 1) * (m + 1) := by
      rw [Nat.mul_comm (m + 1), Nat.mul_comm (q - 1) n]
    have h3 : (m + 1) * (q * d - (q - 1) * n) + (m + 1) * ((q - 1) * n) = (m + 1) * (q * d) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hregime)]
    omega

/-- **THEOREM 4B — Universal Binary Plotkin Bound (all `n, d` with `2 * d > n`)**:
Any binary code `C ⊆ (Fin 2)^n` of minimum distance `≥ d` satisfies
`|C| * (2 * d - n) ≤ 2 * d`. -/
theorem plotkin_bound_binary_all_nd {n d : Nat}
    (hregime : n < 2 * d)
    (C : List (Word 2 n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length * (2 * d - n) ≤ 2 * d := by
  have h := plotkin_bound_qary_all_qnd (q := 2) (by decide) (by omega) C hnd hdist
  simpa using h

/-! ### Part 4: Sharpened Binary Plotkin Bound (odd-cardinality & `2 * ⌊d / (2d - n)⌋` forms) -/

private theorem headPairDist_binary_eq_two_mul {n : Nat} (C : List (Word 2 (n + 1))) :
    let c0 := countHead ⟨0, by decide⟩ C
    let c1 := countHead ⟨1, by decide⟩ C
    c0 + c1 = C.length ∧ headPairDist C = 2 * c0 * c1 := by
  have hfin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hsum := sum_countHead C
  rw [hfin2] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  have hsq := sum_countHead_sq C
  rw [hfin2] at hsq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsq
  have htot := headPairDist_add_headPairEq C
  rw [← hsq] at htot
  refine ⟨hsum, ?_⟩
  have hexp : C.length * C.length =
      countHead ⟨0, by decide⟩ C * countHead ⟨0, by decide⟩ C +
      countHead ⟨1, by decide⟩ C * countHead ⟨1, by decide⟩ C +
      2 * countHead ⟨0, by decide⟩ C * countHead ⟨1, by decide⟩ C := by
    have hsq_gen : ∀ a b : Nat, (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
      intro a b
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : a * b + b * a = 2 * a * b := by
        rw [Nat.mul_comm b a, Nat.two_mul, Nat.add_mul]
      omega
    rw [← hsum]
    exact hsq_gen (countHead ⟨0, by decide⟩ C) (countHead ⟨1, by decide⟩ C)
  omega

/-- Sharpened binary upper bound when `|C|` is odd:
`2 * sumPairDist C ≤ n * (|C| * |C| - 1)`. -/
theorem two_mul_sumPairDist_le_odd :
    ∀ {n : Nat} (C : List (Word 2 n)),
      C.length % 2 = 1 →
      2 * sumPairDist C ≤ n * (C.length * C.length - 1)
  | 0, C, _ => by
    rw [sumPairDist_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | n + 1, C, hodd => by
    rw [sumPairDist_succ, Nat.mul_add]
    have ⟨hsum, hheadEq⟩ := headPairDist_binary_eq_two_mul C
    have hcol : 2 * headPairDist C ≤ C.length * C.length - 1 := by
      have h4 := four_mul_le_sq_sub_one_of_odd hsum hodd
      rw [hheadEq]
      have h22 : 2 * (2 * countHead ⟨0, by decide⟩ C * countHead ⟨1, by decide⟩ C) =
          4 * countHead ⟨0, by decide⟩ C * countHead ⟨1, by decide⟩ C := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h22]
      omega
    have htail := two_mul_sumPairDist_le_odd (C.map tailWord) (by rw [List.length_map]; exact hodd)
    rw [List.length_map] at htail
    have hcomb := Nat.add_le_add hcol htail
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (n * _)]
    exact hcomb

/-- **THEOREM 4C — Sharpened Odd-Cardinality Binary Plotkin Bound**:
If `|C|` is odd and `|C| ≥ 3`, then `|C| * (2 * d - n) ≤ n` (strictly tighter than `2 * d`). -/
theorem plotkin_bound_binary_odd_sharpened {n d : Nat}
    (hregime : n < 2 * d)
    (C : List (Word 2 n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d)
    (hodd : C.length % 2 = 1) (hge3 : 3 ≤ C.length) :
    C.length * (2 * d - n) ≤ n := by
  have hlow := sumPairDist_ge_minDist C hnd hdist
  have hup := two_mul_sumPairDist_le_odd C hodd
  have hM1 : 1 ≤ C.length := by omega
  have hsq : C.length * C.length - 1 = (C.length - 1) * (C.length + 1) := by
    have h1 : (C.length - 1) * (C.length + 1) + 1 = C.length * C.length := by
      have hCk : C.length = (C.length - 1) + 1 := by omega
      have hgen : ∀ k : Nat, k * (k + 2) + 1 = (k + 1) * (k + 1) := by
        intro k
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have h2 : C.length + 1 = (C.length - 1) + 2 := by omega
      rw [h2, hgen (C.length - 1), ← hCk]
    omega
  rw [hsq] at hup
  have hchain : 2 * (C.length * ((C.length - 1) * d)) ≤ n * ((C.length - 1) * (C.length + 1)) :=
    Nat.le_trans (Nat.mul_le_mul_left 2 hlow) hup
  have hcancel : (C.length - 1) * (C.length * (2 * d)) ≤ (C.length - 1) * (n * (C.length + 1)) := by
    have hL : (C.length - 1) * (C.length * (2 * d)) = 2 * (C.length * ((C.length - 1) * d)) := by
      rw [Nat.mul_left_comm (C.length - 1), Nat.mul_left_comm (C.length - 1) 2 d,
          Nat.mul_left_comm C.length 2]
    have hR : (C.length - 1) * (n * (C.length + 1)) = n * ((C.length - 1) * (C.length + 1)) := by
      rw [Nat.mul_left_comm]
    rw [hL, hR]
    exact hchain
  have hcore : C.length * (2 * d) ≤ n * (C.length + 1) :=
    Nat.le_of_mul_le_mul_left hcancel (by omega : 0 < C.length - 1)
  have hsplit : C.length * (2 * d - n) + C.length * n = C.length * (2 * d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hregime)]
  have hnr : n * (C.length + 1) = C.length * n + n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n C.length]
  omega

/-- **THEOREM 4D — Full Sharpened Binary Plotkin Floor Bound (all `d ≤ n < 2 * d`)**:
`|C| ≤ 2 * (d / (2 * d - n))` for every binary code `C ⊆ (Fin 2)^n` of minimum distance `≥ d`. -/
theorem plotkin_bound_binary_floor_sharpened {n d : Nat}
    (hdn : d ≤ n) (hregime : n < 2 * d)
    (C : List (Word 2 n)) (hnd : C.Nodup) (hdist : Word.HasMinDist C d) :
    C.length ≤ 2 * (d / (2 * d - n)) := by
  have hpos : 0 < 2 * d - n := by omega
  by_cases hsmall : C.length ≤ 2
  · have hq1 : 1 ≤ d / (2 * d - n) := by
      have hle : 2 * d - n ≤ d := by omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.one_mul]; exact hle)
    omega
  · by_cases heven : C.length % 2 = 0
    · have hbase := plotkin_bound_binary_all_nd hregime C hnd hdist
      let k := C.length / 2
      have hM : C.length = 2 * k := by omega
      rw [hM] at hbase ⊢
      have hk : k * (2 * d - n) ≤ d := by
        have h1 : 2 * (k * (2 * d - n)) ≤ 2 * d := by
          rw [← Nat.mul_assoc]; exact hbase
        exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 2)
      have hkdiv : k ≤ d / (2 * d - n) := (Nat.le_div_iff_mul_le hpos).mpr hk
      omega
    · have hodd : C.length % 2 = 1 := by omega
      have hge3 : 3 ≤ C.length := by omega
      have hsh := plotkin_bound_binary_odd_sharpened hregime C hnd hdist hodd hge3
      let k := C.length / 2
      have hM : C.length = 2 * k + 1 := by omega
      have hplus : (2 * k + 2) * (2 * d - n) ≤ 2 * d := by
        rw [hM] at hsh
        have hstep : (2 * k + 2) * (2 * d - n) = (2 * k + 1) * (2 * d - n) + (2 * d - n) := by
          have h22 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
          rw [h22, Nat.add_mul, Nat.one_mul]
        omega
      have hk1 : (k + 1) * (2 * d - n) ≤ d := by
        have h1 : 2 * ((k + 1) * (2 * d - n)) ≤ 2 * d := by
          have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [← Nat.mul_assoc, h2]
          exact hplus
        exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 2)
      have hkdiv : k + 1 ≤ d / (2 * d - n) := (Nat.le_div_iff_mul_le hpos).mpr hk1
      omega

end CodingTheory
