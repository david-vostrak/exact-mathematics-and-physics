/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 David Vostřák
THEOREM 5: Universal Exact Binary MacWilliams Weight-Enumerator Identity
for ALL n : Nat, ALL binary linear codes C <= F_2^n, and ALL x, y : Int:
    |C| * W_{C^perp}(x, y) = W_C(x + y, x - y)
together with the Constructive Character Orthogonality Law, Exact Hadamard
Transform Identity, Universal Dimension-Duality Law |C| * |C^perp| = 2^n,
Double Duality (C^perp)^perp = C, and Self-Dual Invariance.
Choice-free, Init-only Lean 4.34.1.
-/

import CodingTheory.Basic

namespace CodingTheory

/-! ### Part 1: Binary words `BWord n` and `F_2^n` vector space structure -/

/-- A binary word of length `n` over `F_2` (`Bool`). -/
inductive BWord : Nat → Type where
  | nil : BWord 0
  | cons : Bool → BWord n → BWord (n + 1)

namespace BWord

/-- Constructive decidable equality on `BWord n`. -/
def bwordDecEq : ∀ {n : Nat} (u v : BWord n), Decidable (u = v)
  | 0, .nil, .nil => isTrue rfl
  | _ + 1, .cons a u, .cons b v =>
    match instDecidableEqBool a b with
    | isFalse hne => isFalse (fun h => by cases h; exact hne rfl)
    | isTrue rfl =>
      match bwordDecEq u v with
      | isFalse hne => isFalse (fun h => by cases h; exact hne rfl)
      | isTrue rfl => isTrue rfl

instance {n : Nat} : DecidableEq (BWord n) := bwordDecEq

/-- All `2^n` binary words of length `n`. -/
def allBWords : (n : Nat) → List (BWord n)
  | 0 => [.nil]
  | n + 1 => (allBWords n).map (.cons false) ++ (allBWords n).map (.cons true)

theorem allBWords_length (n : Nat) : (allBWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBWords, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

theorem allBWords_mem : ∀ {n : Nat} (w : BWord n), w ∈ allBWords n
  | 0, .nil => List.Mem.head _
  | _ + 1, .cons b u => by
    simp only [allBWords, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨u, allBWords_mem u, rfl⟩
    · exact Or.inr ⟨u, allBWords_mem u, rfl⟩

theorem allBWords_nodup (n : Nat) : (allBWords n).Nodup := by
  induction n with
  | zero => simp [allBWords]
  | succ n ih =>
    simp only [allBWords]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_injOn ih (fun x _ y _ h => by cases h; rfl),
            nodup_map_of_injOn ih (fun x _ y _ h => by cases h; rfl), ?_⟩
    intro z hz1 w hw2 hzw
    subst hzw
    rw [List.mem_map] at hz1 hw2
    rcases hz1 with ⟨u, _, rfl⟩
    rcases hw2 with ⟨v, _, hEq⟩
    cases hEq

/-- The all-zero binary word `0^n`. -/
def zeroWord : (n : Nat) → BWord n
  | 0 => .nil
  | n + 1 => .cons false (zeroWord n)

/-- The all-ones binary word `1^n`. -/
def onesWord : (n : Nat) → BWord n
  | 0 => .nil
  | n + 1 => .cons true (onesWord n)

/-- Componentwise addition in `F_2^n` (`xor`). -/
def xorWord : {n : Nat} → BWord n → BWord n → BWord n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (xor a b) (xorWord u v)

theorem xorWord_comm : ∀ {n : Nat} (u v : BWord n), xorWord u v = xorWord v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v => by
    simp only [xorWord, Bool.xor_comm a b, xorWord_comm u v]

theorem xorWord_assoc : ∀ {n : Nat} (u v w : BWord n),
    xorWord (xorWord u v) w = xorWord u (xorWord v w)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v, .cons c w => by
    simp only [xorWord, Bool.xor_assoc a b c, xorWord_assoc u v w]

theorem xorWord_self : ∀ {n : Nat} (u : BWord n), xorWord u u = zeroWord n
  | 0, .nil => rfl
  | _ + 1, .cons a u => by
    simp only [xorWord, zeroWord, Bool.xor_self a, xorWord_self u]

theorem xorWord_zero_left : ∀ {n : Nat} (u : BWord n), xorWord (zeroWord n) u = u
  | 0, .nil => rfl
  | _ + 1, .cons a u => by
    simp only [xorWord, zeroWord, Bool.false_xor a, xorWord_zero_left u]

theorem xorWord_zero_right : ∀ {n : Nat} (u : BWord n), xorWord u (zeroWord n) = u
  | 0, .nil => rfl
  | _ + 1, .cons a u => by
    simp only [xorWord, zeroWord, Bool.xor_false a, xorWord_zero_right u]

theorem xorWord_invol {n : Nat} (u v : BWord n) : xorWord u (xorWord u v) = v := by
  rw [← xorWord_assoc, xorWord_self, xorWord_zero_left]

/-- Exact `F_2` inner product `<u, v> = ∑_i u_i v_i (mod 2)`. -/
def dotBit : {n : Nat} → BWord n → BWord n → Bool
  | 0, .nil, .nil => false
  | _ + 1, .cons a u, .cons b v => xor (a && b) (dotBit u v)

theorem dotBit_symm : ∀ {n : Nat} (u v : BWord n), dotBit u v = dotBit v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v => by
    simp only [dotBit, Bool.and_comm a b, dotBit_symm u v]

theorem dotBit_zero_left : ∀ {n : Nat} (v : BWord n), dotBit (zeroWord n) v = false
  | 0, .nil => rfl
  | _ + 1, .cons b v => by
    simp only [dotBit, zeroWord, Bool.false_and, Bool.false_xor, dotBit_zero_left v]

theorem dotBit_zero_right {n : Nat} (u : BWord n) : dotBit u (zeroWord n) = false := by
  rw [dotBit_symm]; exact dotBit_zero_left u

private theorem bool_and_xor_left (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dotBit_xor_left : ∀ {n : Nat} (u1 u2 v : BWord n),
    dotBit (xorWord u1 u2) v = xor (dotBit u1 v) (dotBit u2 v)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons a1 u1, .cons a2 u2, .cons b v => by
    simp only [xorWord, dotBit, bool_and_xor_left, dotBit_xor_left u1 u2 v]
    exact bool_xor_four (a1 && b) (a2 && b) (dotBit u1 v) (dotBit u2 v)

theorem dotBit_xor_right {n : Nat} (u v1 v2 : BWord n) :
    dotBit u (xorWord v1 v2) = xor (dotBit u v1) (dotBit u v2) := by
  rw [dotBit_symm, dotBit_xor_left, dotBit_symm v1 u, dotBit_symm v2 u]

/-- Hamming weight `wt(u)` of a binary word. -/
def hammingWeight : {n : Nat} → BWord n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b u => (if b then 1 else 0) + hammingWeight u

theorem hammingWeight_le : ∀ {n : Nat} (u : BWord n), hammingWeight u ≤ n
  | 0, .nil => Nat.le_refl 0
  | n + 1, .cons b u => by
    simp only [hammingWeight]
    have h := hammingWeight_le u
    cases b <;> simp <;> omega

theorem hammingWeight_zero (n : Nat) : hammingWeight (zeroWord n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroWord, hammingWeight, ih]

theorem hammingWeight_eq_zero_iff : ∀ {n : Nat} (u : BWord n), hammingWeight u = 0 ↔ u = zeroWord n
  | 0, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, .cons b u => by
    constructor
    · intro h
      simp only [hammingWeight] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        have hu := (hammingWeight_eq_zero_iff u).mp h
        rw [hu]; rfl
      | true =>
        simp only [↓reduceIte] at h
        omega
    · intro h
      rw [h]
      exact hammingWeight_zero _

theorem hammingWeight_ones (n : Nat) : hammingWeight (onesWord n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [onesWord, hammingWeight, ih, Nat.add_comm]

theorem hammingWeight_eq_len_iff : ∀ {n : Nat} (u : BWord n), hammingWeight u = n ↔ u = onesWord n
  | 0, .nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, .cons b u => by
    constructor
    · intro h
      simp only [hammingWeight] at h
      have hle := hammingWeight_le u
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        omega
      | true =>
        simp only [↓reduceIte] at h
        have hu : hammingWeight u = n := by omega
        rw [(hammingWeight_eq_len_iff u).mp hu]
        rfl
    · intro h
      rw [h]
      exact hammingWeight_ones _

/-- Binary Hamming distance between `BWord n` elements. -/
def bDist {n : Nat} (u v : BWord n) : Nat := hammingWeight (xorWord u v)

/-- Canonical isometry `BWord n → Word 2 n`. -/
def toWord2 : {n : Nat} → BWord n → Word 2 n
  | 0, .nil => .nil
  | _ + 1, .cons false u => .cons ⟨0, by decide⟩ (toWord2 u)
  | _ + 1, .cons true u => .cons ⟨1, by decide⟩ (toWord2 u)

/-- Inverse isometry `Word 2 n → BWord n`. -/
def ofWord2 : {n : Nat} → Word 2 n → BWord n
  | 0, .nil => .nil
  | _ + 1, .cons a u => .cons (decide (a.val = 1)) (ofWord2 u)

theorem ofWord2_toWord2 : ∀ {n : Nat} (u : BWord n), ofWord2 (toWord2 u) = u
  | 0, .nil => rfl
  | _ + 1, .cons false u => by simp [toWord2, ofWord2, ofWord2_toWord2 u]
  | _ + 1, .cons true u => by simp [toWord2, ofWord2, ofWord2_toWord2 u]

theorem toWord2_injective {n : Nat} {u v : BWord n} (h : toWord2 u = toWord2 v) : u = v := by
  have := congrArg ofWord2 h
  rw [ofWord2_toWord2, ofWord2_toWord2] at this
  exact this

theorem hammingDist_toWord2 : ∀ {n : Nat} (u v : BWord n),
    Word.hammingDist (toWord2 u) (toWord2 v) = bDist u v
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a u, .cons b v => by
    cases a <;> cases b <;>
      simp [toWord2, Word.hammingDist, bDist, xorWord, hammingWeight, hammingDist_toWord2 u v]

end BWord

/-! ### Part 2: Additive character `chi` on `F_2` -/

/-- Exact integer additive character `chi(b) = (-1)^b`. -/
def chi (b : Bool) : Int := if b then -1 else 1

theorem chi_false : chi false = 1 := rfl
theorem chi_true : chi true = -1 := rfl

theorem chi_xor (a b : Bool) : chi (xor a b) = chi a * chi b := by
  cases a <;> cases b <;> rfl

theorem chi_dotBit_xor_left {n : Nat} (u1 u2 v : BWord n) :
    chi (BWord.dotBit (BWord.xorWord u1 u2) v) =
      chi (BWord.dotBit u1 v) * chi (BWord.dotBit u2 v) := by
  rw [BWord.dotBit_xor_left, chi_xor]

/-! ### Part 3: Binary linear codes and their orthogonal duals -/

/-- A binary linear code `C ⊆ F_2^n`: a duplicate-free subspace containing `0` and closed under XOR. -/
structure LinearCode (n : Nat) where
  words : List (BWord n)
  nodup : words.Nodup
  zero_mem : BWord.zeroWord n ∈ words
  add_mem : ∀ u v, u ∈ words → v ∈ words → BWord.xorWord u v ∈ words

/-- Decidable orthogonality predicate `v ∈ C^perp`. -/
def isOrthogonal {n : Nat} (C : LinearCode n) (v : BWord n) : Bool :=
  C.words.all (fun u => !(BWord.dotBit u v))

theorem isOrthogonal_eq_true_iff {n : Nat} (C : LinearCode n) (v : BWord n) :
    isOrthogonal C v = true ↔ ∀ u ∈ C.words, BWord.dotBit u v = false := by
  simp only [isOrthogonal, List.all_eq_true, Bool.not_eq_true']

/-- The orthogonal dual code `C^perp = { v ∈ F_2^n | ∀ u ∈ C, <u, v> = 0 }`. -/
def dualCode {n : Nat} (C : LinearCode n) : LinearCode n where
  words := (BWord.allBWords n).filter (isOrthogonal C)
  nodup := (BWord.allBWords_nodup n).filter _
  zero_mem := by
    refine List.mem_filter.mpr ⟨BWord.allBWords_mem _, ?_⟩
    exact (isOrthogonal_eq_true_iff C _).mpr (fun u _ => BWord.dotBit_zero_right u)
  add_mem := by
    intro v1 v2 hv1 hv2
    have h1 := (isOrthogonal_eq_true_iff C v1).mp (List.mem_filter.mp hv1).2
    have h2 := (isOrthogonal_eq_true_iff C v2).mp (List.mem_filter.mp hv2).2
    refine List.mem_filter.mpr ⟨BWord.allBWords_mem _, ?_⟩
    refine (isOrthogonal_eq_true_iff C _).mpr ?_
    intro u hu
    rw [BWord.dotBit_xor_right, h1 u hu, h2 u hu]
    rfl

theorem mem_dualCode {n : Nat} (C : LinearCode n) (v : BWord n) :
    v ∈ (dualCode C).words ↔ ∀ u ∈ C.words, BWord.dotBit u v = false := by
  simp only [dualCode, List.mem_filter]
  constructor
  · intro h
    exact (isOrthogonal_eq_true_iff C v).mp h.2
  · intro h
    exact ⟨BWord.allBWords_mem v, (isOrthogonal_eq_true_iff C v).mpr h⟩

/-- Any linear code whose nonzero codewords all have Hamming weight `≥ d`
has minimum pairwise distance `≥ d` in `(Fin 2)^n`. -/
theorem linearCode_hasMinDist {n d : Nat} (C : LinearCode n)
    (hw : ∀ u ∈ C.words, u ≠ BWord.zeroWord n → d ≤ BWord.hammingWeight u) :
    Word.HasMinDist (C.words.map BWord.toWord2) d := by
  intro x hx y hy hxy
  rw [List.mem_map] at hx hy
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rw [BWord.hammingDist_toWord2]
  have huv : u ≠ v := fun h => hxy (h ▸ rfl)
  have hne : BWord.xorWord u v ≠ BWord.zeroWord n := by
    intro h0
    have := congrArg (BWord.xorWord u) h0
    rw [BWord.xorWord_invol, BWord.xorWord_zero_right] at this
    exact huv this.symm
  exact hw (BWord.xorWord u v) (C.add_mem u v hu hv) hne

/-! ### Part 4: Constructive Character Orthogonality Law (ZERO `Classical.choice`) -/

/-- Constructive search for a witness `u ∈ l` with `<u, v> = 1`. -/
def findNonOrthogonal {n : Nat} (v : BWord n) : List (BWord n) → Option (BWord n)
  | [] => none
  | u :: us => if BWord.dotBit u v then some u else findNonOrthogonal v us

theorem findNonOrthogonal_of_all_false {n : Nat} (v : BWord n) (l : List (BWord n))
    (hall : l.all (fun u => !(BWord.dotBit u v)) = false) :
    ∃ u0 ∈ l, BWord.dotBit u0 v = true := by
  induction l with
  | nil => simp at hall
  | cons u us ih =>
    simp only [List.all_cons] at hall
    cases hdot : BWord.dotBit u v with
    | true => exact ⟨u, List.Mem.head _, hdot⟩
    | false =>
      simp only [hdot, Bool.not_false, Bool.true_and] at hall
      rcases ih hall with ⟨u0, hu0, hdot0⟩
      exact ⟨u0, List.Mem.tail _ hu0, hdot0⟩

/-- Coset translation `u ↦ u0 ⊕ u` for `u0 ∈ C` is a permutation of `C.words`. -/
theorem perm_map_xorWord {n : Nat} (C : LinearCode n) {u0 : BWord n} (hu0 : u0 ∈ C.words) :
    (C.words.map (BWord.xorWord u0)).Perm C.words := by
  have hnd_map : (C.words.map (BWord.xorWord u0)).Nodup := by
    refine nodup_map_of_injOn C.nodup ?_
    intro x _ y _ hxy
    have := congrArg (BWord.xorWord u0) hxy
    rw [BWord.xorWord_invol, BWord.xorWord_invol] at this
    exact this
  have hsub : ∀ w, w ∈ C.words.map (BWord.xorWord u0) → w ∈ C.words := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    exact C.add_mem u0 x hu0 hx
  exact nodup_perm_of_subset_eq_length hnd_map C.nodup hsub (List.length_map ..)

/-- **Constructive Character Orthogonality Theorem**:
For every binary linear code `C ≤ F_2^n` and every `v ∈ F_2^n`:
    ∑_{u ∈ C} (-1)^{<u, v>} = |C| if v ∈ C^perp, else 0. -/
theorem char_sum_linear_code {n : Nat} (C : LinearCode n) (v : BWord n) :
    (C.words.map (fun u => chi (BWord.dotBit u v))).sum =
      if isOrthogonal C v then (C.words.length : Int) else 0 := by
  cases horth : isOrthogonal C v with
  | true =>
    simp only [↓reduceIte]
    have hall := (isOrthogonal_eq_true_iff C v).mp horth
    have hcongr : (C.words.map (fun u => chi (BWord.dotBit u v))).sum =
        (C.words.map (fun _ => (1 : Int))).sum := by
      refine sum_map_congr ?_
      intro u hu
      rw [hall u hu]
      rfl
    rw [hcongr, sum_map_const_int, Int.mul_one]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases findNonOrthogonal_of_all_false v C.words horth with ⟨u0, hu0, hdot0⟩
    have hperm := perm_map_xorWord C hu0
    have hshift :
        ((C.words.map (BWord.xorWord u0)).map (fun u => chi (BWord.dotBit u v))).sum =
        (C.words.map (fun u => chi (BWord.dotBit u v))).sum :=
      sum_perm_int (hperm.map (fun u => chi (BWord.dotBit u v)))
    rw [List.map_map] at hshift
    have hneg :
        (C.words.map ((fun u => chi (BWord.dotBit u v)) ∘ BWord.xorWord u0)).sum =
        (-1 : Int) * (C.words.map (fun u => chi (BWord.dotBit u v))).sum := by
      have hcongr :
          (C.words.map ((fun u => chi (BWord.dotBit u v)) ∘ BWord.xorWord u0)).sum =
          (C.words.map (fun u => (-1 : Int) * chi (BWord.dotBit u v))).sum := by
        refine sum_map_congr ?_
        intro u _
        change chi (BWord.dotBit (BWord.xorWord u0 u) v) = (-1 : Int) * chi (BWord.dotBit u v)
        rw [chi_dotBit_xor_left, hdot0, chi_true]
      rw [hcongr, sum_map_mul_left_int]
    rw [hneg] at hshift
    -- Now (-1) * S = S implies S = 0 in Int
    have h2 : (C.words.map (fun u => chi (BWord.dotBit u v))).sum +
        (C.words.map (fun u => chi (BWord.dotBit u v))).sum = 0 := by
      have hsub : (-1 : Int) * (C.words.map (fun u => chi (BWord.dotBit u v))).sum =
          -(C.words.map (fun u => chi (BWord.dotBit u v))).sum := by
        rw [Int.neg_mul, Int.one_mul]
      rw [hsub] at hshift
      omega
    omega

/-! ### Part 5: Exact Hadamard Transform / Product Identity (ALL `n : Nat`) -/

/-- **Exact Hadamard Product Identity (all `n : Nat`, all `u ∈ F_2^n`, all `x, y ∈ Z`)**:
    ∑_{v ∈ F_2^n} (-1)^{<u, v>} x^{n - wt(v)} y^{wt(v)} = (x + y)^{n - wt(u)} (x - y)^{wt(u)}. -/
theorem hadamard_weight_enum_all_n :
    ∀ {n : Nat} (u : BWord n) (x y : Int),
      ((BWord.allBWords n).map (fun v =>
          chi (BWord.dotBit u v) * (x ^ (n - BWord.hammingWeight v) * y ^ (BWord.hammingWeight v)))).sum =
        (x + y) ^ (n - BWord.hammingWeight u) * (x - y) ^ (BWord.hammingWeight u)
  | 0, .nil, x, y => by
    simp [BWord.allBWords, BWord.dotBit, chi, BWord.hammingWeight]
  | n + 1, .cons a u', x, y => by
    simp only [BWord.allBWords, List.map_append, List.sum_append, List.map_map]
    -- First half: v = cons false v'
    have hfalse_part :
        ((BWord.allBWords n).map
          ((fun v => chi (BWord.dotBit (.cons a u') v) *
            (x ^ (n + 1 - BWord.hammingWeight v) * y ^ BWord.hammingWeight v)) ∘ BWord.cons false)).sum =
        x * ((BWord.allBWords n).map (fun v' =>
            chi (BWord.dotBit u' v') *
              (x ^ (n - BWord.hammingWeight v') * y ^ BWord.hammingWeight v'))).sum := by
      rw [← sum_map_mul_left_int]
      refine sum_map_congr ?_
      intro v' _
      change chi (BWord.dotBit (.cons a u') (.cons false v')) *
          (x ^ (n + 1 - BWord.hammingWeight (.cons false v')) *
            y ^ BWord.hammingWeight (.cons false v')) =
        x * (chi (BWord.dotBit u' v') *
          (x ^ (n - BWord.hammingWeight v') * y ^ BWord.hammingWeight v'))
      have hdot : BWord.dotBit (.cons a u') (.cons false v') = BWord.dotBit u' v' := by
        simp [BWord.dotBit]
      have hwt : BWord.hammingWeight (.cons false v') = BWord.hammingWeight v' := by
        simp [BWord.hammingWeight]
      have hsub : n + 1 - BWord.hammingWeight v' = (n - BWord.hammingWeight v') + 1 := by
        have hle := BWord.hammingWeight_le v'
        omega
      rw [hdot, hwt, hsub, Int.pow_succ]
      -- Rearrange products in Int: c * ((x^k * x) * y^w) = x * (c * (x^k * y^w))
      rw [Int.mul_assoc (x ^ (n - BWord.hammingWeight v')) x (y ^ BWord.hammingWeight v'),
          Int.mul_left_comm (x ^ (n - BWord.hammingWeight v')) x (y ^ BWord.hammingWeight v'),
          ← Int.mul_assoc, Int.mul_comm (chi (BWord.dotBit u' v')) x, Int.mul_assoc]
    -- Second half: v = cons true v'
    have htrue_part :
        ((BWord.allBWords n).map
          ((fun v => chi (BWord.dotBit (.cons a u') v) *
            (x ^ (n + 1 - BWord.hammingWeight v) * y ^ BWord.hammingWeight v)) ∘ BWord.cons true)).sum =
        (chi a * y) * ((BWord.allBWords n).map (fun v' =>
            chi (BWord.dotBit u' v') *
              (x ^ (n - BWord.hammingWeight v') * y ^ BWord.hammingWeight v'))).sum := by
      rw [← sum_map_mul_left_int]
      refine sum_map_congr ?_
      intro v' _
      change chi (BWord.dotBit (.cons a u') (.cons true v')) *
          (x ^ (n + 1 - BWord.hammingWeight (.cons true v')) *
            y ^ BWord.hammingWeight (.cons true v')) =
        (chi a * y) * (chi (BWord.dotBit u' v') *
          (x ^ (n - BWord.hammingWeight v') * y ^ BWord.hammingWeight v'))
      have hdot : BWord.dotBit (.cons a u') (.cons true v') = xor a (BWord.dotBit u' v') := by
        simp [BWord.dotBit]
      have hwt : BWord.hammingWeight (.cons true v') = BWord.hammingWeight v' + 1 := by
        simp [BWord.hammingWeight, Nat.add_comm]
      have hsub : n + 1 - (BWord.hammingWeight v' + 1) = n - BWord.hammingWeight v' := by omega
      rw [hdot, chi_xor, hwt, hsub, Int.pow_succ]
      -- Rearrange: (chi a * chi d) * (x^k * (y^w * y)) = (chi a * y) * (chi d * (x^k * y^w))
      rw [Int.mul_assoc (chi a) (chi (BWord.dotBit u' v')),
          Int.mul_assoc (chi a) y,
          ← Int.mul_assoc (x ^ (n - BWord.hammingWeight v')) (y ^ BWord.hammingWeight v') y,
          Int.mul_comm (x ^ (n - BWord.hammingWeight v') * y ^ BWord.hammingWeight v') y,
          Int.mul_left_comm (chi (BWord.dotBit u' v')) y]
    rw [hfalse_part, htrue_part, ← Int.add_mul, hadamard_weight_enum_all_n u' x y]
    have hle := BWord.hammingWeight_le u'
    cases a with
    | false =>
      have hwt : BWord.hammingWeight (.cons false u') = BWord.hammingWeight u' := by
        simp [BWord.hammingWeight]
      have hsub : n + 1 - BWord.hammingWeight u' = (n - BWord.hammingWeight u') + 1 := by omega
      rw [chi_false, Int.one_mul, hwt, hsub, Int.pow_succ]
      rw [Int.mul_comm ((x + y) ^ (n - BWord.hammingWeight u')) (x + y), Int.mul_assoc]
    | true =>
      have hwt : BWord.hammingWeight (.cons true u') = BWord.hammingWeight u' + 1 := by
        simp [BWord.hammingWeight, Nat.add_comm]
      have hsub : n + 1 - (BWord.hammingWeight u' + 1) = n - BWord.hammingWeight u' := by omega
      have hxy : x + (-1 : Int) * y = x - y := by omega
      rw [chi_true, hxy, hwt, hsub, Int.pow_succ]
      rw [Int.mul_comm ((x - y) ^ BWord.hammingWeight u') (x - y),
          Int.mul_left_comm (x - y)]

/-! ### Part 6: THEOREM 5 — Universal Exact Binary MacWilliams Identity & Dual Laws -/

/-- Exact two-variable homogeneous Hamming weight enumerator
`W_C(x, y) = ∑_{u ∈ C} x^{n - wt(u)} y^{wt(u)}`. -/
def weightEnum {n : Nat} (C : LinearCode n) (x y : Int) : Int :=
  (C.words.map (fun u => x ^ (n - BWord.hammingWeight u) * y ^ (BWord.hammingWeight u))).sum

/-- **THEOREM 5 — Universal Exact Binary MacWilliams Weight-Enumerator Identity**:
For ALL `n : Nat`, ALL binary linear codes `C ≤ F_2^n`, and ALL `x, y : Int`:
    |C| * W_{C^perp}(x, y) = W_C(x + y, x - y). -/
theorem macwilliams_identity_all_n {n : Nat} (C : LinearCode n) (x y : Int) :
    (C.words.length : Int) * weightEnum (dualCode C) x y =
      weightEnum C (x + y) (x - y) := by
  -- Evaluate the double sum D = ∑_{u ∈ C} ∑_{v ∈ F_2^n} chi(<u, v>) x^{n - wt(v)} y^{wt(v)}
  have h1 :
      (C.words.map (fun u =>
        ((BWord.allBWords n).map (fun v =>
          chi (BWord.dotBit u v) *
            (x ^ (n - BWord.hammingWeight v) * y ^ (BWord.hammingWeight v)))).sum)).sum =
      weightEnum C (x + y) (x - y) := by
    unfold weightEnum
    exact sum_map_congr (fun u _ => hadamard_weight_enum_all_n u x y)
  have h2 :
      (C.words.map (fun u =>
        ((BWord.allBWords n).map (fun v =>
          chi (BWord.dotBit u v) *
            (x ^ (n - BWord.hammingWeight v) * y ^ (BWord.hammingWeight v)))).sum)).sum =
      (C.words.length : Int) * weightEnum (dualCode C) x y := by
    rw [sum_map_swap_int]
    have hinner : ∀ v ∈ BWord.allBWords n,
        (C.words.map (fun u =>
          chi (BWord.dotBit u v) *
            (x ^ (n - BWord.hammingWeight v) * y ^ (BWord.hammingWeight v)))).sum =
        if isOrthogonal C v then
          (C.words.length : Int) * (x ^ (n - BWord.hammingWeight v) * y ^ (BWord.hammingWeight v))
        else 0 := by
      intro v _
      rw [sum_map_mul_right_int, char_sum_linear_code]
      cases isOrthogonal C v
      · simp
      · simp
    rw [sum_map_congr hinner, sum_map_filter_ite_int, sum_map_mul_left_int]
    rfl
  exact h2.symm.trans h1

/-- Single-variable MacWilliams identity (`x = 1`). -/
theorem macwilliams_single_var {n : Nat} (C : LinearCode n) (y : Int) :
    (C.words.length : Int) * weightEnum (dualCode C) 1 y =
      weightEnum C (1 + y) (1 - y) :=
  macwilliams_identity_all_n C 1 y

/-- Evaluating `W_C(1, 1)` returns the exact cardinality `|C|`. -/
theorem weightEnum_one_one {n : Nat} (C : LinearCode n) :
    weightEnum C 1 1 = (C.words.length : Int) := by
  unfold weightEnum
  have h1 : ∀ u ∈ C.words,
      (1 : Int) ^ (n - BWord.hammingWeight u) * (1 : Int) ^ (BWord.hammingWeight u) = 1 := by
    intro u _
    rw [Int.one_pow, Int.one_pow, Int.one_mul]
  rw [sum_map_congr h1, sum_map_const_int, Int.mul_one]

private theorem weightEnum_two_zero_aux {n : Nat} (l : List (BWord n)) (hnd : l.Nodup)
    (h0 : BWord.zeroWord n ∈ l) :
    (l.map (fun u => (2 : Int) ^ (n - BWord.hammingWeight u) *
      (0 : Int) ^ (BWord.hammingWeight u))).sum = (2 : Int) ^ n := by
  have hperm := perm_cons_eraseElem h0
  rw [← sum_perm_int (hperm.map (fun u => (2 : Int) ^ (n - BWord.hammingWeight u) *
      (0 : Int) ^ (BWord.hammingWeight u)))]
  rw [List.map_cons, List.sum_cons, BWord.hammingWeight_zero, Nat.sub_zero]
  have hpow0 : (0 : Int) ^ 0 = 1 := rfl
  rw [hpow0, Int.mul_one]
  have hnot0 : BWord.zeroWord n ∉ eraseElem (BWord.zeroWord n) l := by
    clear hperm
    induction l with
    | nil => cases h0
    | cons y ys ih =>
      have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
      simp only [eraseElem]
      by_cases hy0 : y = BWord.zeroWord n
      · subst hy0; simp [hy_not]
      · simp only [hy0, ↓reduceIte]
        cases h0 with
        | head => exact absurd rfl hy0
        | tail _ hm =>
          intro hmem
          cases hmem with
          | head => exact hy0 rfl
          | tail _ hm' => exact ih hys_nd hm hm'
  have hrest :
      ((eraseElem (BWord.zeroWord n) l).map (fun u =>
        (2 : Int) ^ (n - BWord.hammingWeight u) * (0 : Int) ^ (BWord.hammingWeight u))).sum =
      ((eraseElem (BWord.zeroWord n) l).map (fun _ => (0 : Int))).sum := by
    refine sum_map_congr ?_
    intro u hu
    have hne : u ≠ BWord.zeroWord n := fun h => hnot0 (h ▸ hu)
    have hpos : BWord.hammingWeight u ≠ 0 := fun hw => hne ((BWord.hammingWeight_eq_zero_iff u).mp hw)
    cases hwt : BWord.hammingWeight u with
    | zero => exact absurd hwt hpos
    | succ k =>
      rw [Int.pow_succ, Int.mul_zero, Int.mul_zero]
  rw [hrest, sum_map_const_int, Int.mul_zero, Int.add_zero]

/-- **Universal Dimension-Duality Law (`|C| * |C^perp| = 2^n`)**:
Direct 3-line corollary of `macwilliams_identity_all_n` at `(x, y) = (1, 1)`! -/
theorem linear_code_dual_card_mul {n : Nat} (C : LinearCode n) :
    C.words.length * (dualCode C).words.length = 2 ^ n := by
  have hmw := macwilliams_identity_all_n C 1 1
  rw [weightEnum_one_one] at hmw
  have h11 : (1 : Int) + 1 = 2 := rfl
  have h10 : (1 : Int) - 1 = 0 := rfl
  rw [h11, h10] at hmw
  have hrhs : weightEnum C 2 0 = (2 : Int) ^ n :=
    weightEnum_two_zero_aux C.words C.nodup C.zero_mem
  rw [hrhs] at hmw
  have hcast : ((C.words.length * (dualCode C).words.length : Nat) : Int) = ((2 ^ n : Nat) : Int) := by
    rw [Int.natCast_mul, hmw, Int.natCast_pow]
    rfl
  exact Int.ofNat.inj hcast

/-- **Universal Double Duality (`(C^perp)^perp = C` as exact permutations)**:
For every `n : Nat` and every linear code `C ≤ F_2^n`, `(dualCode (dualCode C)).words`
is a permutation of `C.words` (and has identical membership). -/
theorem dual_dual_perm {n : Nat} (C : LinearCode n) :
    C.words.Perm (dualCode (dualCode C)).words := by
  have hsub : ∀ u, u ∈ C.words → u ∈ (dualCode (dualCode C)).words := by
    intro u hu
    refine (mem_dualCode (dualCode C) u).mpr ?_
    intro v hv
    rw [BWord.dotBit_symm]
    exact (mem_dualCode C v).mp hv u hu
  have hcard1 := linear_code_dual_card_mul C
  have hcard2 := linear_code_dual_card_mul (dualCode C)
  have hdual_pos : 0 < (dualCode C).words.length := by
    cases h : (dualCode C).words with
    | nil =>
      have h0 := (dualCode C).zero_mem
      rw [h] at h0
      cases h0
    | cons _ _ => exact Nat.succ_pos _
  have hlen : C.words.length = (dualCode (dualCode C)).words.length := by
    have heq : (dualCode C).words.length * C.words.length =
        (dualCode C).words.length * (dualCode (dualCode C)).words.length := by
      rw [Nat.mul_comm (dualCode C).words.length C.words.length, hcard1, hcard2]
    exact Nat.eq_of_mul_eq_mul_left hdual_pos heq
  exact nodup_perm_of_subset_eq_length C.nodup (dualCode (dualCode C)).nodup hsub hlen

theorem mem_dual_dual_iff {n : Nat} (C : LinearCode n) (u : BWord n) :
    u ∈ (dualCode (dualCode C)).words ↔ u ∈ C.words :=
  (perm_mem_iff (dual_dual_perm C)).symm

/-- **Self-Dual Code MacWilliams Invariance**:
If `C` is self-dual (`∀ v, v ∈ C^perp ↔ v ∈ C`), then `|C| * W_C(x, y) = W_C(x + y, x - y)`
and `|C|^2 = 2^n`. -/
theorem macwilliams_self_dual_invariance {n : Nat} (C : LinearCode n)
    (hsd : ∀ v, v ∈ (dualCode C).words ↔ v ∈ C.words) (x y : Int) :
    (C.words.length : Int) * weightEnum C x y = weightEnum C (x + y) (x - y) ∧
    C.words.length * C.words.length = 2 ^ n := by
  have hle1 := nodup_length_le_of_subset C.nodup (fun v hv => (hsd v).mpr hv)
  have hle2 := nodup_length_le_of_subset (dualCode C).nodup (fun v hv => (hsd v).mp hv)
  have hlen : (dualCode C).words.length = C.words.length := Nat.le_antisymm hle2 hle1
  have hperm : (dualCode C).words.Perm C.words :=
    nodup_perm_of_subset_eq_length (dualCode C).nodup C.nodup (fun v hv => (hsd v).mp hv) hlen
  have hW : weightEnum (dualCode C) x y = weightEnum C x y :=
    sum_perm_int (hperm.map _)
  have hmw := macwilliams_identity_all_n C x y
  rw [hW] at hmw
  have hcard := linear_code_dual_card_mul C
  rw [hlen] at hcard
  exact ⟨hmw, hcard⟩

/-- **All-Ones / Even-Weight Duality Corollary**:
Evaluating MacWilliams at `(x, y) = (1, -1)` yields
`|C| * W_{C^perp}(1, -1) = 2^n` if `1^n ∈ C`, and `0` otherwise. -/
theorem macwilliams_all_ones_eval {n : Nat} (C : LinearCode n) :
    (C.words.length : Int) * weightEnum (dualCode C) 1 (-1) =
      if BWord.onesWord n ∈ C.words then (2 : Int) ^ n else 0 := by
  have hmw := macwilliams_identity_all_n C 1 (-1)
  have hadd : (1 : Int) + (-1) = 0 := rfl
  have hsub : (1 : Int) - (-1) = 2 := rfl
  rw [hadd, hsub] at hmw
  rw [hmw]
  unfold weightEnum
  by_cases h1 : BWord.onesWord n ∈ C.words
  · simp only [h1, ↓reduceIte]
    have hperm := perm_cons_eraseElem h1
    rw [← sum_perm_int (hperm.map (fun u =>
        (0 : Int) ^ (n - BWord.hammingWeight u) * (2 : Int) ^ (BWord.hammingWeight u)))]
    rw [List.map_cons, List.sum_cons, BWord.hammingWeight_ones, Nat.sub_self]
    have hpow0 : (0 : Int) ^ 0 = 1 := rfl
    rw [hpow0, Int.one_mul]
    have hnot1 : BWord.onesWord n ∉ eraseElem (BWord.onesWord n) C.words := by
      have hgen : ∀ (l : List (BWord n)), l.Nodup → BWord.onesWord n ∈ l →
          BWord.onesWord n ∉ eraseElem (BWord.onesWord n) l := by
        intro l hl hm
        induction l with
        | nil => cases hm
        | cons y ys ih =>
          have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hl
          simp only [eraseElem]
          by_cases hy1 : y = BWord.onesWord n
          · subst hy1; simp [hy_not]
          · simp only [hy1, ↓reduceIte]
            cases hm with
            | head => exact absurd rfl hy1
            | tail _ hm' =>
              intro hx
              cases hx with
              | head => exact hy1 rfl
              | tail _ hx' => exact ih hys_nd hm' hx'
      exact hgen C.words C.nodup h1
    have hrest :
        ((eraseElem (BWord.onesWord n) C.words).map (fun u =>
          (0 : Int) ^ (n - BWord.hammingWeight u) * (2 : Int) ^ (BWord.hammingWeight u))).sum =
        ((eraseElem (BWord.onesWord n) C.words).map (fun _ => (0 : Int))).sum := by
      refine sum_map_congr ?_
      intro u hu
      have hne : u ≠ BWord.onesWord n := fun h => hnot1 (h ▸ hu)
      have hle := BWord.hammingWeight_le u
      have hlt : BWord.hammingWeight u ≠ n := fun hw => hne ((BWord.hammingWeight_eq_len_iff u).mp hw)
      cases hdiff : n - BWord.hammingWeight u with
      | zero => omega
      | succ k => rw [Int.pow_succ, Int.mul_zero, Int.zero_mul]
    rw [hrest, sum_map_const_int, Int.mul_zero, Int.add_zero]
  · simp only [h1, ↓reduceIte]
    have hzero :
        (C.words.map (fun u =>
          (0 : Int) ^ (n - BWord.hammingWeight u) * (2 : Int) ^ (BWord.hammingWeight u))).sum =
        (C.words.map (fun _ => (0 : Int))).sum := by
      refine sum_map_congr ?_
      intro u hu
      have hne : u ≠ BWord.onesWord n := fun h => h1 (h ▸ hu)
      have hle := BWord.hammingWeight_le u
      have hlt : BWord.hammingWeight u ≠ n := fun hw => hne ((BWord.hammingWeight_eq_len_iff u).mp hw)
      cases hdiff : n - BWord.hammingWeight u with
      | zero => omega
      | succ k => rw [Int.pow_succ, Int.mul_zero, Int.zero_mul]
    rw [hzero, sum_map_const_int, Int.mul_zero]

end CodingTheory
