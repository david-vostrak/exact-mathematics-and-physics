-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import PolyMethod.Algebra

/-!
# Univariate Polynomials, Monic Euclidean Division, and Hasse Derivatives

Canonical trimmed-list univariate polynomials `Poly R` over any commutative ring `R`,
equipped with:
- Full `CommRing (Poly R)` and `DecidableEq (Poly R)` instances (enabling recursive `MvPoly`).
- Constructive monic Euclidean division `divModMonic` over any `CommRing R` + induction principle.
- Exact characteristic-free Hasse derivatives `hasseDeriv`, Taylor shift `compShift`, and
  multiplicity root-counting bounds over any `Field K`.
-/

namespace PolyMethod

/-! ## 1. Canonical Trimmed Representation -/

def trim {R : Type u} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | c :: cs =>
    let t := trim cs
    if t = [] ∧ c = 0 then [] else c :: t

section Trim

variable {R : Type u} [Zero R] [DecidableEq R]

theorem trim_nil : trim ([] : List R) = [] := rfl

theorem trim_cons (c : R) (cs : List R) :
    trim (c :: cs) = if trim cs = [] ∧ c = 0 then [] else c :: trim cs := rfl

theorem trim_idemp (l : List R) : trim (trim l) = trim l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [trim_cons]
    split
    · rfl
    · rename_i h
      rw [trim_cons, ih]
      simp only [h, ↓reduceIte]

theorem getD_trim (l : List R) (i : Nat) : (trim l).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [trim_cons]
    split
    · rename_i h
      have ⟨ht, hc⟩ := h
      cases i with
      | zero => rw [List.getD_nil, List.getD_cons_zero, hc]
      | succ j =>
        have hcs : cs.getD j 0 = 0 := by
          rw [← ih j, ht]; rfl
        rw [List.getD_nil, List.getD_cons_succ, hcs]
    · cases i with
      | zero => rfl
      | succ j => rw [List.getD_cons_succ, List.getD_cons_succ, ih j]

theorem trim_eq_nil_of_getD_zero {l : List R} (h : ∀ i, l.getD i 0 = 0) : trim l = [] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc : c = 0 := h 0
    have hcs : trim cs = [] := ih (fun i => h (i + 1))
    rw [trim_cons]
    simp [hcs, hc]

theorem trim_eq_of_getD {l1 l2 : List R} (h : ∀ i, l1.getD i 0 = l2.getD i 0) :
    trim l1 = trim l2 := by
  induction l1 generalizing l2 with
  | nil =>
    symm
    exact trim_eq_nil_of_getD_zero (fun i => (h i).symm)
  | cons a as ih =>
    cases l2 with
    | nil =>
      exact trim_eq_nil_of_getD_zero h
    | cons b bs =>
      have hab : a = b := h 0
      have hbs : trim as = trim bs := ih (fun i => h (i + 1))
      rw [trim_cons, trim_cons, hab, hbs]

theorem length_trim_le (l : List R) : (trim l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    rw [trim_cons]
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons]; omega

theorem getD_last_ne_zero_of_trimmed {l : List R} (ht : trim l = l) (hne : l ≠ []) :
    l.getD (l.length - 1) 0 ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    rw [trim_cons] at ht
    split at ht
    · cases ht
    · rename_i h
      have hcs : trim cs = cs := (List.cons.inj ht).2
      cases cs with
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
        intro hc
        exact h ⟨rfl, hc⟩
      | cons d ds =>
        have hne' : d :: ds ≠ [] := by simp
        have hlen : (c :: d :: ds).length - 1 = ((d :: ds).length - 1) + 1 := by
          simp only [List.length_cons]; omega
        rw [hlen, List.getD_cons_succ]
        exact ih hcs hne'

omit [DecidableEq R] in
theorem getD_eq_zero_of_length_le {l : List R} {i : Nat} (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => simp at h
    | succ j =>
      simp only [List.length_cons] at h
      exact ih (by omega)

end Trim

theorem list_length_pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.succ_pos _

theorem getD_map_range {R : Type u} [Zero R] (n : Nat) (f : Nat → R) (j : Nat) (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  induction n generalizing f j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rw [list_range_succ_eq_cons n, List.map_cons, List.map_map]
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getD_cons_succ]
      exact ih (fun k => f (k + 1)) j (Nat.lt_of_succ_lt_succ hj)

structure Poly (R : Type u) [Zero R] [DecidableEq R] where
  coeffs : List R
  trimmed : trim coeffs = coeffs

instance {R : Type u} [Zero R] [DecidableEq R] : DecidableEq (Poly R) := fun a b =>
  if h : a.coeffs = b.coeffs then
    isTrue (by cases a; cases b; simp only at h; subst h; rfl)
  else
    isFalse (fun heq => h (congrArg Poly.coeffs heq))

namespace Poly

section Basic

variable {R : Type u} [Zero R] [DecidableEq R]

def mk' (l : List R) : Poly R := ⟨trim l, trim_idemp l⟩

def coeff (p : Poly R) (i : Nat) : R := p.coeffs.getD i 0

def natDegree (p : Poly R) : Nat := p.coeffs.length - 1

theorem coeff_mk' (l : List R) (i : Nat) : (mk' l).coeff i = l.getD i 0 :=
  getD_trim l i

theorem ext {p q : Poly R} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p with
  | mk l1 t1 =>
    cases q with
    | mk l2 t2 =>
      have hl : l1 = l2 := by
        rw [← t1, ← t2]
        exact trim_eq_of_getD h
      subst hl; rfl

theorem coeff_eq_zero_of_length_le (p : Poly R) {i : Nat} (h : p.coeffs.length ≤ i) :
    p.coeff i = 0 :=
  getD_eq_zero_of_length_le h

theorem length_le_of_coeff_zero (p : Poly R) (n : Nat) (h : ∀ i, n ≤ i → p.coeff i = 0) :
    p.coeffs.length ≤ n := by
  if hle : p.coeffs.length ≤ n then
    exact hle
  else
    exfalso
    have hne : p.coeffs ≠ [] := by
      intro heq; rw [heq] at hle; simp at hle
    have hlast := getD_last_ne_zero_of_trimmed p.trimmed hne
    have hge : n ≤ p.coeffs.length - 1 := by omega
    exact hlast (h (p.coeffs.length - 1) hge)

theorem length_mk'_le (l : List R) : (mk' l).coeffs.length ≤ l.length :=
  length_trim_le l

end Basic

/-! ## 2. Commutative Ring Operations on `Poly R` -/

section RingOps

variable {R : Type u} [CommRing R] [DecidableEq R]

def addList : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

omit [DecidableEq R] in
theorem getD_addList (xs ys : List R) (i : Nat) :
    (addList xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addList, CommRing.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, CommRing.add_zero]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ j => exact ih ys j

def mulList : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => addList (ys.map (x * ·)) (0 :: mulList xs ys)

omit [DecidableEq R] in
theorem getD_map_mul (x : R) (ys : List R) (i : Nat) :
    (ys.map (x * ·)).getD i 0 = x * ys.getD i 0 := by
  induction ys generalizing i with
  | nil => simp [CommRing.mul_zero]
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

omit [DecidableEq R] in
theorem getD_mulList (xs ys : List R) (k : Nat) :
    (mulList xs ys).getD k 0 =
    listSum ((List.range (k + 1)).map (fun i => xs.getD i 0 * ys.getD (k - i) 0)) := by
  induction xs generalizing k with
  | nil =>
    simp only [mulList, List.getD_nil]
    symm
    apply listSum_zero_of_all
    intro i _
    simp [CommRing.zero_mul]
  | cons x xs ih =>
    rw [mulList, getD_addList, getD_map_mul]
    cases k with
    | zero =>
      simp [List.range_succ, listSum, CommRing.add_zero]
    | succ k =>
      simp only [List.getD_cons_succ, ih k]
      rw [list_range_succ_eq_cons (k + 1), List.map_cons, listSum_cons, List.map_map]
      simp only [Nat.sub_zero, List.getD_cons_zero]
      congr 1
      apply listSum_map_congr
      intro i _
      simp only [Function.comp_apply, List.getD_cons_succ]
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]

instance : Zero (Poly R) := ⟨mk' []⟩
instance : One (Poly R) := ⟨mk' [1]⟩
instance : Add (Poly R) := ⟨fun p q => mk' (addList p.coeffs q.coeffs)⟩
instance : Neg (Poly R) := ⟨fun p => mk' (p.coeffs.map (- ·))⟩
instance : Mul (Poly R) := ⟨fun p q => mk' (mulList p.coeffs q.coeffs)⟩

def C (r : R) : Poly R := mk' [r]
def X : Poly R := mk' [0, 1]
def monomial (k : Nat) (r : R) : Poly R := mk' (List.replicate k 0 ++ [r])
def smul (r : R) (p : Poly R) : Poly R := mk' (p.coeffs.map (r * ·))

@[simp] theorem coeff_zero (i : Nat) : (0 : Poly R).coeff i = 0 := rfl

theorem coeff_one (i : Nat) : (1 : Poly R).coeff i = if i = 0 then 1 else 0 := by
  change (mk' [1]).coeff i = _
  rw [coeff_mk']
  cases i <;> rfl

theorem coeff_C (r : R) (i : Nat) : (C r).coeff i = if i = 0 then r else 0 := by
  rw [C, coeff_mk']
  cases i <;> rfl

theorem coeff_X (i : Nat) : (X : Poly R).coeff i = if i = 1 then 1 else 0 := by
  rw [X, coeff_mk']
  cases i with
  | zero => rfl
  | succ i =>
    cases i <;> rfl

theorem coeff_monomial (k : Nat) (r : R) (i : Nat) :
    (monomial k r).coeff i = if i = k then r else 0 := by
  rw [monomial, coeff_mk']
  induction k generalizing i with
  | zero =>
    cases i <;> rfl
  | succ k ih =>
    cases i with
    | zero =>
      rw [List.replicate_succ, List.cons_append, List.getD_cons_zero]
      rfl
    | succ i =>
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ]
      rw [ih i]
      if h : i = k then
        subst h
        simp only [↓reduceIte]
      else
        have h' : i + 1 ≠ k + 1 := fun heq => h (Nat.succ.inj heq)
        simp only [h, h', ↓reduceIte]

theorem coeff_add (p q : Poly R) (i : Nat) : (p + q).coeff i = p.coeff i + q.coeff i := by
  change (mk' (addList p.coeffs q.coeffs)).coeff i = _
  rw [coeff_mk', getD_addList]
  rfl

theorem coeff_neg (p : Poly R) (i : Nat) : (-p).coeff i = -(p.coeff i) := by
  change (mk' (p.coeffs.map (- ·))).coeff i = _
  rw [coeff_mk']
  have h : ∀ (l : List R) (j : Nat), (l.map (- ·)).getD j 0 = -(l.getD j 0) := by
    intro l
    induction l with
    | nil => intro j; simp [CommRing.neg_zero]
    | cons a as ih =>
      intro j
      cases j with
      | zero => rfl
      | succ j => exact ih j
  exact h p.coeffs i

theorem coeff_smul (r : R) (p : Poly R) (i : Nat) : (smul r p).coeff i = r * p.coeff i := by
  rw [smul, coeff_mk', getD_map_mul]
  rfl

theorem coeff_mul (p q : Poly R) (k : Nat) :
    (p * q).coeff k =
    listSum ((List.range (k + 1)).map (fun i => p.coeff i * q.coeff (k - i))) := by
  change (mk' (mulList p.coeffs q.coeffs)).coeff k = _
  rw [coeff_mk', getD_mulList]
  rfl

theorem coeffs_eq_nil_iff (p : Poly R) : p.coeffs = [] ↔ p = 0 := by
  constructor
  · intro h
    apply ext
    intro i
    rw [coeff, h, List.getD_nil, coeff_zero]
  · intro h; subst h; rfl

theorem coeff_last_ne_zero {p : Poly R} (hp : p ≠ 0) : p.coeff (p.coeffs.length - 1) ≠ 0 := by
  apply getD_last_ne_zero_of_trimmed p.trimmed
  intro h
  exact hp ((coeffs_eq_nil_iff p).mp h)

theorem C_zero : C (0 : R) = 0 := by
  apply ext; intro i; rw [coeff_C, coeff_zero]; split <;> rfl

theorem C_one : C (1 : R) = 1 := by
  apply ext; intro i; rw [coeff_C, coeff_one]

theorem C_add (a b : R) : C (a + b) = C a + C b := by
  apply ext; intro i; rw [coeff_add, coeff_C, coeff_C, coeff_C]
  split
  · rfl
  · rw [CommRing.add_zero]

theorem C_mul (a b : R) : C (a * b) = C a * C b := by
  apply ext; intro k
  rw [coeff_mul, coeff_C]
  cases k with
  | zero =>
    simp [List.range_succ, listSum, coeff_C, CommRing.add_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    symm
    apply listSum_zero_of_all
    intro i hi
    have hlt : i < k + 2 := List.mem_range.mp hi
    rw [coeff_C, coeff_C]
    split
    · rename_i h0
      have hne : k + 1 - i ≠ 0 := by omega
      simp [hne, CommRing.mul_zero]
    · rw [CommRing.zero_mul]

theorem C_mul_eq_smul (a : R) (p : Poly R) : C a * p = smul a p := by
  apply ext; intro k
  rw [coeff_mul, coeff_smul]
  rw [list_range_succ_eq_cons k, List.map_cons, listSum_cons, List.map_map]
  have h0 : (C a).coeff 0 * p.coeff (k - 0) = a * p.coeff k := by
    rw [coeff_C]; simp
  have hz : listSum ((List.range k).map ((fun i => (C a).coeff i * p.coeff (k - i)) ∘ (· + 1))) = 0 := by
    apply listSum_zero_of_all
    intro i _
    simp [coeff_C, CommRing.zero_mul]
  rw [h0, hz, CommRing.add_zero]

theorem coeff_X_mul (p : Poly R) (k : Nat) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  rw [coeff_mul]
  cases k with
  | zero =>
    simp [List.range_succ, listSum, coeff_X, CommRing.zero_mul, CommRing.add_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : 1 ∈ List.range (k + 2) := List.mem_range.mpr (by omega)
    rw [listSum_map_single (range_nodup _) h1]
    · simp [coeff_X, CommRing.one_mul]
    · intro i _ hne
      simp [coeff_X, hne, CommRing.zero_mul]

theorem coeff_mul_X (p : Poly R) (k : Nat) :
    (p * X).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  rw [coeff_mul]
  cases k with
  | zero =>
    simp [List.range_succ, listSum, coeff_X, CommRing.mul_zero, CommRing.add_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hk : k ∈ List.range (k + 2) := List.mem_range.mpr (by omega)
    rw [listSum_map_single (range_nodup _) hk]
    · have hsub : k + 1 - k = 1 := by omega
      simp [coeff_X, hsub, CommRing.mul_one]
    · intro i hi hne
      have hlt : i < k + 2 := List.mem_range.mp hi
      have hne1 : k + 1 - i ≠ 1 := by omega
      simp [coeff_X, hne1, CommRing.mul_zero]

omit [DecidableEq R] in
theorem listSum_range_rev (k : Nat) (f : Nat → R) :
    listSum ((List.range (k + 1)).map (fun i => f (k - i))) =
    listSum ((List.range (k + 1)).map f) := by
  induction k generalizing f with
  | zero => simp [List.range_succ, listSum]
  | succ k ih =>
    conv => lhs; rw [list_range_succ_eq_cons (k + 1)]
    rw [List.map_cons, listSum_cons, List.map_map]
    simp only [Nat.sub_zero]
    have hcongr : (List.range (k + 1)).map ((fun i => f (k + 1 - i)) ∘ (· + 1)) =
                  (List.range (k + 1)).map (fun i => f (k - i)) := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      have : k + 1 - (i + 1) = k - i := by omega
      rw [this]
    rw [hcongr, ih f]
    have hR : List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
    rw [hR, List.map_append, List.map_singleton, listSum_append, listSum_cons, listSum_nil,
        CommRing.add_zero, CommRing.add_comm]

theorem poly_mul_comm (p q : Poly R) : p * q = q * p := by
  apply ext; intro k
  rw [coeff_mul, coeff_mul]
  rw [← listSum_range_rev k (fun i => q.coeff i * p.coeff (k - i))]
  apply listSum_map_congr
  intro i hi
  have hle : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hsub : k - (k - i) = i := by omega
  rw [hsub, CommRing.mul_comm]

theorem poly_left_distrib (p q r : Poly R) : p * (q + r) = p * q + p * r := by
  apply ext; intro k
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, ← listSum_map_add]
  apply listSum_map_congr
  intro i _
  rw [coeff_add, CommRing.left_distrib]

theorem poly_right_distrib (p q r : Poly R) : (p + q) * r = p * r + q * r := by
  rw [poly_mul_comm, poly_left_distrib, poly_mul_comm r p, poly_mul_comm r q]

theorem poly_zero_mul (p : Poly R) : (0 : Poly R) * p = 0 := by
  apply ext; intro k
  rw [coeff_mul, coeff_zero]
  apply listSum_zero_of_all
  intro i _
  rw [coeff_zero, CommRing.zero_mul]

theorem poly_one_mul (p : Poly R) : (1 : Poly R) * p = p := by
  rw [← C_one, C_mul_eq_smul]
  apply ext; intro k
  rw [coeff_smul, CommRing.one_mul]

/-- Horner decomposition: every nonzero polynomial splits as `C a + X * q` with strictly shorter `q`. -/
theorem horner_split (p : Poly R) (hp : p ≠ 0) :
    ∃ (a : R) (q : Poly R), q.coeffs.length < p.coeffs.length ∧ p = C a + X * q := by
  cases h : p.coeffs with
  | nil => exact absurd ((coeffs_eq_nil_iff p).mp h) hp
  | cons a as =>
    have has_trim : trim as = as := by
      have ht := p.trimmed
      rw [h, trim_cons] at ht
      split at ht
      · cases ht
      · exact (List.cons.inj ht).2
    let q : Poly R := ⟨as, has_trim⟩
    refine ⟨a, q, ?_, ?_⟩
    · simp [q]
    · apply ext; intro k
      rw [coeff_add, coeff_C, coeff_X_mul]
      cases k with
      | zero =>
        simp [coeff, h, CommRing.add_zero]
      | succ k =>
        simp [coeff, q, h, CommRing.zero_add]

theorem horner_ind (P : Poly R → Prop) (h0 : P 0)
    (hstep : ∀ (a : R) (q : Poly R), P q → P (C a + X * q)) :
    ∀ p : Poly R, P p := by
  intro p
  suffices ∀ n (p : Poly R), p.coeffs.length ≤ n → P p from this p.coeffs.length p (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    have hnil : p.coeffs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [(coeffs_eq_nil_iff p).mp hnil]
    exact h0
  | succ n ih =>
    intro p hp
    if hzero : p = 0 then
      rw [hzero]; exact h0
    else
      obtain ⟨a, q, hlt, heq⟩ := horner_split p hzero
      rw [heq]
      exact hstep a q (ih q (by omega))

theorem X_mul_assoc (p q : Poly R) : (X * p) * q = X * (p * q) := by
  apply ext; intro k
  rw [coeff_X_mul]
  cases k with
  | zero =>
    simp only [↓reduceIte, coeff_mul, List.range_succ, List.range_zero, List.nil_append,
               List.map_singleton, listSum_cons, listSum_nil, CommRing.add_zero]
    rw [coeff_X]; simp [CommRing.zero_mul]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_mul, coeff_mul]
    rw [list_range_succ_eq_cons (k + 1), List.map_cons, listSum_cons, List.map_map]
    simp only [coeff_X_mul, ↓reduceIte, CommRing.zero_mul, CommRing.zero_add]
    apply listSum_map_congr
    intro i _
    simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]

theorem C_mul_assoc (a : R) (p q : Poly R) : (C a * p) * q = C a * (p * q) := by
  rw [C_mul_eq_smul, C_mul_eq_smul]
  apply ext; intro k
  rw [coeff_mul, coeff_smul, coeff_mul, ← listSum_map_mul_left]
  apply listSum_map_congr
  intro i _
  rw [coeff_smul, CommRing.mul_assoc]

theorem poly_mul_assoc (p q r : Poly R) : (p * q) * r = p * (q * r) := by
  induction p using horner_ind with
  | h0 => simp [poly_zero_mul]
  | hstep a p' ih =>
    rw [poly_right_distrib, poly_right_distrib, poly_right_distrib]
    rw [C_mul_assoc, X_mul_assoc, X_mul_assoc, ih, X_mul_assoc]

instance instCommRing : CommRing (Poly R) where
  add_assoc p q r := by
    apply ext; intro i; simp [coeff_add, CommRing.add_assoc]
  zero_add p := by
    apply ext; intro i; simp [coeff_add, coeff_zero, CommRing.zero_add]
  add_comm p q := by
    apply ext; intro i; simp [coeff_add, CommRing.add_comm]
  add_neg_cancel p := by
    apply ext; intro i; simp [coeff_add, coeff_neg, coeff_zero, CommRing.add_neg_cancel]
  mul_assoc := poly_mul_assoc
  one_mul := poly_one_mul
  mul_comm := poly_mul_comm
  left_distrib := poly_left_distrib

theorem coeff_sub (p q : Poly R) (i : Nat) : (p - q).coeff i = p.coeff i - q.coeff i := by
  change (p + -q).coeff i = p.coeff i + -(q.coeff i)
  rw [coeff_add, coeff_neg]

theorem coeff_nsmul (n : Nat) (p : Poly R) (i : Nat) :
    (nsmul n p).coeff i = nsmul n (p.coeff i) := by
  induction n with
  | zero => simp [CommRing.nsmul_zero]
  | succ n ih => simp [CommRing.nsmul_succ, coeff_add, ih]

theorem coeff_listSum {l : List β} (f : β → Poly R) (i : Nat) :
    (listSum (l.map f)).coeff i = listSum (l.map (fun x => (f x).coeff i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, coeff_add, ih]

theorem coeff_sumFin {n : Nat} (f : Fin n → Poly R) (i : Nat) :
    (sumFin f).coeff i = sumFin (fun j => (f j).coeff i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin_succ, coeff_add, ih]

theorem C_neg (a : R) : C (-a) = -(C a) := by
  apply ext; intro i; rw [coeff_neg, coeff_C, coeff_C]
  split
  · rfl
  · rw [CommRing.neg_zero]

theorem C_sub (a b : R) : C (a - b) = C a - C b := by
  rw [CommRing.sub_eq_add_neg, C_add, C_neg]; rfl

theorem monomial_zero (r : R) : monomial 0 r = C r := by
  apply ext; intro i; rw [coeff_monomial, coeff_C]

theorem monomial_zero_right (k : Nat) : monomial k (0 : R) = 0 := by
  apply ext; intro i; rw [coeff_monomial, coeff_zero]; split <;> rfl

theorem monomial_succ (k : Nat) (r : R) : monomial (k + 1) r = X * monomial k r := by
  apply ext; intro i
  rw [coeff_monomial, coeff_X_mul, coeff_monomial]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    if h : i = k then
      subst h
      simp only [↓reduceIte]
    else
      have h' : i + 1 ≠ k + 1 := fun heq => h (Nat.succ.inj heq)
      simp only [h, h', ↓reduceIte]

theorem monomial_eq_C_mul_X_pow (k : Nat) (r : R) : monomial k r = C r * X ^ k := by
  induction k with
  | zero => rw [monomial_zero, CommRing.npow_zero, CommRing.mul_one]
  | succ k ih =>
    rw [monomial_succ, ih, CommRing.npow_succ]
    calc X * (C r * X ^ k) = C r * (X ^ k * X) := by
          rw [← CommRing.mul_assoc, CommRing.mul_comm X (C r), CommRing.mul_assoc, CommRing.mul_comm X (X ^ k)]

theorem coeff_X_pow (k i : Nat) : ((X : Poly R) ^ k).coeff i = if i = k then 1 else 0 := by
  have h : (X : Poly R) ^ k = monomial k 1 := by
    rw [monomial_eq_C_mul_X_pow, C_one, CommRing.one_mul]
  rw [h, coeff_monomial]

theorem coeff_monomial_mul (k : Nat) (r : R) (p : Poly R) (i : Nat) :
    (monomial k r * p).coeff i = if k ≤ i then r * p.coeff (i - k) else 0 := by
  rw [coeff_mul]
  if hk : k ≤ i then
    have hmem : k ∈ List.range (i + 1) := List.mem_range.mpr (by omega)
    rw [listSum_map_single (range_nodup _) hmem]
    · simp [hk, coeff_monomial]
    · intro j _ hne
      simp [coeff_monomial, hne, CommRing.zero_mul]
  else
    simp only [hk, ↓reduceIte]
    apply listSum_zero_of_all
    intro j hj
    have hlt : j < i + 1 := List.mem_range.mp hj
    have hne : j ≠ k := by omega
    simp [coeff_monomial, hne, CommRing.zero_mul]

theorem poly_eq_sum_monomials (p : Poly R) (N : Nat) (hN : p.coeffs.length ≤ N) :
    p = listSum ((List.range N).map (fun k => monomial k (p.coeff k))) := by
  apply ext; intro i
  rw [coeff_listSum]
  if hi : i < N then
    have hmem : i ∈ List.range N := List.mem_range.mpr hi
    rw [listSum_map_single (range_nodup _) hmem]
    · simp [coeff_monomial]
    · intro k _ hne
      simp [coeff_monomial, Ne.symm hne]
  else
    rw [coeff_eq_zero_of_length_le p (by omega)]
    symm
    apply listSum_zero_of_all
    intro k hk
    have hlt : k < N := List.mem_range.mp hk
    have hne : i ≠ k := by omega
    simp [coeff_monomial, hne]

/-! ## 3. Evaluation and Ring Homomorphism `map` -/

def evalList (a : R) : List R → R
  | [] => 0
  | c :: cs => c + a * evalList a cs

theorem evalList_trim (a : R) (l : List R) : evalList a (trim l) = evalList a l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [trim_cons]
    split
    · rename_i h
      have hcs : evalList a cs = 0 := by rw [← ih, h.1]; rfl
      rw [evalList, evalList, h.2, hcs, CommRing.mul_zero, CommRing.add_zero]
    · rw [evalList, evalList, ih]

def eval (a : R) (p : Poly R) : R := evalList a p.coeffs

theorem eval_mk' (a : R) (l : List R) : eval a (mk' l) = evalList a l :=
  evalList_trim a l

@[simp] theorem eval_zero (a : R) : eval a (0 : Poly R) = 0 := rfl

@[simp] theorem eval_one (a : R) : eval a (1 : Poly R) = 1 := by
  change evalList a (trim [1]) = 1
  rw [evalList_trim, evalList, evalList, CommRing.mul_zero, CommRing.add_zero]

@[simp] theorem eval_C (a r : R) : eval a (C r) = r := by
  rw [C, eval_mk', evalList, evalList, CommRing.mul_zero, CommRing.add_zero]

@[simp] theorem eval_X (a : R) : eval a (X : Poly R) = a := by
  rw [X, eval_mk', evalList, evalList, evalList, CommRing.mul_zero, CommRing.add_zero,
      CommRing.mul_one, CommRing.zero_add]

omit [DecidableEq R] in
theorem evalList_addList (a : R) (xs ys : List R) :
    evalList a (addList xs ys) = evalList a xs + evalList a ys := by
  induction xs generalizing ys with
  | nil => simp [addList, evalList, CommRing.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, evalList, CommRing.add_zero]
    | cons y ys =>
      simp only [addList, evalList, ih, CommRing.left_distrib]
      calc (x + y) + (a * evalList a xs + a * evalList a ys)
          = x + (y + a * evalList a xs) + a * evalList a ys := by
              rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc y, ← CommRing.add_assoc]
        _ = x + (a * evalList a xs + y) + a * evalList a ys := by
              rw [CommRing.add_comm y]
        _ = (x + a * evalList a xs) + (y + a * evalList a ys) := by
              rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc x]

theorem eval_add (a : R) (p q : Poly R) : eval a (p + q) = eval a p + eval a q := by
  change eval a (mk' (addList p.coeffs q.coeffs)) = _
  rw [eval_mk', evalList_addList]
  rfl

theorem eval_neg (a : R) (p : Poly R) : eval a (-p) = -(eval a p) := by
  apply CommRing.neg_unique
  rw [← eval_add, CommRing.add_neg_cancel, eval_zero]

theorem eval_sub (a : R) (p q : Poly R) : eval a (p - q) = eval a p - eval a q := by
  rw [CommRing.sub_eq_add_neg, eval_add, eval_neg]; rfl

omit [DecidableEq R] in
theorem evalList_map_mul (a r : R) (ys : List R) :
    evalList a (ys.map (r * ·)) = r * evalList a ys := by
  induction ys with
  | nil => simp [evalList, CommRing.mul_zero]
  | cons y ys ih =>
    simp only [List.map_cons, evalList, ih, CommRing.left_distrib]
    congr 1
    rw [← CommRing.mul_assoc, CommRing.mul_comm a r, CommRing.mul_assoc]

omit [DecidableEq R] in
theorem evalList_mulList (a : R) (xs ys : List R) :
    evalList a (mulList xs ys) = evalList a xs * evalList a ys := by
  induction xs with
  | nil => simp [mulList, evalList, CommRing.zero_mul]
  | cons x xs ih =>
    simp only [mulList, evalList_addList, evalList_map_mul, evalList, CommRing.zero_add, ih]
    rw [CommRing.right_distrib, CommRing.mul_assoc]

theorem eval_mul (a : R) (p q : Poly R) : eval a (p * q) = eval a p * eval a q := by
  change eval a (mk' (mulList p.coeffs q.coeffs)) = _
  rw [eval_mk', evalList_mulList]
  rfl

theorem eval_smul (a r : R) (p : Poly R) : eval a (smul r p) = r * eval a p := by
  rw [← C_mul_eq_smul, eval_mul, eval_C]

theorem eval_pow (a : R) (p : Poly R) (k : Nat) : eval a (p ^ k) = (eval a p) ^ k := by
  induction k with
  | zero => exact eval_one a
  | succ k ih => rw [CommRing.npow_succ, CommRing.npow_succ, eval_mul, ih]

theorem eval_monomial (a : R) (k : Nat) (r : R) : eval a (monomial k r) = r * a ^ k := by
  rw [monomial_eq_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]

theorem eval_listSum (a : R) {l : List β} (f : β → Poly R) :
    eval a (listSum (l.map f)) = listSum (l.map (fun x => eval a (f x))) := by
  induction l with
  | nil => exact eval_zero a
  | cons x xs ih => simp [listSum, eval_add, ih]

theorem eval_listProd (a : R) {l : List β} (f : β → Poly R) :
    eval a (listProd (l.map f)) = listProd (l.map (fun x => eval a (f x))) := by
  induction l with
  | nil => exact eval_one a
  | cons x xs ih => simp [listProd, eval_mul, ih]

theorem eval_sumFin (a : R) {n : Nat} (f : Fin n → Poly R) :
    eval a (sumFin f) = sumFin (fun i => eval a (f i)) := by
  induction n with
  | zero => exact eval_zero a
  | succ n ih => simp [sumFin_succ, eval_add, ih]

theorem eval_nsmul (a : R) (n : Nat) (p : Poly R) : eval a (nsmul n p) = nsmul n (eval a p) := by
  induction n with
  | zero => exact eval_zero a
  | succ n ih => simp [CommRing.nsmul_succ, eval_add, ih]

end RingOps

section MapOps

variable {R : Type u} {S : Type v} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]

def map (f : R → S) (p : Poly R) : Poly S :=
  mk' (p.coeffs.map f)

theorem coeff_map {f : R → S} (hf0 : f 0 = 0) (p : Poly R) (i : Nat) :
    (map f p).coeff i = f (p.coeff i) := by
  rw [map, coeff_mk']
  have h : ∀ (l : List R) (j : Nat), (l.map f).getD j 0 = f (l.getD j 0) := by
    intro l
    induction l with
    | nil => intro j; simp [hf0]
    | cons a as ih =>
      intro j
      cases j with
      | zero => rfl
      | succ j => exact ih j
  exact h p.coeffs i

theorem length_map_le (f : R → S) (p : Poly R) : (map f p).coeffs.length ≤ p.coeffs.length := by
  calc (map f p).coeffs.length ≤ (p.coeffs.map f).length := length_mk'_le _
    _ = p.coeffs.length := List.length_map f

theorem map_zero {f : R → S} (hf0 : f 0 = 0) : map f (0 : Poly R) = 0 := by
  apply ext; intro i; rw [coeff_map hf0, coeff_zero, coeff_zero, hf0]

theorem map_C {f : R → S} (hf0 : f 0 = 0) (r : R) : map f (C r) = C (f r) := by
  apply ext; intro i; rw [coeff_map hf0, coeff_C, coeff_C]
  split
  · rfl
  · exact hf0

theorem map_monomial {f : R → S} (hf0 : f 0 = 0) (k : Nat) (r : R) :
    map f (monomial k r) = monomial k (f r) := by
  apply ext; intro i; rw [coeff_map hf0, coeff_monomial, coeff_monomial]
  split
  · rfl
  · exact hf0

theorem map_add {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (p q : Poly R) : map f (p + q) = map f p + map f q := by
  apply ext; intro i; rw [coeff_map hf0, coeff_add, coeff_add, coeff_map hf0, coeff_map hf0, hfadd]

theorem map_listSum {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    {l : List β} (g : β → Poly R) :
    map f (listSum (l.map g)) = listSum (l.map (fun x => map f (g x))) := by
  induction l with
  | nil => exact map_zero hf0
  | cons x xs ih => simp [listSum, map_add hf0 hfadd, ih]

theorem map_sumFin {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    {n : Nat} (g : Fin n → Poly R) :
    map f (sumFin g) = sumFin (fun i => map f (g i)) := by
  induction n with
  | zero => exact map_zero hf0
  | succ n ih => simp [sumFin_succ, map_add hf0 hfadd, ih]

theorem map_one {f : R → S} (hf0 : f 0 = 0) (hf1 : f 1 = 1) : map f (1 : Poly R) = 1 := by
  rw [← C_one, map_C hf0, hf1, C_one]

theorem map_X {f : R → S} (hf0 : f 0 = 0) (hf1 : f 1 = 1) : map f (X : Poly R) = X := by
  apply ext; intro i; rw [coeff_map hf0, coeff_X, coeff_X]
  split
  · exact hf1
  · exact hf0

theorem map_mul {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b) (p q : Poly R) :
    map f (p * q) = map f p * map f q := by
  apply ext; intro k
  rw [coeff_map hf0, coeff_mul, coeff_mul]
  have hsum : ∀ (l : List Nat) (g : Nat → R),
      f (listSum (l.map g)) = listSum (l.map (fun i => f (g i))) := by
    intro l g
    induction l with
    | nil => exact hf0
    | cons a as ih => simp [listSum, hfadd, ih]
  rw [hsum]
  apply listSum_map_congr
  intro i _
  rw [hfmul, coeff_map hf0, coeff_map hf0]

theorem map_sub {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (p q : Poly R) : map f (p - q) = map f p - map f q := by
  have hfneg : ∀ a, f (-a) = -(f a) := by
    intro a
    apply CommRing.neg_unique
    rw [← hfadd, CommRing.add_neg_cancel, hf0]
  apply ext; intro i
  rw [coeff_map hf0, coeff_sub, coeff_sub, coeff_map hf0, coeff_map hf0,
      CommRing.sub_eq_add_neg, hfadd, hfneg, CommRing.sub_eq_add_neg]

theorem map_listProd {f : R → S} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfmul : ∀ a b, f (a * b) = f a * f b)
    {l : List β} (g : β → Poly R) :
    map f (listProd (l.map g)) = listProd (l.map (fun x => map f (g x))) := by
  induction l with
  | nil => exact map_one hf0 hf1
  | cons x xs ih => simp [listProd, map_mul hf0 hfadd hfmul, ih]

theorem eval_map {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b) (a : R) (p : Poly R) :
    eval (f a) (map f p) = f (eval a p) := by
  rw [map, eval_mk']
  have h : ∀ (l : List R), evalList (f a) (l.map f) = f (evalList a l) := by
    intro l
    induction l with
    | nil => simp [evalList, hf0]
    | cons c cs ih => simp [evalList, ih, hfadd, hfmul]
  exact h p.coeffs

omit [DecidableEq R] [DecidableEq S] in
theorem map_nsmul {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (n : Nat) (a : R) : f (nsmul n a) = nsmul n (f a) := by
  induction n with
  | zero => exact hf0
  | succ n ih => simp [CommRing.nsmul_succ, hfadd, ih]

end MapOps

/-! ## 4. Constructive Monic Euclidean Division over ANY `CommRing R` -/

section MonicDiv

variable {R : Type u} [CommRing R] [DecidableEq R]

def Monic (g : Poly R) : Prop :=
  g.coeffs ≠ [] ∧ g.coeff (g.coeffs.length - 1) = 1

def divModMonicFuel : Nat → Poly R → Poly R → Poly R × Poly R
  | 0, f, _ => (0, f)
  | fuel + 1, f, g =>
    if g.coeffs.length = 0 ∨ f.coeffs.length < g.coeffs.length then
      (0, f)
    else
      let k := f.coeffs.length - g.coeffs.length
      let lc := f.coeff (f.coeffs.length - 1)
      let term := monomial k lc
      let f' := f - term * g
      let (q', r) := divModMonicFuel fuel f' g
      (term + q', r)

def divModMonic (f g : Poly R) : Poly R × Poly R :=
  divModMonicFuel f.coeffs.length f g

theorem divModMonic_step_length_lt {f g : Poly R} (hg : Monic g)
    (hle : g.coeffs.length ≤ f.coeffs.length) :
    let k := f.coeffs.length - g.coeffs.length
    let lc := f.coeff (f.coeffs.length - 1)
    (f - monomial k lc * g).coeffs.length < f.coeffs.length := by
  intro k lc
  have hgpos : 0 < g.coeffs.length := list_length_pos_of_ne_nil hg.1
  have hfpos : 0 < f.coeffs.length := by omega
  have hle' : (f - monomial k lc * g).coeffs.length ≤ f.coeffs.length - 1 := by
    apply length_le_of_coeff_zero
    intro i hi
    rw [coeff_sub, coeff_monomial_mul]
    if hki : k ≤ i then
      simp only [hki, ↓reduceIte]
      if hi_eq : i = f.coeffs.length - 1 then
        subst hi_eq
        have hsub : f.coeffs.length - 1 - k = g.coeffs.length - 1 := by omega
        rw [hsub, hg.2, CommRing.mul_one, CommRing.sub_self]
      else
        have hfl : f.coeffs.length ≤ i := by omega
        have hgl : g.coeffs.length ≤ i - k := by omega
        rw [coeff_eq_zero_of_length_le f hfl, coeff_eq_zero_of_length_le g hgl,
            CommRing.mul_zero, CommRing.sub_self]
    else
      omega
  omega

theorem divModMonicFuel_spec (g : Poly R) (hg : Monic g) :
    ∀ (fuel : Nat) (f : Poly R), f.coeffs.length ≤ fuel →
      let qr := divModMonicFuel fuel f g
      f = qr.1 * g + qr.2 ∧ qr.2.coeffs.length < g.coeffs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro f hf
    have hf0 : f.coeffs.length = 0 := Nat.eq_zero_of_le_zero hf
    have hgpos : 0 < g.coeffs.length := list_length_pos_of_ne_nil hg.1
    simp [divModMonicFuel, CommRing.zero_mul, CommRing.zero_add, hf0, hgpos]
  | succ fuel ih =>
    intro f hf
    simp only [divModMonicFuel]
    split
    · rename_i hcond
      have hgpos : 0 < g.coeffs.length := list_length_pos_of_ne_nil hg.1
      have hlt : f.coeffs.length < g.coeffs.length := by
        rcases hcond with h0 | hlt
        · omega
        · exact hlt
      exact ⟨by rw [CommRing.zero_mul, CommRing.zero_add], hlt⟩
    · rename_i hcond
      have hle : g.coeffs.length ≤ f.coeffs.length := by omega
      let k := f.coeffs.length - g.coeffs.length
      let lc := f.coeff (f.coeffs.length - 1)
      let f' := f - monomial k lc * g
      have hlt' : f'.coeffs.length < f.coeffs.length := divModMonic_step_length_lt hg hle
      have ⟨heq', hrlt⟩ := ih f' (by omega)
      refine ⟨?_, hrlt⟩
      change f = (monomial k lc + (divModMonicFuel fuel f' g).1) * g + (divModMonicFuel fuel f' g).2
      rw [CommRing.right_distrib, CommRing.add_assoc, ← heq']
      change f = monomial k lc * g + (f - monomial k lc * g)
      rw [CommRing.add_comm, CommRing.sub_add_cancel]

theorem divModMonic_spec (f g : Poly R) (hg : Monic g) :
    let qr := divModMonic f g
    f = qr.1 * g + qr.2 ∧ qr.2.coeffs.length < g.coeffs.length :=
  divModMonicFuel_spec g hg f.coeffs.length f (Nat.le_refl _)

/-- Induction principle for `divModMonic` allowing clean degree-invariant propagation. -/
theorem divModMonic_ind (g : Poly R) (hg : Monic g)
    (Inv : Poly R → Poly R → Poly R → Prop)
    (hbase : ∀ f, f.coeffs.length < g.coeffs.length → Inv f 0 f)
    (hstep : ∀ f q' r, g.coeffs.length ≤ f.coeffs.length →
      let k := f.coeffs.length - g.coeffs.length
      let lc := f.coeff (f.coeffs.length - 1)
      Inv (f - monomial k lc * g) q' r → Inv f (monomial k lc + q') r) :
    ∀ f, Inv f (divModMonic f g).1 (divModMonic f g).2 := by
  have hfuel : ∀ fuel f, f.coeffs.length ≤ fuel →
      Inv f (divModMonicFuel fuel f g).1 (divModMonicFuel fuel f g).2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro f hf
      have hf0 : f.coeffs.length = 0 := Nat.eq_zero_of_le_zero hf
      have hgpos : 0 < g.coeffs.length := list_length_pos_of_ne_nil hg.1
      exact hbase f (by omega)
    | succ fuel ih =>
      intro f hf
      simp only [divModMonicFuel]
      split
      · rename_i hcond
        have hgpos : 0 < g.coeffs.length := list_length_pos_of_ne_nil hg.1
        have hlt : f.coeffs.length < g.coeffs.length := by
          rcases hcond with h0 | hlt
          · omega
          · exact hlt
        exact hbase f hlt
      · rename_i hcond
        have hle : g.coeffs.length ≤ f.coeffs.length := by omega
        let k := f.coeffs.length - g.coeffs.length
        let lc := f.coeff (f.coeffs.length - 1)
        let f' := f - monomial k lc * g
        have hlt' : f'.coeffs.length < f.coeffs.length := divModMonic_step_length_lt hg hle
        exact hstep f (divModMonicFuel fuel f' g).1 (divModMonicFuel fuel f' g).2 hle (ih f' (by omega))
  intro f
  exact hfuel f.coeffs.length f (Nat.le_refl _)

theorem monic_one (h01 : (0 : R) ≠ 1) : Monic (1 : Poly R) := by
  have h1 : (1 : Poly R) ≠ 0 := by
    intro h
    have hc := congrArg (fun p => coeff p 0) h
    simp [coeff_one, coeff_zero] at hc
    exact h01 hc.symm
  have hlen : (1 : Poly R).coeffs.length = 1 := by
    have hle : (1 : Poly R).coeffs.length ≤ 1 := length_mk'_le [1]
    have hne : (1 : Poly R).coeffs ≠ [] := fun h => h1 ((coeffs_eq_nil_iff _).mp h)
    have hpos : 0 < (1 : Poly R).coeffs.length := list_length_pos_of_ne_nil hne
    omega
  refine ⟨fun h => h1 ((coeffs_eq_nil_iff _).mp h), ?_⟩
  rw [hlen]; simp [coeff_one]

theorem monic_X_sub_C {R : Type u} [CommRing R] [DecidableEq R] (h01 : (0 : R) ≠ 1) (s : R) :
    Monic (X - C s) ∧ (X - C s).coeffs.length = 2 := by
  have hc0 : (X - C s).coeff 0 = -s := by
    rw [coeff_sub, coeff_X, coeff_C]; simp [CommRing.zero_sub]
  have hc1 : (X - C s).coeff 1 = 1 := by
    rw [coeff_sub, coeff_X, coeff_C]; simp [CommRing.sub_zero]
  have hle : (X - C s).coeffs.length ≤ 2 := by
    apply length_le_of_coeff_zero
    intro i hi
    rw [coeff_sub, coeff_X, coeff_C]
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [h0, h1, CommRing.sub_self]
  have hge : 2 ≤ (X - C s).coeffs.length := by
    if hlt : (X - C s).coeffs.length < 2 then
      exfalso
      have hz := coeff_eq_zero_of_length_le (X - C s) (i := 1) (by omega)
      rw [hc1] at hz
      exact h01 hz.symm
    else omega
  have hlen : (X - C s).coeffs.length = 2 := by omega
  refine ⟨⟨?_, ?_⟩, hlen⟩
  · intro hnil; rw [hnil] at hlen; exact Nat.noConfusion hlen
  · rw [hlen]; exact hc1

theorem monic_mul {R : Type u} [CommRing R] [DecidableEq R] (h01 : (0 : R) ≠ 1)
    {p q : Poly R} (hp : Monic p) (hq : Monic q) :
    Monic (p * q) ∧ (p * q).coeffs.length + 1 = p.coeffs.length + q.coeffs.length := by
  have hp_pos : 0 < p.coeffs.length := list_length_pos_of_ne_nil hp.1
  have hq_pos : 0 < q.coeffs.length := list_length_pos_of_ne_nil hq.1
  let d := p.coeffs.length + q.coeffs.length - 2
  have hcd : (p * q).coeff d = 1 := by
    rw [coeff_mul]
    have hmem : p.coeffs.length - 1 ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    rw [listSum_map_single (range_nodup _) hmem]
    · have hsub : d - (p.coeffs.length - 1) = q.coeffs.length - 1 := by omega
      rw [hsub, hp.2, hq.2, CommRing.mul_one]
    · intro i hi hne
      have hlt : i < d + 1 := List.mem_range.mp hi
      if hltp : i < p.coeffs.length - 1 then
        have hqle : q.coeffs.length ≤ d - i := by omega
        rw [coeff_eq_zero_of_length_le q hqle, CommRing.mul_zero]
      else
        have hple : p.coeffs.length ≤ i := by omega
        rw [coeff_eq_zero_of_length_le p hple, CommRing.zero_mul]
  have hle : (p * q).coeffs.length ≤ d + 1 := by
    apply length_le_of_coeff_zero
    intro k hk
    rw [coeff_mul]
    apply listSum_zero_of_all
    intro i hi
    if hpi : p.coeffs.length ≤ i then
      rw [coeff_eq_zero_of_length_le p hpi, CommRing.zero_mul]
    else
      have hqi : q.coeffs.length ≤ k - i := by omega
      rw [coeff_eq_zero_of_length_le q hqi, CommRing.mul_zero]
  have hge : d + 1 ≤ (p * q).coeffs.length := by
    if hlt : (p * q).coeffs.length < d + 1 then
      exfalso
      have hz := coeff_eq_zero_of_length_le (p * q) (i := d) (by omega)
      rw [hcd] at hz
      exact h01 hz.symm
    else omega
  have hlen : (p * q).coeffs.length = d + 1 := by omega
  refine ⟨⟨?_, ?_⟩, by omega⟩
  · intro hnil; rw [hnil] at hlen; exact Nat.noConfusion hlen
  · rw [hlen]; simp only [Nat.add_sub_cancel]; exact hcd

def vanishPoly (S : List R) : Poly R :=
  listProd (S.map (fun s => X - C s))

theorem monic_vanishPoly (h01 : (0 : R) ≠ 1) (S : List R) :
    Monic (vanishPoly S) ∧ (vanishPoly S).coeffs.length = S.length + 1 := by
  induction S with
  | nil =>
    have h1 := monic_one h01
    have hlen : (1 : Poly R).coeffs.length = 1 := by
      have hle : (1 : Poly R).coeffs.length ≤ 1 := length_mk'_le [1]
      have hpos : 0 < (1 : Poly R).coeffs.length := list_length_pos_of_ne_nil h1.1
      omega
    exact ⟨h1, hlen⟩
  | cons s ss ih =>
    have hstep : vanishPoly (s :: ss) = (X - C s) * vanishPoly ss := rfl
    rw [hstep]
    have ⟨hm1, hl1⟩ := monic_X_sub_C h01 s
    have ⟨hm2, hl2⟩ := ih
    have ⟨hm, hl⟩ := monic_mul h01 hm1 hm2
    exact ⟨hm, by simp only [List.length_cons]; omega⟩

theorem eval_vanishPoly_of_mem {S : List R} {s : R} (hs : s ∈ S) :
    eval s (vanishPoly S) = 0 := by
  rw [vanishPoly, eval_listProd]
  apply listProd_eq_zero_of_mem
  have hmem : eval s (X - C s) ∈ S.map (fun a => eval s (X - C a)) :=
    List.mem_map_of_mem hs
  rw [eval_sub, eval_X, eval_C, CommRing.sub_self] at hmem
  exact hmem

end MonicDiv

/-! ## 5. Constructive Hasse Derivatives and Taylor Shift -/

section HasseDeriv

variable {R : Type u} [CommRing R] [DecidableEq R]

def hasseDeriv (k : Nat) (p : Poly R) : Poly R :=
  mk' ((List.range p.coeffs.length).map (fun i => nsmul (choose (i + k) k) (p.coeff (i + k))))

theorem coeff_hasseDeriv (k : Nat) (p : Poly R) (i : Nat) :
    (hasseDeriv k p).coeff i = nsmul (choose (i + k) k) (p.coeff (i + k)) := by
  rw [hasseDeriv, coeff_mk']
  if hi : i < p.coeffs.length then
    exact getD_map_range p.coeffs.length _ i hi
  else
    have hlen : ((List.range p.coeffs.length).map
        (fun i => nsmul (choose (i + k) k) (p.coeff (i + k)))).length ≤ i := by
      simp; omega
    rw [getD_eq_zero_of_length_le hlen]
    rw [coeff_eq_zero_of_length_le p (by omega), CommRing.nsmul_zero_right]

theorem hasseDeriv_zero (p : Poly R) : hasseDeriv 0 p = p := by
  apply ext; intro i
  rw [coeff_hasseDeriv, Nat.add_zero, choose_zero_right, CommRing.nsmul_one]

theorem hasseDeriv_add (k : Nat) (p q : Poly R) :
    hasseDeriv k (p + q) = hasseDeriv k p + hasseDeriv k q := by
  apply ext; intro i
  rw [coeff_add, coeff_hasseDeriv, coeff_hasseDeriv, coeff_hasseDeriv, coeff_add,
      CommRing.nsmul_add_right]

theorem hasseDeriv_zero_poly (k : Nat) : hasseDeriv k (0 : Poly R) = 0 := by
  apply ext; intro i
  rw [coeff_hasseDeriv, coeff_zero, coeff_zero, CommRing.nsmul_zero_right]

theorem hasseDeriv_C_succ (k : Nat) (r : R) : hasseDeriv (k + 1) (C r) = 0 := by
  apply ext; intro i
  rw [coeff_hasseDeriv, coeff_C, coeff_zero]
  simp [CommRing.nsmul_zero_right]

theorem hasseDeriv_comp (k j : Nat) (p : Poly R) :
    hasseDeriv k (hasseDeriv j p) = nsmul (choose (k + j) k) (hasseDeriv (k + j) p) := by
  apply ext; intro i
  rw [coeff_hasseDeriv, coeff_hasseDeriv, coeff_nsmul, coeff_hasseDeriv]
  rw [← CommRing.nsmul_mul, ← CommRing.nsmul_mul]
  have hadd : i + (k + j) = i + k + j := by omega
  rw [hadd, choose_mul_choose i k j]

theorem hasseDeriv_succ_horner (k : Nat) (c : R) (q : Poly R) :
    hasseDeriv (k + 1) (C c + X * q) = hasseDeriv k q + X * hasseDeriv (k + 1) q := by
  apply ext; intro i
  rw [coeff_add, coeff_hasseDeriv, coeff_add, coeff_C, coeff_X_mul, coeff_hasseDeriv, coeff_X_mul]
  have hne : i + (k + 1) ≠ 0 := by omega
  have hsub : i + (k + 1) - 1 = i + k := by omega
  simp only [hne, ↓reduceIte, CommRing.zero_add, hsub]
  cases i with
  | zero =>
    simp only [Nat.zero_add, ↓reduceIte, CommRing.add_zero]
    rw [choose_self, choose_self]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_hasseDeriv]
    have heq1 : i + 1 + (k + 1) = (i + 1 + k) + 1 := by omega
    have heq2 : i + (k + 1) = i + 1 + k := by omega
    rw [heq1, choose_succ_succ, CommRing.nsmul_add, heq2]

theorem hasseDeriv_map {S : Type v} [CommRing S] [DecidableEq S]
    {f : R → S} (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (k : Nat) (p : Poly R) :
    map f (hasseDeriv k p) = hasseDeriv k (map f p) := by
  apply ext; intro i
  rw [coeff_map hf0, coeff_hasseDeriv, coeff_hasseDeriv, coeff_map hf0]
  exact map_nsmul hf0 hfadd _ _

/-- Taylor shift `compShift p a = p(X + C a)` via Horner's method. -/
def compShiftList (a : R) : List R → Poly R
  | [] => 0
  | c :: cs => C c + (X + C a) * compShiftList a cs

theorem compShiftList_trim (a : R) (l : List R) :
    compShiftList a (trim l) = compShiftList a l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [trim_cons]
    split
    · rename_i h
      have hcs : compShiftList a cs = 0 := by rw [← ih, h.1]; rfl
      rw [compShiftList, compShiftList, h.2, hcs, C_zero, CommRing.mul_zero, CommRing.add_zero]
    · rw [compShiftList, compShiftList, ih]

def compShift (p : Poly R) (a : R) : Poly R :=
  compShiftList a p.coeffs

theorem compShift_mk' (l : List R) (a : R) : compShift (mk' l) a = compShiftList a l :=
  compShiftList_trim a l

theorem compShift_zero (a : R) : compShift (0 : Poly R) a = 0 := rfl

theorem compShift_one (a : R) : compShift (1 : Poly R) a = 1 := by
  change compShiftList a (trim [1]) = 1
  rw [compShiftList_trim, compShiftList, compShiftList, CommRing.mul_zero, CommRing.add_zero, C_one]

theorem compShift_C (r a : R) : compShift (C r) a = C r := by
  conv => lhs; rw [C]
  rw [compShift_mk', compShiftList, compShiftList, CommRing.mul_zero, CommRing.add_zero]

theorem compShift_X (a : R) : compShift (X : Poly R) a = X + C a := by
  conv => lhs; rw [X]
  rw [compShift_mk', compShiftList, compShiftList, compShiftList,
      CommRing.mul_zero, CommRing.add_zero, C_zero, C_one, CommRing.mul_one, CommRing.zero_add]

theorem compShiftList_addList (a : R) (xs ys : List R) :
    compShiftList a (addList xs ys) = compShiftList a xs + compShiftList a ys := by
  induction xs generalizing ys with
  | nil => simp [addList, compShiftList, CommRing.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, compShiftList, CommRing.add_zero]
    | cons y ys =>
      simp only [addList, compShiftList, ih, C_add, CommRing.left_distrib]
      calc (C x + C y) + ((X + C a) * compShiftList a xs + (X + C a) * compShiftList a ys)
          = C x + (C y + (X + C a) * compShiftList a xs) + (X + C a) * compShiftList a ys := by
              rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (C y), ← CommRing.add_assoc]
        _ = C x + ((X + C a) * compShiftList a xs + C y) + (X + C a) * compShiftList a ys := by
              rw [CommRing.add_comm (C y)]
        _ = (C x + (X + C a) * compShiftList a xs) + (C y + (X + C a) * compShiftList a ys) := by
              rw [CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (C x)]

theorem compShift_add (p q : Poly R) (a : R) :
    compShift (p + q) a = compShift p a + compShift q a := by
  change compShift (mk' (addList p.coeffs q.coeffs)) a = _
  rw [compShift_mk', compShiftList_addList]
  rfl

theorem compShiftList_map_mul (a r : R) (ys : List R) :
    compShiftList a (ys.map (r * ·)) = C r * compShiftList a ys := by
  induction ys with
  | nil => simp [compShiftList, CommRing.mul_zero]
  | cons y ys ih =>
    simp only [List.map_cons, compShiftList, ih, C_mul, CommRing.left_distrib]
    congr 1
    rw [← CommRing.mul_assoc, CommRing.mul_comm (X + C a) (C r), CommRing.mul_assoc]

theorem compShiftList_mulList (a : R) (xs ys : List R) :
    compShiftList a (mulList xs ys) = compShiftList a xs * compShiftList a ys := by
  induction xs with
  | nil => simp [mulList, compShiftList, CommRing.zero_mul]
  | cons x xs ih =>
    simp only [mulList, compShiftList_addList, compShiftList_map_mul, compShiftList, C_zero,
               CommRing.zero_add, ih]
    calc C x * compShiftList a ys + (X + C a) * (compShiftList a xs * compShiftList a ys)
        = C x * compShiftList a ys + ((X + C a) * compShiftList a xs) * compShiftList a ys := by
            rw [CommRing.mul_assoc]
      _ = (C x + (X + C a) * compShiftList a xs) * compShiftList a ys := by
            rw [← CommRing.right_distrib]

theorem compShift_mul (p q : Poly R) (a : R) :
    compShift (p * q) a = compShift p a * compShift q a := by
  change compShift (mk' (mulList p.coeffs q.coeffs)) a = _
  rw [compShift_mk', compShiftList_mulList]
  rfl

theorem compShift_neg (p : Poly R) (a : R) :
    compShift (-p) a = -(compShift p a) := by
  apply CommRing.neg_unique
  rw [← compShift_add, CommRing.add_neg_cancel, compShift_zero]

theorem compShift_sub (p q : Poly R) (a : R) :
    compShift (p - q) a = compShift p a - compShift q a := by
  rw [CommRing.sub_eq_add_neg, compShift_add, compShift_neg]; rfl

theorem compShift_zero_right (p : Poly R) : compShift p 0 = p := by
  induction p using horner_ind with
  | h0 => rfl
  | hstep c q ih =>
    rw [compShift_add, compShift_C, compShift_mul, compShift_X, C_zero, CommRing.add_zero, ih]

theorem compShift_pow (p : Poly R) (a : R) (k : Nat) :
    compShift (p ^ k) a = (compShift p a) ^ k := by
  induction k with
  | zero => exact compShift_one a
  | succ k ih => rw [CommRing.npow_succ, CommRing.npow_succ, compShift_mul, ih]

theorem compShift_compShift (p : Poly R) (a b : R) :
    compShift (compShift p a) b = compShift p (a + b) := by
  induction p using horner_ind with
  | h0 => simp [compShift_zero]
  | hstep c q ih =>
    rw [compShift_add, compShift_C, compShift_mul, compShift_X]
    rw [compShift_add, compShift_C, compShift_mul, compShift_add, compShift_X, compShift_C, ih]
    rw [compShift_add, compShift_C, compShift_mul, compShift_X]
    rw [CommRing.add_assoc, ← C_add, CommRing.add_comm b a]

theorem eval_compShift (p : Poly R) (a b : R) : eval b (compShift p a) = eval (b + a) p := by
  induction p using horner_ind with
  | h0 => simp [compShift_zero]
  | hstep c q ih =>
    rw [compShift_add, compShift_C, compShift_mul, compShift_X]
    rw [eval_add, eval_C, eval_mul, eval_add, eval_X, eval_C, ih]
    rw [eval_add, eval_C, eval_mul, eval_X]

/-- **Taylor Shift Theorem (Characteristic-Free):** `(p(X + a))_k = (D^(k) p)(a)`. -/
theorem coeff_compShift (p : Poly R) (a : R) (k : Nat) :
    (compShift p a).coeff k = eval a (hasseDeriv k p) := by
  induction p using horner_ind generalizing k with
  | h0 => simp [compShift_zero, hasseDeriv_zero_poly]
  | hstep c q ih =>
    rw [compShift_add, compShift_C, compShift_mul, compShift_X]
    rw [CommRing.right_distrib, ← CommRing.add_assoc]
    cases k with
    | zero =>
      rw [hasseDeriv_zero, coeff_add, coeff_add, coeff_C, coeff_X_mul, C_mul_eq_smul, coeff_smul]
      simp only [↓reduceIte, CommRing.add_zero]
      rw [ih 0, hasseDeriv_zero, eval_add, eval_C, eval_mul, eval_X]
    | succ k =>
      rw [hasseDeriv_succ_horner, coeff_add, coeff_add, coeff_C, coeff_X_mul, C_mul_eq_smul, coeff_smul]
      simp only [Nat.succ_ne_zero, ↓reduceIte, CommRing.zero_add, Nat.add_sub_cancel]
      rw [ih k, ih (k + 1), eval_add, eval_mul, eval_X]

end HasseDeriv

/-! ## 6. Multiplicity Root-Counting Bounds over Any Field -/

section FieldRoots

variable {K : Type u} [Field K] [DecidableEq K]

def VanishesMult1 (p : Poly K) (a : K) (m : Nat) : Prop :=
  ∀ k < m, eval a (hasseDeriv k p) = 0

theorem poly_mul_ne_zero {p q : Poly K} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 ∧ (p * q).coeffs.length + 1 = p.coeffs.length + q.coeffs.length := by
  have hp_pos : 0 < p.coeffs.length := list_length_pos_of_ne_nil (fun h => hp ((coeffs_eq_nil_iff p).mp h))
  have hq_pos : 0 < q.coeffs.length := list_length_pos_of_ne_nil (fun h => hq ((coeffs_eq_nil_iff q).mp h))
  let d := p.coeffs.length + q.coeffs.length - 2
  have hcd : (p * q).coeff d = p.coeff (p.coeffs.length - 1) * q.coeff (q.coeffs.length - 1) := by
    rw [coeff_mul]
    have hmem : p.coeffs.length - 1 ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    rw [listSum_map_single (range_nodup _) hmem]
    · have hsub : d - (p.coeffs.length - 1) = q.coeffs.length - 1 := by omega
      rw [hsub]
    · intro i hi hne
      if hltp : i < p.coeffs.length - 1 then
        have hqle : q.coeffs.length ≤ d - i := by omega
        rw [coeff_eq_zero_of_length_le q hqle, CommRing.mul_zero]
      else
        have hple : p.coeffs.length ≤ i := by omega
        rw [coeff_eq_zero_of_length_le p hple, CommRing.zero_mul]
  have hne : (p * q).coeff d ≠ 0 := by
    rw [hcd]
    exact field_mul_ne_zero (coeff_last_ne_zero hp) (coeff_last_ne_zero hq)
  have hle : (p * q).coeffs.length ≤ d + 1 := by
    apply length_le_of_coeff_zero
    intro k hk
    rw [coeff_mul]
    apply listSum_zero_of_all
    intro i _
    if hpi : p.coeffs.length ≤ i then
      rw [coeff_eq_zero_of_length_le p hpi, CommRing.zero_mul]
    else
      have hqi : q.coeffs.length ≤ k - i := by omega
      rw [coeff_eq_zero_of_length_le q hqi, CommRing.mul_zero]
  have hge : d + 1 ≤ (p * q).coeffs.length := by
    if hlt : (p * q).coeffs.length < d + 1 then
      exfalso
      exact hne (coeff_eq_zero_of_length_le (p * q) (by omega))
    else omega
  refine ⟨?_, by omega⟩
  intro hz
  rw [hz, coeff_zero] at hne
  exact hne rfl

theorem poly_mul_eq_zero {p q : Poly K} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  if hp : p = 0 then
    exact Or.inl hp
  else if hq : q = 0 then
    exact Or.inr hq
  else
    exact absurd h (poly_mul_ne_zero hp hq).1

theorem exists_X_pow_mul_of_coeff_zero (p : Poly K) (m : Nat) (h : ∀ k < m, p.coeff k = 0) :
    ∃ r : Poly K, p = X ^ m * r := by
  let r : Poly K := mk' ((List.range p.coeffs.length).map (fun i => p.coeff (i + m)))
  refine ⟨r, ?_⟩
  apply ext; intro k
  have hpow : (X : Poly K) ^ m = monomial m 1 := by
    rw [monomial_eq_C_mul_X_pow, C_one, CommRing.one_mul]
  rw [hpow, coeff_monomial_mul, CommRing.one_mul]
  if hmk : m ≤ k then
    simp only [hmk, ↓reduceIte]
    rw [coeff_mk']
    if hlt : k - m < p.coeffs.length then
      rw [getD_map_range p.coeffs.length _ (k - m) hlt, Nat.sub_add_cancel hmk]
    else
      have hlen : ((List.range p.coeffs.length).map (fun i => p.coeff (i + m))).length ≤ k - m := by
        simp; omega
      rw [getD_eq_zero_of_length_le hlen]
      exact coeff_eq_zero_of_length_le p (by omega)
  else
    simp only [hmk, ↓reduceIte]
    exact h k (by omega)

/-- If `p` vanishes to multiplicity `≥ m` at `a`, then `(X - C a)^m ∣ p`. -/
theorem pow_sub_dvd_of_vanishesMult1 {p : Poly K} {a : K} {m : Nat}
    (h : VanishesMult1 p a m) :
    ∃ r : Poly K, p = (X - C a) ^ m * r := by
  have hcoeff : ∀ k < m, (compShift p a).coeff k = 0 := by
    intro k hk
    rw [coeff_compShift]
    exact h k hk
  obtain ⟨r, hr⟩ := exists_X_pow_mul_of_coeff_zero (compShift p a) m hcoeff
  refine ⟨compShift r (-a), ?_⟩
  have hback : compShift (compShift p a) (-a) = p := by
    rw [compShift_compShift, CommRing.add_neg_cancel, compShift_zero_right]
  rw [← hback, hr, compShift_mul, compShift_pow, compShift_X, C_neg]
  rfl

theorem X_sub_C_dvd_of_eval_zero {p : Poly K} {a : K} (h : eval a p = 0) :
    ∃ r : Poly K, p = (X - C a) * r := by
  have hv : VanishesMult1 p a 1 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [hasseDeriv_zero]
    exact h
  obtain ⟨r, hr⟩ := pow_sub_dvd_of_vanishesMult1 hv
  rw [CommRing.npow_one] at hr
  exact ⟨r, hr⟩

theorem dvd_of_pow_sub_dvd_mul {a b : K} (hab : a ≠ b) {r : Poly K} :
    ∀ (k : Nat), (∃ s, (X - C b) * r = (X - C a) ^ k * s) →
      ∃ t, r = (X - C a) ^ k * t := by
  intro k
  induction k generalizing r with
  | zero =>
    intro _
    exact ⟨r, by rw [CommRing.npow_zero, CommRing.one_mul]⟩
  | succ k ih =>
    intro ⟨s, hs⟩
    have hev : eval a ((X - C b) * r) = 0 := by
      rw [hs, eval_mul, eval_pow, eval_sub, eval_X, eval_C, CommRing.sub_self,
          CommRing.zero_npow (Nat.succ_ne_zero k), CommRing.zero_mul]
    rw [eval_mul, eval_sub, eval_X, eval_C] at hev
    have hne : a - b ≠ 0 := by
      intro h0
      exact hab (CommRing.sub_eq_zero.mp h0)
    have hra : eval a r = 0 := by
      rcases field_mul_eq_zero hev with h1 | h2
      · exact absurd h1 hne
      · exact h2
    obtain ⟨r', hr'⟩ := X_sub_C_dvd_of_eval_zero hra
    have hs' : (X - C b) * r' = (X - C a) ^ k * s := by
      have hfactor : (X - C a) * ((X - C b) * r' - (X - C a) ^ k * s) = 0 := by
        rw [CommRing.mul_sub]
        have h1 : (X - C a) * ((X - C b) * r') = (X - C b) * ((X - C a) * r') := by
          rw [← CommRing.mul_assoc, CommRing.mul_comm (X - C a) (X - C b), CommRing.mul_assoc]
        have h2 : (X - C a) * ((X - C a) ^ k * s) = (X - C a) ^ (k + 1) * s := by
          rw [← CommRing.mul_assoc, CommRing.npow_succ, CommRing.mul_comm (X - C a)]
        rw [h1, ← hr', h2, hs, CommRing.sub_self]
      have hxa_ne : (X - C a : Poly K) ≠ 0 := by
        have hm := (monic_X_sub_C Field.zero_ne_one a).1
        intro hz; exact hm.1 ((coeffs_eq_nil_iff _).mpr hz)
      rcases poly_mul_eq_zero hfactor with hz1 | hz2
      · exact absurd hz1 hxa_ne
      · exact CommRing.sub_eq_zero.mp hz2
    obtain ⟨t, ht⟩ := ih ⟨s, hs'⟩
    refine ⟨t, ?_⟩
    rw [hr', ht, ← CommRing.mul_assoc, CommRing.npow_succ, CommRing.mul_comm (X - C a)]

theorem dvd_of_pow_sub_dvd_pow_mul {a b : K} (hab : a ≠ b) (m k : Nat) {r : Poly K}
    (h : ∃ s, (X - C b) ^ m * r = (X - C a) ^ k * s) :
    ∃ t, r = (X - C a) ^ k * t := by
  induction m generalizing r with
  | zero =>
    rw [CommRing.npow_zero, CommRing.one_mul] at h
    exact h
  | succ m ih =>
    have h1 : ∃ s, (X - C b) * ((X - C b) ^ m * r) = (X - C a) ^ k * s := by
      obtain ⟨s, hs⟩ := h
      refine ⟨s, ?_⟩
      rw [← CommRing.mul_assoc, CommRing.mul_comm (X - C b), ← CommRing.npow_succ]
      exact hs
    exact ih (dvd_of_pow_sub_dvd_mul hab k h1)

theorem prod_pow_sub_dvd {p : Poly K} {S : List K} (hnd : S.Nodup) (m : K → Nat)
    (hv : ∀ a ∈ S, VanishesMult1 p a (m a)) :
    ∃ r : Poly K, p = listProd (S.map (fun a => (X - C a) ^ (m a))) * r := by
  induction S generalizing p with
  | nil =>
    exact ⟨p, by simp [listProd, CommRing.one_mul]⟩
  | cons b bs ih =>
    have ⟨hb_notin, hbs⟩ := List.nodup_cons.mp hnd
    obtain ⟨r1, hr1⟩ := pow_sub_dvd_of_vanishesMult1 (hv b (List.Mem.head _))
    have hv_r1 : ∀ a ∈ bs, VanishesMult1 r1 a (m a) := by
      intro a ha
      have hab : a ≠ b := fun heq => hb_notin (heq ▸ ha)
      have hdvd_p := pow_sub_dvd_of_vanishesMult1 (hv a (List.Mem.tail _ ha))
      rw [hr1] at hdvd_p
      obtain ⟨t, ht⟩ := dvd_of_pow_sub_dvd_pow_mul hab (m b) (m a) hdvd_p
      intro k hk
      rw [← coeff_compShift, ht, compShift_mul, compShift_pow, compShift_sub, compShift_X, compShift_C]
      have hxa : X + C a - C a = X := by
        rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, ← C_neg, ← C_add,
            CommRing.add_neg_cancel, C_zero, CommRing.add_zero]
      rw [hxa]
      have hpow : (X : Poly K) ^ (m a) = monomial (m a) 1 := by
        rw [monomial_eq_C_mul_X_pow, C_one, CommRing.one_mul]
      rw [hpow, coeff_monomial_mul]
      have hnot : ¬ (m a ≤ k) := by omega
      simp [hnot]
    obtain ⟨r2, hr2⟩ := ih hbs hv_r1
    refine ⟨r2, ?_⟩
    rw [List.map_cons, listProd_cons, CommRing.mul_assoc, ← hr2, ← hr1]

theorem monic_pow {p : Poly K} (hp : Monic p) (k : Nat) :
    Monic (p ^ k) ∧ (p ^ k).coeffs.length = k * (p.coeffs.length - 1) + 1 := by
  induction k with
  | zero =>
    have h1 := monic_one (R := K) Field.zero_ne_one
    have hlen : (1 : Poly K).coeffs.length = 1 := by
      have hle : (1 : Poly K).coeffs.length ≤ 1 := length_mk'_le [1]
      have hpos : 0 < (1 : Poly K).coeffs.length := list_length_pos_of_ne_nil h1.1
      omega
    exact ⟨h1, by rw [CommRing.npow_zero, hlen]; simp⟩
  | succ k ih =>
    rw [CommRing.npow_succ]
    have ⟨hm, hl⟩ := monic_mul Field.zero_ne_one ih.1 hp
    refine ⟨hm, ?_⟩
    have hp_pos : 0 < p.coeffs.length := list_length_pos_of_ne_nil hp.1
    rw [ih.2] at hl
    have hmul : (k + 1) * (p.coeffs.length - 1) = k * (p.coeffs.length - 1) + (p.coeffs.length - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem monic_listProd_pow_sub (S : List K) (m : K → Nat) :
    Monic (listProd (S.map (fun a => (X - C a) ^ (m a)))) ∧
    (listProd (S.map (fun a => (X - C a) ^ (m a)))).coeffs.length = (S.map m).sum + 1 := by
  induction S with
  | nil =>
    have h1 := monic_one (R := K) Field.zero_ne_one
    have hlen : (1 : Poly K).coeffs.length = 1 := by
      have hle : (1 : Poly K).coeffs.length ≤ 1 := length_mk'_le [1]
      have hpos : 0 < (1 : Poly K).coeffs.length := list_length_pos_of_ne_nil h1.1
      omega
    exact ⟨h1, by simp [listProd, hlen]⟩
  | cons a as ih =>
    simp only [List.map_cons, listProd_cons, List.sum_cons]
    have ⟨hm_lin, hl_lin⟩ := monic_X_sub_C Field.zero_ne_one a
    have ⟨hm_pow, hl_pow⟩ := monic_pow hm_lin (m a)
    have hl_pow' : ((X - C a) ^ (m a)).coeffs.length = m a + 1 := by
      rw [hl_lin] at hl_pow; simpa using hl_pow
    have ⟨hm, hl⟩ := monic_mul Field.zero_ne_one hm_pow ih.1
    refine ⟨hm, ?_⟩
    rw [hl_pow', ih.2] at hl
    omega

/-- **Univariate Multiplicity Root-Counting Theorem:**
If `p ≠ 0` vanishes with multiplicity `≥ m a` at each distinct point `a ∈ S`,
then `∑_{a ∈ S} m a ≤ p.natDegree`. -/
theorem sum_mult1_le_natDegree {p : Poly K} (hp : p ≠ 0) {S : List K} (hnd : S.Nodup)
    (m : K → Nat) (hv : ∀ a ∈ S, VanishesMult1 p a (m a)) :
    (S.map m).sum ≤ p.natDegree := by
  obtain ⟨r, hr⟩ := prod_pow_sub_dvd hnd m hv
  have ⟨hm_prod, hl_prod⟩ := monic_listProd_pow_sub S m
  have hprod_ne : listProd (S.map (fun a => (X - C a) ^ (m a))) ≠ 0 := by
    intro h; exact hm_prod.1 ((coeffs_eq_nil_iff _).mpr h)
  have hr_ne : r ≠ 0 := by
    intro h; rw [h, CommRing.mul_zero] at hr; exact hp hr
  have ⟨_, hlen⟩ := poly_mul_ne_zero hprod_ne hr_ne
  rw [← hr, hl_prod] at hlen
  have hr_pos : 0 < r.coeffs.length := list_length_pos_of_ne_nil (fun h => hr_ne ((coeffs_eq_nil_iff r).mp h))
  unfold natDegree
  omega

/-- Univariate simple root-counting bound: if `p.coeffs.length ≤ S.length` and `p` vanishes on `S`, then `p = 0`. -/
theorem eq_zero_of_vanishes_on_nodup {p : Poly K} {S : List K} (hnd : S.Nodup)
    (hlen : p.coeffs.length ≤ S.length) (hv : ∀ a ∈ S, eval a p = 0) : p = 0 := by
  if hp : p = 0 then
    exact hp
  else
    exfalso
    have hvm : ∀ a ∈ S, VanishesMult1 p a 1 := by
      intro a ha k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hasseDeriv_zero]
      exact hv a ha
    have hbound := sum_mult1_le_natDegree hp hnd (fun _ => 1) hvm
    have hsum : (S.map (fun _ => 1)).sum = S.length := by
      clear hnd hlen hv hvm hbound
      induction S with
      | nil => rfl
      | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih]; omega
    rw [hsum] at hbound
    have hp_pos : 0 < p.coeffs.length := list_length_pos_of_ne_nil (fun h => hp ((coeffs_eq_nil_iff p).mp h))
    unfold natDegree at hbound
    omega

/-- Univariate multiplicity vanishing bound: if `p.coeffs.length ≤ m * S.length` and `p` vanishes
to multiplicity `≥ m` on `S`, then `p = 0`. -/
theorem eq_zero_of_vanishesMult1_on_nodup {p : Poly K} {S : List K} (hnd : S.Nodup)
    {m : Nat} (hlen : p.coeffs.length ≤ m * S.length)
    (hv : ∀ a ∈ S, VanishesMult1 p a m) : p = 0 := by
  if hp : p = 0 then
    exact hp
  else
    exfalso
    have hbound := sum_mult1_le_natDegree hp hnd (fun _ => m) hv
    have hsum : (S.map (fun _ => m)).sum = m * S.length := by
      clear hnd hlen hv hbound
      induction S with
      | nil => simp
      | cons _ xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_succ]; omega
    rw [hsum] at hbound
    have hp_pos : 0 < p.coeffs.length := list_length_pos_of_ne_nil (fun h => hp ((coeffs_eq_nil_iff p).mp h))
    unfold natDegree at hbound
    omega

end FieldRoots

end Poly

end PolyMethod
