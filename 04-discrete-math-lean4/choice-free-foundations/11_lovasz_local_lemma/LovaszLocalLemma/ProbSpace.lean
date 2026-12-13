-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.RatQ

/-!
# Choice-Free Finite Discrete Probability Spaces and Hypercube Product Independence

Defines finite weighted probability spaces `(Ω, support, weight)` over exact rationals `Q`,
decidable events `Event Ω := Ω → Bool`, conditional probability, constructive witness
extraction (`findWitness`, zero `Classical.choice`), mutual independence, and the uniform
`v`-dimensional Boolean hypercube `bitCube v` with complete inductive proofs of:
1. Disjoint-support independence (`bitCube_indep_of_disjoint`), and
2. Exact cylinder probability (`bitCube_prob_agree`).
-/

namespace LovaszLocalLemma

open Q

/-- A decidable event on a sample space `Ω`. -/
abbrev Event (Ω : Type u) := Ω → Bool

namespace Event

def trueE {Ω : Type u} : Event Ω := fun _ => true
def falseE {Ω : Type u} : Event Ω := fun _ => false
def notE {Ω : Type u} (A : Event Ω) : Event Ω := fun ω => !(A ω)
def andE {Ω : Type u} (A B : Event Ω) : Event Ω := fun ω => A ω && B ω
def orE {Ω : Type u} (A B : Event Ω) : Event Ω := fun ω => A ω || B ω

/-- Event that every bad event `A j` with `j ∈ S` is avoided (`A j ω = false`). -/
def avoidAll {ι : Type u} {Ω : Type v} (A : ι → Event Ω) (S : List ι) : Event Ω :=
  fun ω => S.all (fun j => !(A j ω))

/-- Event that every event `A j` (`j ∈ T`) takes truth value `pol j`. -/
def matchAll {ι : Type u} {Ω : Type v} (A : ι → Event Ω) (T : List ι) (pol : ι → Bool) : Event Ω :=
  fun ω => T.all (fun j => A j ω == pol j)

theorem avoidAll_eq_matchAll_false {ι : Type u} {Ω : Type v}
    (A : ι → Event Ω) (S : List ι) (ω : Ω) :
    avoidAll A S ω = matchAll A S (fun _ => false) ω := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    unfold avoidAll matchAll at ih ⊢
    simp only [List.all_cons]
    have h1 : (!(A a ω)) = (A a ω == false) := by cases A a ω <;> rfl
    rw [h1, ih]

theorem avoidAll_nil {ι : Type u} {Ω : Type v} (A : ι → Event Ω) (ω : Ω) :
    avoidAll A [] ω = true := rfl

theorem avoidAll_cons {ι : Type u} {Ω : Type v} (A : ι → Event Ω) (j : ι) (S : List ι) (ω : Ω) :
    avoidAll A (j :: S) ω = ((!(A j ω)) && avoidAll A S ω) := rfl

theorem avoidAll_append {ι : Type u} {Ω : Type v} (A : ι → Event Ω) (S1 S2 : List ι) (ω : Ω) :
    avoidAll A (S1 ++ S2) ω = (avoidAll A S1 ω && avoidAll A S2 ω) := by
  unfold avoidAll
  exact List.all_append

theorem avoidAll_filter_partition {ι : Type u} {Ω : Type v}
    (A : ι → Event Ω) (S : List ι) (p : ι → Bool) (ω : Ω) :
    avoidAll A S ω = avoidAll A (S.filter p ++ S.filter (fun j => !p j)) ω := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    rw [avoidAll_cons, ih, avoidAll_append]
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, avoidAll_cons, avoidAll_append]
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        avoidAll_append, avoidAll_cons]
      cases A a ω <;> cases avoidAll A (t.filter p) ω <;>
        cases avoidAll A (t.filter (fun j => !p j)) ω <;> rfl

end Event

open Event

/-- A finite weighted discrete probability space over exact rationals `Q`. -/
structure ProbSpace (Ω : Type u) where
  support : List Ω
  weight : Ω → Q
  weight_nonneg : ∀ ω ∈ support, Q.zero ≤ weight ω
  sum_one : Q.qsum support weight ≈ Q.one

namespace ProbSpace

/-- Exact rational probability of an event `E`. -/
def prob {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω) : Q :=
  Q.qsum (P.support.filter E) P.weight

/-- Exact rational conditional probability `Pr[A | B] = Pr[A ∧ B] / Pr[B]`. -/
def condProb {Ω : Type u} (P : ProbSpace Ω) (A B : Event Ω) : Q :=
  P.prob (andE A B) / P.prob B

theorem prob_nonneg {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω) :
    Q.zero ≤ P.prob E :=
  Q.qsum_nonneg (fun ω hω => P.weight_nonneg ω (List.mem_filter.mp hω).1)

theorem prob_le_one {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω) :
    P.prob E ≤ Q.one :=
  Q.le_of_eqv_right (Q.qsum_filter_le P.support E P.weight P.weight_nonneg) P.sum_one

theorem prob_true {Ω : Type u} (P : ProbSpace Ω) :
    P.prob trueE ≈ Q.one := by
  have hflt : P.support.filter trueE = P.support := by
    induction P.support with
    | nil => rfl
    | cons a t ih => simp [trueE]
  unfold prob
  rw [hflt]
  exact P.sum_one

theorem prob_false {Ω : Type u} (P : ProbSpace Ω) :
    P.prob falseE = Q.zero := by
  have hflt : P.support.filter falseE = [] := by
    induction P.support with
    | nil => rfl
    | cons a t ih => simp [falseE, ih]
  unfold prob
  rw [hflt]
  rfl

theorem prob_congr {Ω : Type u} (P : ProbSpace Ω) {E F : Event Ω}
    (h : ∀ ω ∈ P.support, E ω = F ω) :
    P.prob E = P.prob F :=
  Q.qsum_filter_congr P.support E F P.weight h

theorem prob_mono {Ω : Type u} (P : ProbSpace Ω) {E F : Event Ω}
    (h : ∀ ω ∈ P.support, E ω = true → F ω = true) :
    P.prob E ≤ P.prob F :=
  Q.qsum_filter_mono P.support E F P.weight P.weight_nonneg h

theorem prob_add_not {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω) :
    P.prob E + P.prob (notE E) ≈ Q.one :=
  Q.eqv_trans (Q.qsum_filter_add_not P.support E P.weight) P.sum_one

theorem prob_and_add_and_not {Ω : Type u} (P : ProbSpace Ω) (A B : Event Ω) :
    P.prob (andE A B) + P.prob (andE (notE A) B) ≈ P.prob B := by
  unfold prob
  have h1 : P.support.filter (andE A B) = (P.support.filter B).filter A := by
    induction P.support with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, andE]
      by_cases hB : B a = true <;> by_cases hA : A a = true <;> simp [hB, hA, ih]
  have h2 : P.support.filter (andE (notE A) B) = (P.support.filter B).filter (fun ω => !A ω) := by
    induction P.support with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons, andE, notE]
      by_cases hB : B a = true <;> by_cases hA : A a = true <;> simp [hB, hA, ih]
  rw [h1, h2]
  exact Q.qsum_filter_add_not (P.support.filter B) A P.weight

theorem prob_disjoint_or {Ω : Type u} (P : ProbSpace Ω) {A B : Event Ω}
    (hdisj : ∀ ω ∈ P.support, (!(A ω && B ω)) = true) :
    P.prob (orE A B) ≈ P.prob A + P.prob B := by
  have h1 : P.prob (andE A (orE A B)) + P.prob (andE (notE A) (orE A B)) ≈ P.prob (orE A B) :=
    P.prob_and_add_and_not A (orE A B)
  have hA : P.prob (andE A (orE A B)) = P.prob A := by
    apply P.prob_congr
    intro ω _
    simp only [andE, orE]
    cases A ω <;> cases B ω <;> rfl
  have hB : P.prob (andE (notE A) (orE A B)) = P.prob B := by
    apply P.prob_congr
    intro ω hω
    have hd := hdisj ω hω
    simp only [andE, notE, orE]
    cases hAa : A ω <;> cases hBa : B ω <;> simp_all
  rw [hA, hB] at h1
  exact Q.eqv_symm h1

theorem prob_avoidAll_nil {ι : Type u} {Ω : Type v} (P : ProbSpace Ω) (A : ι → Event Ω) :
    P.prob (avoidAll A []) ≈ Q.one :=
  P.prob_true

theorem prob_avoidAll_cons_add {ι : Type u} {Ω : Type v}
    (P : ProbSpace Ω) (A : ι → Event Ω) (j : ι) (S : List ι) :
    P.prob (andE (A j) (avoidAll A S)) + P.prob (avoidAll A (j :: S)) ≈ P.prob (avoidAll A S) := by
  have h := P.prob_and_add_and_not (A j) (avoidAll A S)
  have heq : P.prob (andE (notE (A j)) (avoidAll A S)) = P.prob (avoidAll A (j :: S)) :=
    P.prob_congr (fun _ _ => rfl)
  rw [heq] at h
  exact h

/-- **Constructive Witness Extractor (Zero `Classical.choice`):**
Whenever an event `E` has strictly positive probability, returns an explicit sample
`ω ∈ P.support` satisfying `E ω = true`. -/
def findWitness {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω)
    (hpos : Q.zero < P.prob E) : { ω : Ω // ω ∈ P.support ∧ E ω = true } :=
  let ⟨ω, hmem, _⟩ := Q.qsum_find_pos (P.support.filter E) P.weight hpos
  let ⟨hsup, hE⟩ := List.mem_filter.mp hmem
  ⟨ω, hsup, hE⟩

theorem exists_of_prob_pos {Ω : Type u} (P : ProbSpace Ω) (E : Event Ω)
    (hpos : Q.zero < P.prob E) : ∃ ω ∈ P.support, E ω = true :=
  let ⟨ω, hsup, hE⟩ := P.findWitness E hpos
  ⟨ω, hsup, hE⟩

/-- **Mutual Independence with respect to a Dependency Digraph `adj`:**
For every `i : Fin n`, event `A i` is mutually independent of the Boolean algebra
generated by `{ A j | j ≠ i ∧ adj i j = false }`. -/
def MutuallyIndep {Ω : Type u} (P : ProbSpace Ω) {n : Nat}
    (A : Fin n → Event Ω) (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (T : List (Fin n)) (pol : Fin n → Bool),
    (∀ j ∈ T, j ≠ i ∧ adj i j = false) →
    P.prob (andE (A i) (matchAll A T pol)) ≈ P.prob (A i) * P.prob (matchAll A T pol)

theorem MutuallyIndep.avoidAll {Ω : Type u} {P : ProbSpace Ω} {n : Nat}
    {A : Fin n → Event Ω} {adj : Fin n → Fin n → Bool}
    (h : P.MutuallyIndep A adj) (i : Fin n) (T : List (Fin n))
    (hT : ∀ j ∈ T, j ≠ i ∧ adj i j = false) :
    P.prob (andE (A i) (Event.avoidAll A T)) ≈ P.prob (A i) * P.prob (Event.avoidAll A T) := by
  have hm := h i T (fun _ => false) hT
  have h1 : P.prob (andE (A i) (Event.avoidAll A T)) =
            P.prob (andE (A i) (matchAll A T (fun _ => false))) := by
    apply P.prob_congr
    intro ω _
    simp only [andE, avoidAll_eq_matchAll_false]
  have h2 : P.prob (Event.avoidAll A T) = P.prob (matchAll A T (fun _ => false)) := by
    apply P.prob_congr
    intro ω _
    exact avoidAll_eq_matchAll_false A T ω
  rw [h1, h2]
  exact hm

end ProbSpace

/-! ### Uniform Boolean Hypercube `bitCube v` and Disjoint-Support Independence -/

/-- Prepend a Boolean value at coordinate `0` of an assignment `Fin v → Bool`. -/
def consAssign {v : Nat} (b : Bool) (σ : Fin v → Bool) : Fin (v + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨k + 1, h⟩ => σ ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- All `2^v` Boolean assignments `Fin v → Bool`, enumerated constructively. -/
def allAssign : (v : Nat) → List (Fin v → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | v + 1 => (allAssign v).map (consAssign false) ++ (allAssign v).map (consAssign true)

theorem allAssign_length (v : Nat) : (allAssign v).length = 2 ^ v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [allAssign, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Number of assignments in `allAssign v` satisfying `E`. -/
def countE (v : Nat) (E : Event (Fin v → Bool)) : Nat :=
  ((allAssign v).filter E).length

private theorem filter_map_length {α β : Type _} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

theorem countE_succ (v : Nat) (E : Event (Fin (v + 1) → Bool)) :
    countE (v + 1) E =
      countE v (fun σ => E (consAssign false σ)) + countE v (fun σ => E (consAssign true σ)) := by
  unfold countE
  simp only [allAssign, List.filter_append, List.length_append, filter_map_length]

theorem countE_congr {v : Nat} {E F : Event (Fin v → Bool)}
    (h : ∀ σ, E σ = F σ) : countE v E = countE v F := by
  unfold countE
  have hflt : (allAssign v).filter E = (allAssign v).filter F := by
    induction allAssign v with
    | nil => rfl
    | cons a t ih => simp only [List.filter_cons, h a, ih]
  rw [hflt]

/-- Uniform probability space on `{0, 1}^v` (`Fin v → Bool`) with weight `1 / 2^v`. -/
def bitCube (v : Nat) : ProbSpace (Fin v → Bool) where
  support := allAssign v
  weight := fun _ => Q.unitFrac (2 ^ v) (Nat.pow_pos (by decide))
  weight_nonneg := fun _ _ => Q.mkRat_nonneg (Nat.pow_pos (by decide)) (by decide)
  sum_one := by
    have h1 := Q.qsum_const (allAssign v) (Q.unitFrac (2 ^ v) (Nat.pow_pos (by decide)))
    rw [allAssign_length v] at h1
    have h2 : Q.ofNat (2 ^ v) * Q.unitFrac (2 ^ v) (Nat.pow_pos (by decide)) ≈ Q.one := by
      change (((2 ^ v : Nat) : Int) * 1) * (1 : Int) = (1 : Int) * ((1 * 2 ^ v : Nat) : Int)
      simp
    exact Q.eqv_trans h1 h2

theorem bitCube_prob_eq (v : Nat) (E : Event (Fin v → Bool)) :
    (bitCube v).prob E ≈ Q.mkRat (countE v E : Int) (2 ^ v) (Nat.pow_pos (by decide)) := by
  unfold ProbSpace.prob bitCube countE
  have h1 := Q.qsum_const ((allAssign v).filter E) (Q.unitFrac (2 ^ v) (Nat.pow_pos (by decide)))
  have h2 : Q.ofNat ((allAssign v).filter E).length *
            Q.unitFrac (2 ^ v) (Nat.pow_pos (by decide)) ≈
            Q.mkRat (((allAssign v).filter E).length : Int) (2 ^ v) (Nat.pow_pos (by decide)) := by
    change ((((allAssign v).filter E).length : Int) * 1) * ((2 ^ v : Nat) : Int) =
           (((allAssign v).filter E).length : Int) * ((1 * 2 ^ v : Nat) : Int)
    simp
  exact Q.eqv_trans h1 h2

/-- Event `E` on `{0, 1}^v` depends only on coordinates where `mask x = true`. -/
def DependsOnlyOn {v : Nat} (E : Event (Fin v → Bool)) (mask : Fin v → Bool) : Prop :=
  ∀ σ τ : Fin v → Bool, (∀ x : Fin v, mask x = true → σ x = τ x) → E σ = E τ

private theorem dependsOnlyOn_tail {v : Nat} {E : Event (Fin (v + 1) → Bool)}
    {mask : Fin (v + 1) → Bool} (h : DependsOnlyOn E mask) (b : Bool) :
    DependsOnlyOn (fun σ => E (consAssign b σ)) (fun i => mask i.succ) := by
  intro σ τ hst
  apply h
  intro x hx
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ =>
    exact hst ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx

private theorem eq_cons_of_mask_zero_false {v : Nat} {E : Event (Fin (v + 1) → Bool)}
    {mask : Fin (v + 1) → Bool} (h : DependsOnlyOn E mask) (h0 : mask 0 = false)
    (σ : Fin v → Bool) :
    E (consAssign false σ) = E (consAssign true σ) := by
  apply h
  intro x hx
  match x with
  | ⟨0, _⟩ =>
    have h0' : mask ⟨0, Nat.zero_lt_succ v⟩ = false := h0
    rw [h0'] at hx; cases hx
  | ⟨k + 1, _⟩ => rfl

/-- Core combinatorial independence identity on `{0, 1}^v`:
if `E` and `F` depend on disjoint coordinate masks, then
`count(E ∧ F) * 2^v = count(E) * count(F)`. -/
theorem countE_and_of_disjoint {v : Nat}
    {E F : Event (Fin v → Bool)} {m1 m2 : Fin v → Bool}
    (hE : DependsOnlyOn E m1) (hF : DependsOnlyOn F m2)
    (hdisj : ∀ x : Fin v, m1 x = true → m2 x = false) :
    countE v (andE E F) * 2 ^ v = countE v E * countE v F := by
  induction v with
  | zero =>
    unfold countE allAssign andE
    simp only [Nat.pow_zero, Nat.mul_one, List.filter_cons, List.filter_nil]
    cases E (fun i => Fin.elim0 i) <;> cases F (fun i => Fin.elim0 i) <;> rfl
  | succ v ih =>
    rw [countE_succ v (andE E F), countE_succ v E, countE_succ v F, Nat.pow_succ]
    have hE0 := dependsOnlyOn_tail hE false
    have hE1 := dependsOnlyOn_tail hE true
    have hF0 := dependsOnlyOn_tail hF false
    have hF1 := dependsOnlyOn_tail hF true
    have hdisj' : ∀ x : Fin v, m1 x.succ = true → m2 x.succ = false :=
      fun x hx => hdisj x.succ hx
    cases hm1 : m1 0 with
    | false =>
      have hEq : ∀ σ, E (consAssign false σ) = E (consAssign true σ) :=
        eq_cons_of_mask_zero_false hE hm1
      have hcE : countE v (fun σ => E (consAssign true σ)) =
                 countE v (fun σ => E (consAssign false σ)) :=
        countE_congr (fun σ => (hEq σ).symm)
      have hih0 := ih hE0 hF0 hdisj'
      have hih1 := ih hE1 hF1 hdisj'
      rw [hcE] at hih1 ⊢
      have h0 : countE v (fun σ => andE E F (consAssign false σ)) * 2 ^ v =
                countE v (fun σ => E (consAssign false σ)) *
                countE v (fun σ => F (consAssign false σ)) := hih0
      have h1 : countE v (fun σ => andE E F (consAssign true σ)) * 2 ^ v =
                countE v (fun σ => E (consAssign false σ)) *
                countE v (fun σ => F (consAssign true σ)) := hih1
      calc
        (countE v (fun σ => andE E F (consAssign false σ)) +
         countE v (fun σ => andE E F (consAssign true σ))) * (2 ^ v * 2)
          = (countE v (fun σ => andE E F (consAssign false σ)) * 2 ^ v +
             countE v (fun σ => andE E F (consAssign true σ)) * 2 ^ v) * 2 := by
               rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
        _ = (countE v (fun σ => E (consAssign false σ)) * countE v (fun σ => F (consAssign false σ)) +
             countE v (fun σ => E (consAssign false σ)) * countE v (fun σ => F (consAssign true σ))) * 2 := by
               rw [h0, h1]
        _ = (countE v (fun σ => E (consAssign false σ)) + countE v (fun σ => E (consAssign false σ))) *
            (countE v (fun σ => F (consAssign false σ)) + countE v (fun σ => F (consAssign true σ))) := by
               rw [← Nat.mul_add, Nat.mul_comm _ 2, ← Nat.mul_assoc, Nat.mul_comm 2 _,
                   Nat.mul_two]
    | true =>
      have hm2 : m2 0 = false := hdisj 0 hm1
      have hFq : ∀ σ, F (consAssign false σ) = F (consAssign true σ) :=
        eq_cons_of_mask_zero_false hF hm2
      have hcF : countE v (fun σ => F (consAssign true σ)) =
                 countE v (fun σ => F (consAssign false σ)) :=
        countE_congr (fun σ => (hFq σ).symm)
      have hih0 := ih hE0 hF0 hdisj'
      have hih1 := ih hE1 hF1 hdisj'
      rw [hcF] at hih1 ⊢
      have h0 : countE v (fun σ => andE E F (consAssign false σ)) * 2 ^ v =
                countE v (fun σ => E (consAssign false σ)) *
                countE v (fun σ => F (consAssign false σ)) := hih0
      have h1 : countE v (fun σ => andE E F (consAssign true σ)) * 2 ^ v =
                countE v (fun σ => E (consAssign true σ)) *
                countE v (fun σ => F (consAssign false σ)) := hih1
      calc
        (countE v (fun σ => andE E F (consAssign false σ)) +
         countE v (fun σ => andE E F (consAssign true σ))) * (2 ^ v * 2)
          = (countE v (fun σ => andE E F (consAssign false σ)) * 2 ^ v +
             countE v (fun σ => andE E F (consAssign true σ)) * 2 ^ v) * 2 := by
               rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
        _ = (countE v (fun σ => E (consAssign false σ)) * countE v (fun σ => F (consAssign false σ)) +
             countE v (fun σ => E (consAssign true σ)) * countE v (fun σ => F (consAssign false σ))) * 2 := by
               rw [h0, h1]
        _ = (countE v (fun σ => E (consAssign false σ)) + countE v (fun σ => E (consAssign true σ))) *
            (countE v (fun σ => F (consAssign false σ)) + countE v (fun σ => F (consAssign false σ))) := by
               rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_two]

/-- **Disjoint-Support Independence on `{0, 1}^v`:**
Any two events depending on disjoint subsets of coordinates are independent under `bitCube v`. -/
theorem bitCube_indep_of_disjoint {v : Nat}
    {E F : Event (Fin v → Bool)} {m1 m2 : Fin v → Bool}
    (hE : DependsOnlyOn E m1) (hF : DependsOnlyOn F m2)
    (hdisj : ∀ x : Fin v, m1 x = true → m2 x = false) :
    (bitCube v).prob (andE E F) ≈ (bitCube v).prob E * (bitCube v).prob F := by
  have hc := countE_and_of_disjoint hE hF hdisj
  have hpEF := bitCube_prob_eq v (andE E F)
  have hpE := bitCube_prob_eq v E
  have hpF := bitCube_prob_eq v F
  have hmul : Q.mkRat (countE v (andE E F) : Int) (2 ^ v) (Nat.pow_pos (by decide)) ≈
      Q.mkRat (countE v E : Int) (2 ^ v) (Nat.pow_pos (by decide)) *
      Q.mkRat (countE v F : Int) (2 ^ v) (Nat.pow_pos (by decide)) := by
    change (countE v (andE E F) : Int) * ((2 ^ v * 2 ^ v : Nat) : Int) =
           ((countE v E : Int) * (countE v F : Int)) * ((2 ^ v : Nat) : Int)
    have hci : ((countE v (andE E F) * 2 ^ v : Nat) : Int) =
               ((countE v E * countE v F : Nat) : Int) := congrArg (fun k : Nat => (k : Int)) hc
    rw [Int.natCast_mul, Int.natCast_mul] at hci
    rw [Int.natCast_mul, ← Int.mul_assoc, hci]
  exact Q.eqv_trans hpEF (Q.eqv_trans hmul (Q.eqv_symm (Q.mul_eqv_mul hpE hpF)))

/-- Any conjunction `matchAll A T pol` depends only on the union of the coordinate masks of `T`. -/
theorem dependsOnlyOn_matchAll {v : Nat} {ι : Type _}
    (A : ι → Event (Fin v → Bool)) (supp : ι → Fin v → Bool)
    (hA : ∀ j, DependsOnlyOn (A j) (supp j))
    (T : List ι) (pol : ι → Bool) :
    DependsOnlyOn (matchAll A T pol) (fun x => T.any (fun j => supp j x)) := by
  intro σ τ hst
  induction T with
  | nil => rfl
  | cons a t ih =>
    have ha : A a σ = A a τ := by
      apply hA a
      intro x hx
      apply hst x
      simp [hx]
    have ht : matchAll A t pol σ = matchAll A t pol τ := by
      apply ih
      intro x hx
      apply hst x
      simp [hx]
    unfold matchAll at ht ⊢
    simp only [List.all_cons]
    rw [ha, ht]

/-- **Universal Mutual Independence Theorem on `{0, 1}^v`:**
If each event `A i` depends only on coordinates `supp i`, and `adj i j = false` (for `j ≠ i`)
implies `supp i` and `supp j` are disjoint, then `bitCube v` satisfies `MutuallyIndep A adj`. -/
theorem bitCube_mutuallyIndep {v n : Nat}
    (A : Fin n → Event (Fin v → Bool))
    (supp : Fin n → Fin v → Bool)
    (adj : Fin n → Fin n → Bool)
    (hA : ∀ i, DependsOnlyOn (A i) (supp i))
    (hdisj : ∀ i j : Fin n, j ≠ i → adj i j = false →
      ∀ x : Fin v, supp i x = true → supp j x = false) :
    (bitCube v).MutuallyIndep A adj := by
  intro i T pol hT
  refine bitCube_indep_of_disjoint (hA i) (dependsOnlyOn_matchAll A supp hA T pol) ?_
  intro x hix
  induction T with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    have ⟨hne, hadj⟩ := hT a (List.Mem.head _)
    have hax : supp a x = false := hdisj i a hne hadj x hix
    have htx : t.any (fun j => supp j x) = false :=
      ih (fun j hj => hT j (List.Mem.tail _ hj))
    rw [hax, htx]
    rfl

/-! ### Exact Cylinder Probability on `{0, 1}^v` -/

/-- Event that `σ` agrees with `target` on all coordinates where `mask x = true`. -/
def agreeOn {v : Nat} (mask target : Fin v → Bool) : Event (Fin v → Bool) :=
  fun σ => (List.finRange v).all (fun x => !mask x || (σ x == target x))

/-- Number of coordinates in `Fin v` where `mask x = true`. -/
def popcount (v : Nat) (mask : Fin v → Bool) : Nat :=
  ((List.finRange v).filter mask).length

private theorem finRange_succ (v : Nat) :
    List.finRange (v + 1) = (0 : Fin (v + 1)) :: (List.finRange v).map Fin.succ :=
  List.finRange_succ

private theorem agreeOn_cons {v : Nat} (mask target : Fin (v + 1) → Bool)
    (b : Bool) (σ : Fin v → Bool) :
    agreeOn mask target (consAssign b σ) =
      ((!mask 0 || (b == target 0)) && agreeOn (fun i => mask i.succ) (fun i => target i.succ) σ) := by
  unfold agreeOn
  rw [finRange_succ, List.all_cons, List.all_map]
  rfl

private theorem popcount_succ (v : Nat) (mask : Fin (v + 1) → Bool) :
    popcount (v + 1) mask =
      (if mask 0 then 1 else 0) + popcount v (fun i => mask i.succ) := by
  unfold popcount
  rw [finRange_succ, List.filter_cons]
  cases mask 0 <;> simp [filter_map_length, Nat.add_comm]

private theorem countE_false (v : Nat) : countE v (fun _ => false) = 0 := by
  unfold countE
  have hflt : (allAssign v).filter (fun _ => false) = [] := by
    induction allAssign v with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [hflt]
  rfl

/-- Exact cylinder count: `countE v (agreeOn mask target) * 2^(popcount v mask) = 2^v`. -/
theorem countE_agreeOn (v : Nat) (mask target : Fin v → Bool) :
    countE v (agreeOn mask target) * 2 ^ (popcount v mask) = 2 ^ v := by
  induction v with
  | zero =>
    unfold countE allAssign agreeOn popcount
    rfl
  | succ v ih =>
    rw [countE_succ, popcount_succ, Nat.pow_succ]
    have iht := ih (fun i => mask i.succ) (fun i => target i.succ)
    cases hm0 : mask 0 with
    | false =>
      have hc0 : countE v (fun σ => agreeOn mask target (consAssign false σ)) =
                 countE v (agreeOn (fun i => mask i.succ) (fun i => target i.succ)) :=
        countE_congr (fun σ => by rw [agreeOn_cons, hm0]; rfl)
      have hc1 : countE v (fun σ => agreeOn mask target (consAssign true σ)) =
                 countE v (agreeOn (fun i => mask i.succ) (fun i => target i.succ)) :=
        countE_congr (fun σ => by rw [agreeOn_cons, hm0]; rfl)
      rw [hc0, hc1]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.add_mul, iht, Nat.mul_two]
    | true =>
      simp only [↓reduceIte, Nat.add_comm 1 _, Nat.pow_succ]
      cases ht0 : target 0 with
      | false =>
        have hc0 : countE v (fun σ => agreeOn mask target (consAssign false σ)) =
                   countE v (agreeOn (fun i => mask i.succ) (fun i => target i.succ)) :=
          countE_congr (fun σ => by rw [agreeOn_cons, hm0, ht0]; rfl)
        have hc1 : countE v (fun σ => agreeOn mask target (consAssign true σ)) = 0 := by
          rw [countE_congr (fun σ => by rw [agreeOn_cons, hm0, ht0])]
          exact countE_false v
        rw [hc0, hc1, Nat.add_zero, ← Nat.mul_assoc, iht]
      | true =>
        have hc0 : countE v (fun σ => agreeOn mask target (consAssign false σ)) = 0 := by
          rw [countE_congr (fun σ => by rw [agreeOn_cons, hm0, ht0])]
          exact countE_false v
        have hc1 : countE v (fun σ => agreeOn mask target (consAssign true σ)) =
                   countE v (agreeOn (fun i => mask i.succ) (fun i => target i.succ)) :=
          countE_congr (fun σ => by rw [agreeOn_cons, hm0, ht0]; rfl)
        rw [hc0, hc1, Nat.zero_add, ← Nat.mul_assoc, iht]

/-- **Exact Cylinder Probability on `{0, 1}^v`:**
Fixing `k = popcount v mask` coordinates to prescribed truth values has exact probability `1 / 2^k`. -/
theorem bitCube_prob_agree (v : Nat) (mask target : Fin v → Bool) :
    (bitCube v).prob (agreeOn mask target) ≈
      Q.unitFrac (2 ^ (popcount v mask)) (Nat.pow_pos (by decide)) := by
  have hp := bitCube_prob_eq v (agreeOn mask target)
  have hc := countE_agreeOn v mask target
  have hrat : Q.mkRat (countE v (agreeOn mask target) : Int) (2 ^ v) (Nat.pow_pos (by decide)) ≈
      Q.unitFrac (2 ^ (popcount v mask)) (Nat.pow_pos (by decide)) := by
    change (countE v (agreeOn mask target) : Int) * ((2 ^ (popcount v mask) : Nat) : Int) =
           (1 : Int) * ((2 ^ v : Nat) : Int)
    rw [Int.one_mul, ← Int.natCast_mul, hc]
  exact Q.eqv_trans hp hrat

end LovaszLocalLemma
