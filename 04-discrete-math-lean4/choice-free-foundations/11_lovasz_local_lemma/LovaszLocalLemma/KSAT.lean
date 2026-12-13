-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import LovaszLocalLemma.SymmetricLLL

/-!
# Theorem 3: Universal $k$-SAT Satisfiability Theorem via LLL (ALL `k ≥ 2`, ALL `v, m : Nat`)

Constructively proves that any $k$-CNF formula on `v` Boolean variables with `m` clauses,
in which each clause has `k` distinct variables and shares a variable with at most `d` other
clauses, is SATISFIABLE whenever:
- Sharp exact threshold (`lll_ksat_satisfiable`):
  `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^k * d^d)` (equivalently `(d + 1) * ((d + 1) / d)^d ≤ 2^k`),
- Euler-$e$ threshold (`lll_ksat_satisfiable_e`):
  `2718281829 * (d + 1) ≤ 1000000000 * 2^k`,
- Classic threshold (`lll_ksat_satisfiable_quarter`, ALL `k ≥ 2`):
  `d ≤ 2^(k - 2)` (in particular `d ≤ 2^(k - 2) - 1`).

Returns an explicit computable satisfying assignment `{ σ : Fin v → Bool // ... }` with ZERO
`Classical.choice`.
-/

namespace LovaszLocalLemma

open Q Event ProbSpace

/-- Choice-free reflexivity of `==` for any `DecidableEq` type (ZERO axioms). -/
theorem beq_self_cf {α : Type _} [DecidableEq α] (a : α) : (a == a) = true :=
  decide_eq_true rfl

/-- Helper: filtering a duplicate-free list by `(a == ·) || p` increases length by `1`
when `a ∈ U` and `p a = false`. -/
theorem length_filter_or_eq {α : Type _} [DecidableEq α]
    (U : List α) (hnd : U.Nodup) (a : α) (ha : a ∈ U)
    (p : α → Bool) (hpa : p a = false) :
    (U.filter (fun x => (a == x) || p x)).length = (U.filter p).length + 1 := by
  induction U with
  | nil => cases ha
  | cons b rest ih =>
    have ⟨hbnot, hnd_rest⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      have heq_rest : rest.filter (fun x => (b == x) || p x) = rest.filter p := by
        clear ih ha hnd hpa
        induction rest with
        | nil => rfl
        | cons c cs ihc =>
          have hbc : b ≠ c := fun h => hbnot (h ▸ List.Mem.head _)
          have hbeq : (b == c) = false := beq_false_of_ne hbc
          simp only [List.filter_cons, hbeq, Bool.false_or]
          rw [ihc (fun h => hbnot (List.Mem.tail _ h)) (List.nodup_cons.mp hnd_rest).2]
      simp only [List.filter_cons, beq_self_cf, Bool.true_or, hpa, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, heq_rest]
    · have hab : (a == b) = false := beq_false_of_ne (Ne.symm hba)
      have ha_rest : a ∈ rest := by
        cases ha with
        | head => exact absurd rfl hba
        | tail _ hm => exact hm
      simp only [List.filter_cons, hab, Bool.false_or]
      cases p b <;> simp [ih hnd_rest ha_rest]

/-- Membership indicator mask for a list of coordinates in `Fin v`. -/
def listMask {v : Nat} (L : List (Fin v)) : Fin v → Bool :=
  fun x => L.any (fun y => y == x)

/-- For any duplicate-free list `L : List (Fin v)`, `popcount v (listMask L) = L.length`. -/
theorem popcount_listMask {v : Nat} (L : List (Fin v)) (hnd : L.Nodup) :
    popcount v (listMask L) = L.length := by
  induction L with
  | nil =>
    unfold popcount listMask
    have hflt : (List.finRange v).filter (fun _ => false) = [] := by
      induction List.finRange v with
      | nil => rfl
      | cons a t ih => simp [ih]
    change ((List.finRange v).filter (fun _ => false)).length = 0
    rw [hflt]
    rfl
  | cons a t ih =>
    have ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd
    have hpa : listMask t a = false := by
      unfold listMask
      cases h : t.any (fun y => y == a) with
      | false => rfl
      | true =>
        have ⟨y, hyt, hya⟩ := List.any_eq_true.mp h
        have heq : y = a := eq_of_beq hya
        exact absurd (heq ▸ hyt) hanot
    unfold popcount
    have hstep := length_filter_or_eq (List.finRange v) (List.nodup_finRange v)
      a (List.mem_finRange a) (listMask t) hpa
    have hflt_eq : (List.finRange v).filter (listMask (a :: t)) =
                   (List.finRange v).filter (fun x => (a == x) || listMask t x) := rfl
    rw [hflt_eq, hstep]
    exact congrArg (· + 1) (ih hndt)

/-! ### $k$-SAT Definitions -/

/-- A Boolean literal over `v` variables: `(var, polarity)`.
Evaluates to `true` under `σ` iff `σ var == polarity`. -/
abbrev Literal (v : Nat) := Fin v × Bool

/-- A disjunctive clause: list of literals. -/
abbrev Clause (v : Nat) := List (Literal v)

/-- Evaluate a single literal under assignment `σ`. -/
def evalLit {v : Nat} (σ : Fin v → Bool) (lit : Literal v) : Bool :=
  σ lit.1 == lit.2

/-- Evaluate a clause (disjunction of literals) under `σ`. -/
def evalClause {v : Nat} (σ : Fin v → Bool) (c : Clause v) : Bool :=
  c.any (evalLit σ)

/-- Variable list appearing in clause `c`. -/
def clauseVars {v : Nat} (c : Clause v) : List (Fin v) :=
  c.map Prod.fst

/-- Variable support mask of clause `c`. -/
def clauseMask {v : Nat} (c : Clause v) : Fin v → Bool :=
  listMask (clauseVars c)

/-- The unique falsifying target assignment on the variables of clause `c`:
maps each `(x, pol) ∈ c` to `!pol`. -/
def clauseBadTarget {v : Nat} (c : Clause v) : Fin v → Bool :=
  fun x => match c.find? (fun l => l.1 == x) with
    | some (_, pol) => !pol
    | none => false

/-- Two clauses share at least one variable. -/
def sharesVar {v : Nat} (c1 c2 : Clause v) : Bool :=
  (clauseVars c1).any (fun x => (clauseVars c2).any (fun y => x == y))

/-- Clause dependency adjacency for a CNF formula `φ : Fin m → Clause v`. -/
def ksatAdj {v m : Nat} (φ : Fin m → Clause v) (i j : Fin m) : Bool :=
  (i != j) && sharesVar (φ i) (φ j)

private theorem find?_eq_some_of_mem_nodup {v : Nat} {c : Clause v}
    (hnd : (clauseVars c).Nodup) {x : Fin v} {pol : Bool} (hmem : (x, pol) ∈ c) :
    c.find? (fun l => l.1 == x) = some (x, pol) := by
  induction c with
  | nil => cases hmem
  | cons l rest ih =>
    have ⟨hlnot, hnd_rest⟩ := List.nodup_cons.mp hnd
    cases hmem with
    | head =>
      simp only [List.find?, beq_self_cf]
    | tail _ hrest =>
      have hne : l.1 ≠ x := by
        intro heq
        apply hlnot
        rw [heq]
        exact List.mem_map_of_mem (f := Prod.fst) hrest
      have hbeq : (l.1 == x) = false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih hnd_rest hrest

private theorem mem_of_find?_some {v : Nat} {c : Clause v} {x : Fin v} {l : Literal v}
    (h : c.find? (fun p => p.1 == x) = some l) : l ∈ c ∧ l.1 = x := by
  induction c with
  | nil => simp [List.find?] at h
  | cons a rest ih =>
    simp only [List.find?] at h
    cases ha : (a.1 == x) with
    | true =>
      rw [ha] at h
      injection h with hEq
      subst hEq
      exact ⟨List.Mem.head _, eq_of_beq ha⟩
    | false =>
      rw [ha] at h
      have ⟨hm, hx⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hx⟩

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (by decide)
  · exact absurd (h.mp rfl) (by decide)
  · rfl

/-- A clause with no repeated variables is falsified by `σ` iff `σ` agrees with
`clauseBadTarget c` on `clauseMask c`. -/
theorem not_evalClause_eq_agreeOn {v : Nat} (c : Clause v) (hnd : (clauseVars c).Nodup)
    (σ : Fin v → Bool) :
    (!evalClause σ c) = agreeOn (clauseMask c) (clauseBadTarget c) σ := by
  apply bool_eq_of_true_iff
  constructor
  · intro hnot
    unfold agreeOn
    rw [List.all_eq_true]
    intro x _
    cases hm : clauseMask c x with
    | false => rfl
    | true =>
      have ⟨y, hy, hyx⟩ := List.any_eq_true.mp hm
      have hy_eq : y = x := eq_of_beq hyx
      subst hy_eq
      have ⟨l, hlc, hl1⟩ := List.mem_map.mp hy
      cases l with
      | mk lx lpol =>
        simp only at hl1
        subst hl1
        have hfind := find?_eq_some_of_mem_nodup hnd hlc
        have hbad : clauseBadTarget c lx = !lpol := by
          unfold clauseBadTarget; rw [hfind]
        have hev_false : evalClause σ c = false := by
          cases h : evalClause σ c
          · rfl
          · rw [h] at hnot; cases hnot
        have hlit_false : evalLit σ (lx, lpol) = false := by
          cases hl : evalLit σ (lx, lpol)
          · rfl
          · have : evalClause σ c = true := List.any_eq_true.mpr ⟨(lx, lpol), hlc, hl⟩
            rw [this] at hev_false; cases hev_false
        have hsig : σ lx = !lpol := by
          unfold evalLit at hlit_false
          cases hσ : σ lx <;> cases hpl : lpol <;> rw [hσ, hpl] at hlit_false <;> first | rfl | cases hlit_false
        rw [hbad, hsig]
        cases lpol <;> rfl
  · intro hagree
    unfold agreeOn at hagree
    have hall := List.all_eq_true.mp hagree
    have hev_false : evalClause σ c = false := by
      cases hev : evalClause σ c
      · rfl
      · have ⟨l, hlc, hlit⟩ := List.any_eq_true.mp hev
        cases l with
        | mk lx lpol =>
          have hmem_var : lx ∈ clauseVars c := List.mem_map_of_mem (f := Prod.fst) hlc
          have hm : clauseMask c lx = true :=
            List.any_eq_true.mpr ⟨lx, hmem_var, beq_self_cf lx⟩
          have hx := hall lx (List.mem_finRange lx)
          rw [hm] at hx
          have hfind := find?_eq_some_of_mem_nodup hnd hlc
          have hbad : clauseBadTarget c lx = !lpol := by
            unfold clauseBadTarget; rw [hfind]
          rw [hbad] at hx
          unfold evalLit at hlit
          cases hσ : σ lx <;> cases hpl : lpol <;> rw [hσ, hpl] at hlit hx <;> cases hlit <;> cases hx
    rw [hev_false]
    rfl

/-- Exact falsification probability of a `k`-clause with distinct variables: `1 / 2^k`. -/
theorem bitCube_prob_clause_falsified {v k : Nat} (c : Clause v)
    (hnd : (clauseVars c).Nodup) (hlen : c.length = k) :
    (bitCube v).prob (fun σ => !evalClause σ c) ≈ Q.unitFrac (2 ^ k) (Nat.pow_pos (by decide)) := by
  have hcongr : (bitCube v).prob (fun σ => !evalClause σ c) =
                (bitCube v).prob (agreeOn (clauseMask c) (clauseBadTarget c)) :=
    (bitCube v).prob_congr (fun σ _ => not_evalClause_eq_agreeOn c hnd σ)
  rw [hcongr]
  have hp := bitCube_prob_agree v (clauseMask c) (clauseBadTarget c)
  have hpop : popcount v (clauseMask c) = k := by
    unfold clauseMask
    rw [popcount_listMask (clauseVars c) hnd, clauseVars, List.length_map, hlen]
  rw [hpop] at hp
  exact hp

/-- Clause falsification depends only on `clauseMask c`. -/
theorem dependsOnlyOn_clause_falsified {v : Nat} (c : Clause v) :
    DependsOnlyOn (fun σ => !evalClause σ c) (clauseMask c) := by
  intro σ τ hst
  suffices h : evalClause σ c = evalClause τ c by dsimp only; rw [h]
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have hl : evalLit σ l = evalLit τ l := by
      unfold evalLit
      have hmx : clauseMask (l :: rest) l.1 = true := by
        unfold clauseMask listMask clauseVars
        rw [List.map_cons, List.any_cons, beq_self_cf, Bool.true_or]
      rw [hst l.1 hmx]
    have hrest : evalClause σ rest = evalClause τ rest := by
      apply ih
      intro x hx
      apply hst x
      unfold clauseMask listMask clauseVars at hx ⊢
      rw [List.map_cons, List.any_cons, hx, Bool.or_true]
    unfold evalClause at hrest ⊢
    simp only [List.any_cons]
    rw [hl, hrest]

/-- **THEOREM 3A — Universal Sharp $k$-SAT Satisfiability Theorem (Constructive Witness, ALL `k ≥ 1`, ALL `v, m : Nat`):**
For ANY $k$-CNF formula `φ : Fin m → Clause v` where every clause has `k` distinct variables
and shares a variable with at most `d` other clauses, if
  `d = 0 ∨ (0 < d ∧ (d + 1)^(d + 1) ≤ 2^k * d^d)`
(equivalently `(d + 1) * ((d + 1) / d)^d ≤ 2^k`),
then `φ` has an explicit computable satisfying assignment `σ : Fin v → Bool`. -/
def lll_ksat_satisfiable_witness {v m k d : Nat}
    (φ : Fin m → Clause v)
    (hk : 1 ≤ k)
    (hnodup : ∀ i : Fin m, (clauseVars (φ i)).Nodup)
    (hwidth : ∀ i : Fin m, (φ i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (ksatAdj φ) i).length ≤ d)
    (hcond : d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ k * d ^ d)) :
    { σ : Fin v → Bool // ∀ i : Fin m, evalClause σ (φ i) = true } :=
  let bad : Fin m → Event (Fin v → Bool) := fun i σ => !evalClause σ (φ i)
  have hindep : (bitCube v).MutuallyIndep bad (ksatAdj φ) := by
    refine bitCube_mutuallyIndep bad (fun i => clauseMask (φ i)) (ksatAdj φ)
      (fun i => dependsOnlyOn_clause_falsified (φ i)) ?_
    intro i j hne hadj x hix
    have hns : sharesVar (φ i) (φ j) = false := by
      unfold ksatAdj at hadj
      have hne_b : (i != j) = true := bne_iff_ne.mpr (Ne.symm hne)
      rw [hne_b, Bool.true_and] at hadj
      exact hadj
    cases hjx : clauseMask (φ j) x with
    | false => rfl
    | true =>
      have ⟨xi, hxi, hxi_eq⟩ := List.any_eq_true.mp hix
      have ⟨xj, hxj, hxj_eq⟩ := List.any_eq_true.mp hjx
      have hx1 : xi = x := eq_of_beq hxi_eq
      have hx2 : xj = x := eq_of_beq hxj_eq
      rw [hx1] at hxi; rw [hx2] at hxj
      have hsh : sharesVar (φ i) (φ j) = true :=
        List.any_eq_true.mpr ⟨x, hxi, List.any_eq_true.mpr ⟨x, hxj, beq_self_cf x⟩⟩
      rw [hsh] at hns
      cases hns
  have hM : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hprob : ∀ i : Fin m, (bitCube v).prob (bad i) ≤ Q.unitFrac (2 ^ k) hM :=
    fun i => Q.le_of_eqv (bitCube_prob_clause_falsified (φ i) (hnodup i) (hwidth i))
  have h2k : 2 ≤ 2 ^ k := by
    cases k with
    | zero => omega
    | succ r =>
      have hp : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  have hcond' : (d = 0 ∧ 2 ≤ 2 ^ k) ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ k * d ^ d) := by
    rcases hcond with hd0 | ⟨hd, hnat⟩
    · exact Or.inl ⟨hd0, h2k⟩
    · exact Or.inr ⟨hd, hnat⟩
  let ⟨σ, _, hav⟩ := symmetric_lll_inv_nat_witness (bitCube v) bad (ksatAdj φ) hM
    hindep hprob hdeg hcond'
  ⟨σ, fun i => by
    have hi := hav i
    cases hev : evalClause σ (φ i)
    · have h1 : (!evalClause σ (φ i)) = false := hi
      rw [hev] at h1; cases h1
    · rfl⟩

/-- Propositional form of Theorem 3A (`lll_ksat_satisfiable`). -/
theorem lll_ksat_satisfiable {v m k d : Nat}
    (φ : Fin m → Clause v)
    (hk : 1 ≤ k)
    (hnodup : ∀ i : Fin m, (clauseVars (φ i)).Nodup)
    (hwidth : ∀ i : Fin m, (φ i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (ksatAdj φ) i).length ≤ d)
    (hcond : d = 0 ∨ (0 < d ∧ (d + 1) ^ (d + 1) ≤ 2 ^ k * d ^ d)) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, evalClause σ (φ i) = true :=
  let ⟨σ, hsat⟩ := lll_ksat_satisfiable_witness φ hk hnodup hwidth hdeg hcond
  ⟨σ, hsat⟩

/-- **THEOREM 3B — Universal Euler-$e$ $k$-SAT Theorem (`lll_ksat_satisfiable_e`, ALL `k ≥ 1`):**
If `2718281829 * (d + 1) ≤ 1000000000 * 2^k`, then `φ` is satisfiable. -/
theorem lll_ksat_satisfiable_e {v m k d : Nat}
    (φ : Fin m → Clause v)
    (hk : 1 ≤ k)
    (hnodup : ∀ i : Fin m, (clauseVars (φ i)).Nodup)
    (hwidth : ∀ i : Fin m, (φ i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (ksatAdj φ) i).length ≤ d)
    (he : 2718281829 * (d + 1) ≤ 1000000000 * 2 ^ k) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, evalClause σ (φ i) = true := by
  apply lll_ksat_satisfiable φ hk hnodup hwidth hdeg
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd, ?_⟩
    have hbd := Q.nat_lll_e_bound d hd
    have hmul1 : 1000000000 * (d + 1) ^ (d + 1) ≤ 2718281829 * (d + 1) * d ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm ((d + 1) ^ d) (d + 1)]
      have h1 : (d + 1) * (1000000000 * (d + 1) ^ d) ≤ (d + 1) * (2718281829 * d ^ d) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hbd)
      calc
        1000000000 * ((d + 1) * (d + 1) ^ d)
          = (d + 1) * (1000000000 * (d + 1) ^ d) := by ac_rfl
        _ ≤ (d + 1) * (2718281829 * d ^ d) := h1
        _ = 2718281829 * (d + 1) * d ^ d := by ac_rfl
    have hmul2 : 2718281829 * (d + 1) * d ^ d ≤ 1000000000 * (2 ^ k * d ^ d) := by
      calc
        2718281829 * (d + 1) * d ^ d
          ≤ (1000000000 * 2 ^ k) * d ^ d := Nat.mul_le_mul_right _ he
        _ = 1000000000 * (2 ^ k * d ^ d) := by ac_rfl
    have htot := Nat.le_trans hmul1 hmul2
    exact Nat.le_of_mul_le_mul_left htot (by decide)

/-- **THEOREM 3C — Universal Classic $2^{k-2}$ $k$-SAT Theorem (`lll_ksat_satisfiable_quarter`, ALL `k ≥ 2`):**
For ALL `k ≥ 2`, if each `k`-clause shares a variable with at most `d ≤ 2^(k - 2)` other
clauses (in particular `d ≤ 2^(k - 2) - 1`), then `φ` is SATISFIABLE. -/
theorem lll_ksat_satisfiable_quarter {v m k d : Nat}
    (φ : Fin m → Clause v)
    (hk : 2 ≤ k)
    (hnodup : ∀ i : Fin m, (clauseVars (φ i)).Nodup)
    (hwidth : ∀ i : Fin m, (φ i).length = k)
    (hdeg : ∀ i : Fin m, (neighbors (ksatAdj φ) i).length ≤ d)
    (hd_le : d ≤ 2 ^ (k - 2)) :
    ∃ σ : Fin v → Bool, ∀ i : Fin m, evalClause σ (φ i) = true := by
  apply lll_ksat_satisfiable φ (by omega) hnodup hwidth hdeg
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · right
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd, ?_⟩
    have h4d : 4 * d ≤ 2 ^ k := by
      have hk_eq : k = (k - 2) + 2 := by omega
      have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
        conv => lhs; rw [hk_eq]
        rw [Nat.pow_add]
        have h22 : 2 ^ 2 = 4 := rfl
        rw [h22, Nat.mul_comm]
      rw [hpow]
      exact Nat.mul_le_mul_left 4 hd_le
    exact Nat.le_trans (Q.nat_lll_quarter_bound d hd) (Nat.mul_le_mul_right (d ^ d) h4d)

end LovaszLocalLemma
