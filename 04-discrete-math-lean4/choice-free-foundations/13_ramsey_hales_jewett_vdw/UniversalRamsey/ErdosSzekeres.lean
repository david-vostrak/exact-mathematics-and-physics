-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.ErdosSzekeres
  Pillar 3: Choice-free Init-only proofs of the 1935 Erdos-Szekeres Theorems:
    - Theorem 3A (`erdos_szekeres_monotone_all_rs`): Monotone Subsequence Theorem
      with exact bound (r - 1) * (s - 1) + 1 via constructive Seidenberg DP + Fin pigeonhole
    - Theorem 3B (`erdos_szekeres_cup_cap_all_ab`): Cup-Cap Theorem over Z^2
      with exact sharp bound binom (a + b - 4) (a - 2) + 1 via constructive peeling
    - Theorem 3C (`erdos_szekeres_happy_ending_all_m`): Happy Ending Convex m-Gon Theorem
      over Z^2 with exact sharp bound binom (2*m - 4) (m - 2) + 1, including exact-integer
      slope transitivity and strict convex-hull separation (no vertex in convex hull of others).
-/
import UniversalRamsey.Combinatorics

namespace UniversalRamsey

/-! ## Part 3A: Universal Erdos-Szekeres Monotone Subsequence Theorem -/

/-- Strictly increasing index list on which `seq` is non-decreasing. -/
def IsNonDecSubseq (seq : Nat → Int) (I : List Nat) : Prop :=
  List.Pairwise (· < ·) I ∧ List.Pairwise (fun i j => seq i ≤ seq j) I

/-- Strictly increasing index list on which `seq` is strictly decreasing. -/
def IsStrictDecSubseq (seq : Nat → Int) (I : List Nat) : Prop :=
  List.Pairwise (· < ·) I ∧ List.Pairwise (fun i j => seq j < seq i) I

/-- Helper: scanning predecessors `0 .. k-1` to pick the longest `rel`-chain ending at `i`. -/
def bestPred (seq : Nat → Int) (rel : Int → Int → Bool) (i : Nat)
    (prev : (j : Nat) → j < i → List Nat) : (k : Nat) → k ≤ i → List Nat
  | 0, _ => [i]
  | k + 1, hk =>
      let best := bestPred seq rel i prev k (Nat.le_of_succ_le hk)
      if rel (seq k) (seq i) = true then
        let cand := prev k hk ++ [i]
        if best.length < cand.length then cand else best
      else
        best

/-- Constructive DP computing a longest `rel`-monotone chain of indices ending at `i`. -/
def bestChain (seq : Nat → Int) (rel : Int → Int → Bool) (i : Nat) : List Nat :=
  bestPred seq rel i (fun j _ => bestChain seq rel j) i (Nat.le_refl i)
termination_by i

/-- Combined invariant for a `rel`-chain ending at index `i`. -/
def ChainEndingAt (seq : Nat → Int) (rel : Int → Int → Bool) (i : Nat) (L : List Nat) : Prop :=
  1 ≤ L.length ∧
  (∀ x ∈ L, x ≤ i) ∧
  List.Pairwise (· < ·) L ∧
  List.Pairwise (fun a b => rel (seq a) (seq b) = true) L ∧
  (∀ x ∈ L, x < i → rel (seq x) (seq i) = true)

theorem chainEndingAt_singleton (seq : Nat → Int) (rel : Int → Int → Bool) (i : Nat) :
    ChainEndingAt seq rel i [i] := by
  refine ⟨Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
  · intro x hx; rcases List.mem_singleton.mp hx with rfl; exact Nat.le_refl x
  · exact List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil
  · exact List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil
  · intro x hx hlt; rcases List.mem_singleton.mp hx with rfl; exact absurd hlt (Nat.lt_irrefl _)

theorem pairwise_append_singleton {α : Type u} {R : α → α → Prop} {L : List α} {x : α}
    (hL : List.Pairwise R L) (hx : ∀ y ∈ L, R y x) :
    List.Pairwise R (L ++ [x]) := by
  induction L with
  | nil => exact List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil
  | cons a as ih =>
      rcases List.pairwise_cons.mp hL with ⟨ha, has⟩
      refine List.pairwise_cons.mpr ⟨?_, ih has (fun y hy => hx y (List.mem_cons_of_mem a hy))⟩
      intro y hy
      rcases List.mem_append.mp hy with hyas | hyx
      · exact ha y hyas
      · simp only [List.mem_singleton] at hyx
        subst hyx
        exact hx a List.mem_cons_self

theorem chainEndingAt_extend {seq : Nat → Int} {rel : Int → Int → Bool}
    (htrans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true)
    {j i : Nat} (hji : j < i) {L : List Nat}
    (hL : ChainEndingAt seq rel j L) (hrel : rel (seq j) (seq i) = true) :
    ChainEndingAt seq rel i (L ++ [i]) := by
  rcases hL with ⟨hlen, hle, hlt, hpw, hlast⟩
  have hall_lt : ∀ x ∈ L, x < i := fun x hx => Nat.lt_of_le_of_lt (hle x hx) hji
  have hall_rel : ∀ x ∈ L, rel (seq x) (seq i) = true := by
    intro x hx
    have hxj : x ≤ j := hle x hx
    cases Nat.lt_or_eq_of_le hxj with
    | inl hltj => exact htrans (seq x) (seq j) (seq i) (hlast x hx hltj) hrel
    | inr heq => subst heq; exact hrel
  refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hxL | hxi
    · exact Nat.le_of_lt (hall_lt x hxL)
    · rcases List.mem_singleton.mp hxi with rfl; exact Nat.le_refl x
  · exact pairwise_append_singleton hlt hall_lt
  · exact pairwise_append_singleton hpw hall_rel
  · intro x hx hxlt
    rcases List.mem_append.mp hx with hxL | hxi
    · exact hall_rel x hxL
    · rcases List.mem_singleton.mp hxi with rfl; exact absurd hxlt (Nat.lt_irrefl _)

theorem bestPred_inv {seq : Nat → Int} {rel : Int → Int → Bool}
    (htrans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true)
    (i : Nat) (prev : (j : Nat) → j < i → List Nat)
    (hprev : ∀ j (hj : j < i), ChainEndingAt seq rel j (prev j hj)) :
    ∀ (k : Nat) (hk : k ≤ i), ChainEndingAt seq rel i (bestPred seq rel i prev k hk)
  | 0, _ => chainEndingAt_singleton seq rel i
  | k + 1, hk => by
      simp only [bestPred]
      have ih := bestPred_inv htrans i prev hprev k (Nat.le_of_succ_le hk)
      split
      · rename_i hrel
        split
        · exact chainEndingAt_extend htrans hk (hprev k hk) hrel
        · exact ih
      · exact ih

theorem bestPred_ge {seq : Nat → Int} {rel : Int → Int → Bool}
    (i : Nat) (prev : (j : Nat) → j < i → List Nat) :
    ∀ (k : Nat) (hk : k ≤ i) (j : Nat) (hjk : j < k),
      rel (seq j) (seq i) = true →
      (prev j (Nat.lt_of_lt_of_le hjk hk)).length + 1 ≤ (bestPred seq rel i prev k hk).length
  | 0, _, _, hjk, _ => absurd hjk (Nat.not_lt_zero _)
  | k + 1, hk, j, hjk, hrel => by
      simp only [bestPred]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with
      | inl hlt =>
          have ih := bestPred_ge i prev k (Nat.le_of_succ_le hk) j hlt hrel
          split
          · split
            · rename_i hcmp
              exact Nat.le_trans ih (Nat.le_of_lt hcmp)
            · exact ih
          · exact ih
      | inr heq =>
          subst heq
          simp only [hrel, ite_true]
          split
          · simp only [List.length_append, List.length_singleton]; exact Nat.le_refl _
          · rename_i hncmp
            simp only [List.length_append, List.length_singleton] at hncmp
            omega

theorem bestChain_inv {seq : Nat → Int} {rel : Int → Int → Bool}
    (htrans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true) :
    ∀ i : Nat, ChainEndingAt seq rel i (bestChain seq rel i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      unfold bestChain
      exact bestPred_inv htrans i (fun j _ => bestChain seq rel j) (fun j hj => ih j hj) i (Nat.le_refl i)

theorem bestChain_step {seq : Nat → Int} {rel : Int → Int → Bool}
    {j i : Nat} (hji : j < i) (hrel : rel (seq j) (seq i) = true) :
    (bestChain seq rel j).length + 1 ≤ (bestChain seq rel i).length := by
  conv => rhs; unfold bestChain
  exact bestPred_ge i (fun t _ => bestChain seq rel t) i (Nat.le_refl i) j hji hrel

private theorem pairwise_take_es {α : Type u} {R : α → α → Prop} :
    ∀ (k : Nat) {L : List α}, List.Pairwise R L → List.Pairwise R (L.take k)
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | k + 1, _ :: _, List.Pairwise.cons hx hxs =>
      List.Pairwise.cons (fun y hy => hx y (List.mem_of_mem_take hy)) (pairwise_take_es k hxs)

/-- **THEOREM 3A — Universal Erdos-Szekeres Monotone Subsequence Theorem
    (`erdos_szekeres_monotone_all_rs`):**
    For all `r >= 1`, `s >= 1`, and `n >= (r - 1) * (s - 1) + 1`, every sequence
    `seq : Nat -> Int` has a strictly increasing index list `I` inside `{0, ..., n - 1}`
    that is either non-decreasing of length `r` or strictly decreasing of length `s`. -/
theorem erdos_szekeres_monotone_all_rs (r s n : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : (r - 1) * (s - 1) + 1 ≤ n) (seq : Nat → Int) :
    (∃ I : List Nat, (∀ x ∈ I, x < n) ∧ I.length = r ∧ IsNonDecSubseq seq I) ∨
    (∃ J : List Nat, (∀ x ∈ J, x < n) ∧ J.length = s ∧ IsStrictDecSubseq seq J) := by
  let relInc : Int → Int → Bool := fun a b => decide (a ≤ b)
  let relDec : Int → Int → Bool := fun a b => decide (b < a)
  have htransInc : ∀ a b c, relInc a b = true → relInc b c = true → relInc a c = true := by
    intro a b c h1 h2
    have h1' : a ≤ b := of_decide_eq_true h1
    have h2' : b ≤ c := of_decide_eq_true h2
    exact decide_eq_true (Int.le_trans h1' h2')
  have htransDec : ∀ a b c, relDec a b = true → relDec b c = true → relDec a c = true := by
    intro a b c h1 h2
    have h1' : b < a := of_decide_eq_true h1
    have h2' : c < b := of_decide_eq_true h2
    exact decide_eq_true (Int.lt_trans h2' h1')
  let inc : Nat → List Nat := bestChain seq relInc
  let dec : Nat → List Nat := bestChain seq relDec
  let pred : Fin n → Bool := fun i => decide (r ≤ (inc i.val).length) || decide (s ≤ (dec i.val).length)
  cases fin_dec_exists pred with
  | inl hhit =>
      rcases hhit with ⟨i, hi⟩
      dsimp only [pred] at hi
      cases h1 : decide (r ≤ (inc i.val).length) with
      | true =>
          have hrlen : r ≤ (inc i.val).length := of_decide_eq_true h1
          rcases bestChain_inv htransInc i.val with ⟨_, hle, hlt, hpw, _⟩
          left
          refine ⟨(inc i.val).take r, ?_, by rw [List.length_take]; omega, ?_, ?_⟩
          · intro x hx
            have hxi : x ≤ i.val := hle x (List.mem_of_mem_take hx)
            exact Nat.lt_of_le_of_lt hxi i.isLt
          · exact pairwise_take_es r hlt
          · have hpwt := pairwise_take_es r hpw
            exact List.Pairwise.imp (fun {a b} hab => of_decide_eq_true hab) hpwt
      | false =>
          rw [h1, Bool.false_or] at hi
          have hslen : s ≤ (dec i.val).length := of_decide_eq_true hi
          rcases bestChain_inv htransDec i.val with ⟨_, hle, hlt, hpw, _⟩
          right
          refine ⟨(dec i.val).take s, ?_, by rw [List.length_take]; omega, ?_, ?_⟩
          · intro x hx
            have hxi : x ≤ i.val := hle x (List.mem_of_mem_take hx)
            exact Nat.lt_of_le_of_lt hxi i.isLt
          · exact pairwise_take_es s hlt
          · have hpwt := pairwise_take_es s hpw
            exact List.Pairwise.imp (fun {a b} hab => of_decide_eq_true hab) hpwt
  | inr hmiss =>
      have hbounds : ∀ i : Fin n,
          (inc i.val).length - 1 < r - 1 ∧ (dec i.val).length - 1 < s - 1 := by
        intro i
        have hfi : pred i = false := hmiss i
        dsimp only [pred] at hfi
        have hnot1 : decide (r ≤ (inc i.val).length) = false := by
          cases h : decide (r ≤ (inc i.val).length) <;> simp_all
        have hnot2 : decide (s ≤ (dec i.val).length) = false := by
          cases h : decide (s ≤ (dec i.val).length) <;> simp_all
        have hlt1 : ¬(r ≤ (inc i.val).length) := of_decide_eq_false hnot1
        have hlt2 : ¬(s ≤ (dec i.val).length) := of_decide_eq_false hnot2
        have hpos1 : 1 ≤ (inc i.val).length := (bestChain_inv htransInc i.val).1
        have hpos2 : 1 ≤ (dec i.val).length := (bestChain_inv htransDec i.val).1
        exact ⟨by omega, by omega⟩
      let pack : Fin n → Fin ((r - 1) * (s - 1)) := fun i =>
        ⟨((inc i.val).length - 1) + (r - 1) * ((dec i.val).length - 1),
          mul_add_lt_mul (hbounds i).1 (hbounds i).2⟩
      rcases fin_pigeonhole_of_lt (by omega : (r - 1) * (s - 1) < n) pack with ⟨a, b, hab, hpack⟩
      have hval : (pack a).val = (pack b).val := congrArg Fin.val hpack
      dsimp only [pack] at hval
      have hpair := mul_add_inj (hbounds a).1 (hbounds b).1 hval
      have hposIncA : 1 ≤ (inc a.val).length := (bestChain_inv htransInc a.val).1
      have hposIncB : 1 ≤ (inc b.val).length := (bestChain_inv htransInc b.val).1
      have hposDecA : 1 ≤ (dec a.val).length := (bestChain_inv htransDec a.val).1
      have hposDecB : 1 ≤ (dec b.val).length := (bestChain_inv htransDec b.val).1
      by_cases hle : seq a.val ≤ seq b.val
      · have hstep := bestChain_step (seq := seq) (rel := relInc) hab (decide_eq_true hle)
        dsimp only [inc] at hpair hposIncA hposIncB
        exfalso; omega
      · have hgt : seq b.val < seq a.val := by omega
        have hstep := bestChain_step (seq := seq) (rel := relDec) hab (decide_eq_true hgt)
        dsimp only [dec] at hpair hposDecA hposDecB
        exfalso; omega

/-! ## Part 3B: Universal Erdos-Szekeres Cup-Cap Theorem over Z^2 -/

/-- Exact integer planar point in `Z^2`. -/
abbrev Pt := Int × Int

/-- Twice the signed area (orientation determinant) of the triple `(p, q, r)` in `Z^2`.
    For `p.1 < q.1 < r.1`:
      `orient p q r > 0` iff `slope(p, q) < slope(q, r)` (left turn / cup)
      `orient p q r < 0` iff `slope(p, q) > slope(q, r)` (right turn / cap)
      `orient p q r != 0` iff `p, q, r` are non-collinear (general position). -/
def orient (p q r : Pt) : Int :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Strictly increasing in x-coordinate. -/
def StrictX (L : List Pt) : Prop :=
  List.Pairwise (fun p q => p.1 < q.1) L

/-- General position: no three points with strictly increasing x-coordinates are collinear. -/
def GeneralPos (P : List Pt) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.1 < q.1 → q.1 < r.1 → orient p q r ≠ 0

/-- Every consecutive triple turns strictly left (increasing slopes). -/
def ConsecCup : List Pt → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | p :: q :: r :: rest => orient p q r > 0 ∧ ConsecCup (q :: r :: rest)

/-- Every consecutive triple turns strictly right (decreasing slopes). -/
def ConsecCap : List Pt → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | p :: q :: r :: rest => orient p q r < 0 ∧ ConsecCap (q :: r :: rest)

def IsCup (L : List Pt) : Prop := StrictX L ∧ ConsecCup L
def IsCap (L : List Pt) : Prop := StrictX L ∧ ConsecCap L

/-- In a `StrictX` list, the x-coordinate uniquely identifies a point. -/
theorem eq_of_mem_strictX_fst_eq {P : List Pt} (hP : StrictX P) {p q : Pt}
    (hp : p ∈ P) (hq : q ∈ P) (hxeq : p.1 = q.1) : p = q := by
  induction P with
  | nil => cases hp
  | cons a as ih =>
      rcases List.pairwise_cons.mp hP with ⟨ha, has⟩
      rcases List.mem_cons.mp hp with rfl | hpa
      · rcases List.mem_cons.mp hq with rfl | hqa
        · rfl
        · have hlt := ha q hqa; omega
      · rcases List.mem_cons.mp hq with rfl | hqa
        · have hlt := ha p hpa; omega
        · exact ih has hpa hqa

/-- Any list of length `>= 2` decomposes as `pre ++ [r, p]`. -/
theorem list_split_last_two {α : Type u} : ∀ (L : List α), 2 ≤ L.length →
    ∃ pre : List α, ∃ r p : α, L = pre ++ [r, p]
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [r, p], _ => ⟨[], r, p, rfl⟩
  | a :: b :: c :: rest, _ => by
      rcases list_split_last_two (b :: c :: rest) (by simp) with ⟨pre, r, p, heq⟩
      refine ⟨a :: pre, r, p, ?_⟩
      simp only [List.cons_append, heq]

/-- Appending `q` to a cup `pre ++ [r, p]` with `p.1 < q.1` and `orient r p q > 0` yields a cup. -/
theorem consecCup_append_singleton : ∀ (pre : List Pt) (r p q : Pt),
    ConsecCup (pre ++ [r, p]) → orient r p q > 0 →
    ConsecCup ((pre ++ [r, p]) ++ [q])
  | [], _, _, _, _, hor => ⟨hor, trivial⟩
  | [a], r, p, q, hcc, hor => by
      simp only [List.cons_append, List.nil_append] at hcc ⊢
      exact ⟨hcc.1, hor, trivial⟩
  | a :: b :: rest, r, p, q, hcc, hor => by
      cases rest with
      | nil =>
          simp only [List.cons_append, List.nil_append] at hcc ⊢
          exact ⟨hcc.1, hcc.2.1, hor, trivial⟩
      | cons c cs =>
          simp only [List.cons_append] at hcc ⊢
          exact ⟨hcc.1, consecCup_append_singleton (b :: c :: cs) r p q hcc.2 hor⟩

theorem isCup_append_singleton {pre : List Pt} {r p q : Pt}
    (hcup : IsCup (pre ++ [r, p])) (hpq : p.1 < q.1) (hor : orient r p q > 0) :
    IsCup ((pre ++ [r, p]) ++ [q]) := by
  refine ⟨?_, consecCup_append_singleton pre r p q hcup.2 hor⟩
  refine pairwise_append_singleton hcup.1 ?_
  intro x hx
  have hxp : x.1 ≤ p.1 := by
    have hpw := hcup.1
    rcases List.mem_append.mp hx with hxpre | hxrp
    · have hpair_all : ∀ u ∈ pre, ∀ v ∈ ([r, p] : List Pt), u.1 < v.1 := by
        have hsplit := List.pairwise_append.mp hpw
        exact hsplit.2.2
      exact Int.le_of_lt (hpair_all x hxpre p (List.mem_cons_of_mem r List.mem_cons_self))
    · rcases List.mem_cons.mp hxrp with rfl | hxp'
      · have hrp := (List.pairwise_append.mp hpw).2.1
        exact Int.le_of_lt ((List.pairwise_cons.mp hrp).1 p List.mem_cons_self)
      · rcases List.mem_singleton.mp hxp' with rfl
        exact Int.le_refl x.1
  exact Int.lt_of_le_of_lt hxp hpq

/-- Prepending `r` to a cap `p :: q :: rest` with `r.1 < p.1` and `orient r p q < 0` yields a cap. -/
theorem isCap_cons {r p q : Pt} {rest : List Pt}
    (hcap : IsCap (p :: q :: rest)) (hrp : r.1 < p.1) (hor : orient r p q < 0) :
    IsCap (r :: p :: q :: rest) := by
  refine ⟨?_, hor, hcap.2⟩
  refine List.pairwise_cons.mpr ⟨?_, hcap.1⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hrp
  · have hpy := (List.pairwise_cons.mp hcap.1).1 y hy'
    exact Int.lt_trans hrp hpy

/-- Filtering out a point that currently satisfies `!isRem x.1` strictly reduces filter length. -/
theorem length_filter_remove_point {P : List Pt} (isRem : Int → Bool) {p : Pt}
    (hpP : p ∈ P) (hpNotRem : isRem p.1 = false) :
    (P.filter (fun x => !(isRem x.1 || decide (x.1 = p.1)))).length <
    (P.filter (fun x => !isRem x.1)).length := by
  induction P with
  | nil => cases hpP
  | cons a as ih =>
      rcases List.mem_cons.mp hpP with rfl | hpas
      · simp only [List.filter, hpNotRem, Bool.false_or, decide_true, Bool.not_true, Bool.not_false,
          List.length_cons]
        have hsub : ∀ L : List Pt,
            (L.filter (fun x => !(isRem x.1 || decide (x.1 = p.1)))).length ≤
            (L.filter (fun x => !isRem x.1)).length := by
          intro L
          induction L with
          | nil => exact Nat.le_refl 0
          | cons b bs ihb =>
              cases hr : isRem b.1 <;> cases hd : decide (b.1 = p.1) <;>
                simp only [List.filter, hr, hd, Bool.or_true,
                  Bool.or_false, Bool.not_true, Bool.not_false, List.length_cons] <;> omega
        have := hsub as
        omega
      · have ih' := ih hpas
        cases hr : isRem a.1 <;> cases hd : decide (a.1 = p.1) <;>
          simp only [List.filter, hr, hd, Bool.or_true,
            Bool.or_false, Bool.not_true, Bool.not_false, List.length_cons] <;> omega

/-- Constructive peeling step for the Erdos-Szekeres Cup-Cap induction. -/
private theorem cup_cap_peel (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (P : List Pt) (hX : StrictX P) (hGP : GeneralPos P)
    (A B : Nat) (hPlen : A + B + 1 ≤ P.length)
    (ihLeft : ∀ R : List Pt, StrictX R → (∀ x ∈ R, x ∈ P) → A + 1 ≤ R.length →
      (∃ C : List Pt, (∀ x ∈ C, x ∈ R) ∧ C.length = a - 1 ∧ IsCup C) ∨
      (∃ D : List Pt, (∀ x ∈ D, x ∈ R) ∧ D.length = b ∧ IsCap D))
    (ihRight : ∀ E : List Pt, StrictX E → (∀ x ∈ E, x ∈ P) → B + 1 ≤ E.length →
      (∃ C : List Pt, (∀ x ∈ C, x ∈ E) ∧ C.length = a ∧ IsCup C) ∨
      (∃ D : List Pt, (∀ x ∈ D, x ∈ E) ∧ D.length = b - 1 ∧ IsCap D)) :
    ∀ (k : Nat) (isRem : Int → Bool),
      (P.filter (fun x => !isRem x.1)).length ≤ k →
      (∀ p ∈ P, isRem p.1 = true →
        ∃ C : List Pt, (∀ x ∈ C, x ∈ P) ∧ C.length = a - 1 ∧ IsCup C ∧
          ∃ pre r, C = pre ++ [r, p]) →
      (∃ C : List Pt, (∀ x ∈ C, x ∈ P) ∧ C.length = a ∧ IsCup C) ∨
      (∃ D : List Pt, (∀ x ∈ D, x ∈ P) ∧ D.length = b ∧ IsCap D) := by
  have finish : ∀ (isRem : Int → Bool),
      (P.filter (fun x => !isRem x.1)).length ≤ A →
      (∀ p ∈ P, isRem p.1 = true →
        ∃ C : List Pt, (∀ x ∈ C, x ∈ P) ∧ C.length = a - 1 ∧ IsCup C ∧
          ∃ pre r, C = pre ++ [r, p]) →
      (∃ C : List Pt, (∀ x ∈ C, x ∈ P) ∧ C.length = a ∧ IsCup C) ∨
      (∃ D : List Pt, (∀ x ∈ D, x ∈ P) ∧ D.length = b ∧ IsCap D) := by
    intro isRem hRleA hInv
    let R := P.filter (fun x => !isRem x.1)
    let E := P.filter (fun x => isRem x.1)
    have hsum : E.length + R.length = P.length := length_filter_add_not (fun x => isRem x.1) P
    have hRleA' : R.length ≤ A := hRleA
    have hEbig : B + 1 ≤ E.length := by omega
    have hEX : StrictX E := pairwise_filter _ hX
    have hEP : ∀ x ∈ E, x ∈ P := fun x hx => (List.mem_filter.mp hx).1
    cases ihRight E hEX hEP hEbig with
    | inl hCup =>
        rcases hCup with ⟨C, hCE, hClen, hCcup⟩
        exact Or.inl ⟨C, fun x hx => hEP x (hCE x hx), hClen, hCcup⟩
    | inr hCap =>
        rcases hCap with ⟨D, hDE, hDlen, hDcap⟩
        match D, hDlen, hDE, hDcap with
        | [], hDlen, _, _ => simp at hDlen; exfalso; omega
        | [_], hDlen, _, _ => simp at hDlen; exfalso; omega
        | p :: q :: rest, hDlen, hDE, hDcap =>
            have hpE : p ∈ E := hDE p List.mem_cons_self
            have hqE : q ∈ E := hDE q (List.mem_cons_of_mem p List.mem_cons_self)
            have hpP : p ∈ P := (List.mem_filter.mp hpE).1
            have hqP : q ∈ P := (List.mem_filter.mp hqE).1
            have hpRem : isRem p.1 = true := (List.mem_filter.mp hpE).2
            rcases hInv p hpP hpRem with ⟨C, hCP, hClen, hCcup, pre, r, hCeq⟩
            have hrC : r ∈ C := by
              rw [hCeq]
              exact List.mem_append.mpr (Or.inr List.mem_cons_self)
            have hrP : r ∈ P := hCP r hrC
            have hrp_lt : r.1 < p.1 := by
              have hpw := hCcup.1
              rw [hCeq] at hpw
              have htail := (List.pairwise_append.mp hpw).2.1
              exact (List.pairwise_cons.mp htail).1 p List.mem_cons_self
            have hpq_lt : p.1 < q.1 :=
              (List.pairwise_cons.mp hDcap.1).1 q List.mem_cons_self
            have hne0 : orient r p q ≠ 0 := hGP r hrP p hpP q hqP hrp_lt hpq_lt
            by_cases hpos : orient r p q > 0
            · left
              refine ⟨C ++ [q], ?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_append.mp hx with hxC | hxq
                · exact hCP x hxC
                · simp only [List.mem_singleton] at hxq; subst hxq; exact hqP
              · rw [List.length_append, hClen]; simp; omega
              · rw [hCeq] at hCcup ⊢
                exact isCup_append_singleton hCcup hpq_lt hpos
            · have hneg : orient r p q < 0 := by omega
              right
              refine ⟨r :: p :: q :: rest, ?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxD
                · exact hrP
                · exact hEP x (hDE x hxD)
              · simp only [List.length_cons] at hDlen ⊢; omega
              · exact isCap_cons hDcap hrp_lt hneg
  intro k
  induction k with
  | zero =>
      intro isRem hk hInv
      exact finish isRem (Nat.le_trans hk (Nat.zero_le A)) hInv
  | succ k' ih =>
      intro isRem hk hInv
      let R := P.filter (fun x => !isRem x.1)
      by_cases hRbig : A + 1 ≤ R.length
      · have hRX : StrictX R := pairwise_filter _ hX
        have hRP : ∀ x ∈ R, x ∈ P := fun x hx => (List.mem_filter.mp hx).1
        cases ihLeft R hRX hRP hRbig with
        | inr hCap =>
            rcases hCap with ⟨D, hDR, hDlen, hDcap⟩
            exact Or.inr ⟨D, fun x hx => hRP x (hDR x hx), hDlen, hDcap⟩
        | inl hCup =>
            rcases hCup with ⟨C, hCR, hClen, hCcup⟩
            rcases list_split_last_two C (by omega) with ⟨pre, r, p, hCeq⟩
            have hpC : p ∈ C := by
              rw [hCeq]
              exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem r List.mem_cons_self))
            have hpR : p ∈ R := hCR p hpC
            have hpP : p ∈ P := (List.mem_filter.mp hpR).1
            have hpNotRem : isRem p.1 = false := by
              have hnt : (!isRem p.1) = true := (List.mem_filter.mp hpR).2
              cases hv : isRem p.1 with
              | false => rfl
              | true => simp [hv] at hnt
            let isRem' : Int → Bool := fun x => isRem x || decide (x = p.1)
            have hdec : (P.filter (fun x => !isRem' x.1)).length < R.length :=
              length_filter_remove_point isRem hpP hpNotRem
            have hRle : R.length ≤ k' + 1 := hk
            refine ih isRem' (by omega) ?_
            intro q hqP hqRem'
            dsimp only [isRem'] at hqRem'
            cases hqOld : isRem q.1 with
            | true => exact hInv q hqP hqOld
            | false =>
                rw [hqOld, Bool.false_or] at hqRem'
                have hxeq : q.1 = p.1 := of_decide_eq_true hqRem'
                have hqp : q = p := eq_of_mem_strictX_fst_eq hX hqP hpP hxeq
                subst hqp
                exact ⟨C, fun x hx => hRP x (hCR x hx), hClen, hCcup, pre, r, hCeq⟩
      · exact finish isRem (by dsimp only [R] at hRbig; omega) hInv

/-- **THEOREM 3B — Universal Erdos-Szekeres Cup-Cap Theorem (`erdos_szekeres_cup_cap_all_ab`):**
    For all `a, b >= 2`, every set `P` of at least `binom (a + b - 4) (a - 2) + 1` points
    in general position in `Z^2` (strictly ordered by x-coordinate) contains an `a`-cup
    or a `b`-cap. -/
theorem erdos_szekeres_cup_cap_all_ab :
    ∀ (a b : Nat) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
      (P : List Pt), StrictX P → GeneralPos P →
      binom (a + b - 4) (a - 2) + 1 ≤ P.length →
      (∃ C : List Pt, (∀ x ∈ C, x ∈ P) ∧ C.length = a ∧ IsCup C) ∨
      (∃ D : List Pt, (∀ x ∈ D, x ∈ P) ∧ D.length = b ∧ IsCap D)
  | 0, _, ha, _, _, _, _, _ => absurd ha (by omega)
  | 1, _, ha, _, _, _, _, _ => absurd ha (by omega)
  | _, 0, _, hb, _, _, _, _ => absurd hb (by omega)
  | _, 1, _, hb, _, _, _, _ => absurd hb (by omega)
  | 2, b + 2, _, _, P, hX, _, hlen => by
      have h2 : 2 ≤ P.length := by
        have hb0 : binom (2 + (b + 2) - 4) (2 - 2) = 1 := by
          simp only [Nat.sub_self, binom_zero_right]
        omega
      match P, hX, h2 with
      | [], _, h2 => simp at h2
      | [_], _, h2 => simp at h2
      | p :: q :: rest, hX, _ =>
          left
          refine ⟨[p, q], ?_, rfl, ?_, trivial⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · simp only [List.mem_singleton] at hx'; subst hx'
              exact List.mem_cons_of_mem p List.mem_cons_self
          · have hpq : p.1 < q.1 := (List.pairwise_cons.mp hX).1 q List.mem_cons_self
            exact List.Pairwise.cons (fun y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact hpq)
              (List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil)
  | a + 3, 2, _, _, P, hX, _, hlen => by
      have h2 : 2 ≤ P.length := by
        have hb1 : binom (a + 3 + 2 - 4) (a + 3 - 2) = 1 := by
          have e1 : a + 3 + 2 - 4 = a + 1 := by omega
          have e2 : a + 3 - 2 = a + 1 := by omega
          rw [e1, e2, binom_self]
        omega
      match P, hX, h2 with
      | [], _, h2 => simp at h2
      | [_], _, h2 => simp at h2
      | p :: q :: rest, hX, _ =>
          right
          refine ⟨[p, q], ?_, rfl, ?_, trivial⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · simp only [List.mem_singleton] at hx'; subst hx'
              exact List.mem_cons_of_mem p List.mem_cons_self
          · have hpq : p.1 < q.1 := (List.pairwise_cons.mp hX).1 q List.mem_cons_self
            exact List.Pairwise.cons (fun y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact hpq)
              (List.Pairwise.cons (by intro y hy; cases hy) List.Pairwise.nil)
  | a + 3, b + 3, _, _, P, hX, hGP, hlen => by
      let A := binom (a + b + 1) a
      let B := binom (a + b + 1) (a + 1)
      have hPascal : binom ((a + 3) + (b + 3) - 4) ((a + 3) - 2) = A + B := by
        have e1 : (a + 3) + (b + 3) - 4 = (a + b + 1) + 1 := by omega
        have e2 : (a + 3) - 2 = a + 1 := by omega
        rw [e1, e2, binom_succ_succ]
      have hPlen : A + B + 1 ≤ P.length := by rw [← hPascal]; exact hlen
      have hSubGP : ∀ Q : List Pt, (∀ x ∈ Q, x ∈ P) → GeneralPos Q :=
        fun Q hQP p hp q hq r hr hpq hqr => hGP p (hQP p hp) q (hQP q hq) r (hQP r hr) hpq hqr
      have ihLeft : ∀ R : List Pt, StrictX R → (∀ x ∈ R, x ∈ P) → A + 1 ≤ R.length →
          (∃ C : List Pt, (∀ x ∈ C, x ∈ R) ∧ C.length = (a + 3) - 1 ∧ IsCup C) ∨
          (∃ D : List Pt, (∀ x ∈ D, x ∈ R) ∧ D.length = b + 3 ∧ IsCap D) := by
        intro R hRX hRP hRlen
        have hEqA : binom ((a + 2) + (b + 3) - 4) ((a + 2) - 2) = A := by
          have e1 : (a + 2) + (b + 3) - 4 = a + b + 1 := by omega
          have e2 : (a + 2) - 2 = a := by omega
          rw [e1, e2]
        exact erdos_szekeres_cup_cap_all_ab (a + 2) (b + 3) (by omega) (by omega) R hRX
          (hSubGP R hRP) (by rw [hEqA]; exact hRlen)
      have ihRight : ∀ E : List Pt, StrictX E → (∀ x ∈ E, x ∈ P) → B + 1 ≤ E.length →
          (∃ C : List Pt, (∀ x ∈ C, x ∈ E) ∧ C.length = a + 3 ∧ IsCup C) ∨
          (∃ D : List Pt, (∀ x ∈ D, x ∈ E) ∧ D.length = (b + 3) - 1 ∧ IsCap D) := by
        intro E hEX hEP hElen
        have hEqB : binom ((a + 3) + (b + 2) - 4) ((a + 3) - 2) = B := by
          have e1 : (a + 3) + (b + 2) - 4 = a + b + 1 := by omega
          have e2 : (a + 3) - 2 = a + 1 := by omega
          rw [e1, e2]
        exact erdos_szekeres_cup_cap_all_ab (a + 3) (b + 2) (by omega) (by omega) E hEX
          (hSubGP E hEP) (by rw [hEqB]; exact hElen)
      exact cup_cap_peel (a + 3) (b + 3) (by omega) (by omega) P hX hGP A B hPlen
        ihLeft ihRight P.length (fun _ => false)
        (by
          have hfilt : P.filter (fun _ => !false) = P := by
            induction P with
            | nil => rfl
            | cons x xs ih => simp [List.filter]
          rw [hfilt]; exact Nat.le_refl _)
        (by intro _ _ hf; cases hf)
termination_by a b => a + b

/-! ## Part 3C: Slope Transitivity, Strict Convexity & Happy Ending Convex m-Gon Theorem -/

/-- Equivalent difference-vector form of `orient`. -/
theorem orient_diff (p q r : Pt) :
    orient p q r = (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1) := by
  unfold orient
  have e1 : r.2 - p.2 = (r.2 - q.2) + (q.2 - p.2) := by omega
  have e2 : r.1 - p.1 = (r.1 - q.1) + (q.1 - p.1) := by omega
  rw [e1, e2, Int.mul_add, Int.mul_add]
  have hc : (q.1 - p.1) * (q.2 - p.2) = (q.2 - p.2) * (q.1 - p.1) := Int.mul_comm _ _
  omega

/-- Exact integer polynomial identity for slope transitivity of `orient p q s`. -/
theorem orient_identity_pqs (p q r s : Pt) :
    (r.1 - q.1) * orient p q s =
      (s.1 - q.1) * orient p q r + (q.1 - p.1) * orient q r s := by
  rw [orient_diff p q s, orient_diff p q r, orient_diff q r s]
  generalize q.1 - p.1 = dx1
  generalize q.2 - p.2 = dy1
  have es1 : s.1 - q.1 = (r.1 - q.1) + (s.1 - r.1) := by omega
  have es2 : s.2 - q.2 = (r.2 - q.2) + (s.2 - r.2) := by omega
  rw [es1, es2]
  generalize r.1 - q.1 = dx2
  generalize r.2 - q.2 = dy2
  generalize s.1 - r.1 = dx3
  generalize s.2 - r.2 = dy3
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
  have c2 : dx2 * (dx1 * dy3) = dx1 * (dx2 * dy3) := by rw [← Int.mul_assoc, Int.mul_comm dx2 dx1, Int.mul_assoc]
  have c3 : dx2 * (dy1 * dx3) = dx3 * (dy1 * dx2) := by
    calc dx2 * (dy1 * dx3) = (dx2 * dy1) * dx3 := (Int.mul_assoc _ _ _).symm
      _ = dx3 * (dx2 * dy1) := Int.mul_comm _ _
      _ = dx3 * (dy1 * dx2) := by rw [Int.mul_comm dx2 dy1]
  have c4 : dx3 * (dx1 * dy2) = dx1 * (dy2 * dx3) := by
    calc dx3 * (dx1 * dy2) = (dx3 * dx1) * dy2 := (Int.mul_assoc _ _ _).symm
      _ = (dx1 * dx3) * dy2 := by rw [Int.mul_comm dx3 dx1]
      _ = dx1 * (dx3 * dy2) := Int.mul_assoc _ _ _
      _ = dx1 * (dy2 * dx3) := by rw [Int.mul_comm dx3 dy2]
  omega

/-- Exact integer polynomial identity for slope transitivity of `orient p r s`. -/
theorem orient_identity_prs (p q r s : Pt) :
    (r.1 - q.1) * orient p r s =
      (s.1 - r.1) * orient p q r + (r.1 - p.1) * orient q r s := by
  rw [orient_diff p r s, orient_diff p q r, orient_diff q r s]
  have er1 : r.1 - p.1 = (q.1 - p.1) + (r.1 - q.1) := by omega
  have er2 : r.2 - p.2 = (q.2 - p.2) + (r.2 - q.2) := by omega
  rw [er1, er2]
  generalize q.1 - p.1 = dx1
  generalize q.2 - p.2 = dy1
  generalize r.1 - q.1 = dx2
  generalize r.2 - q.2 = dy2
  generalize s.1 - r.1 = dx3
  generalize s.2 - r.2 = dy3
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
  have c1 : dx2 * (dx1 * dy3) = dx1 * (dx2 * dy3) := by rw [← Int.mul_assoc, Int.mul_comm dx2 dx1, Int.mul_assoc]
  have c2 : dx2 * (dy1 * dx3) = dx3 * (dy1 * dx2) := by
    calc dx2 * (dy1 * dx3) = (dx2 * dy1) * dx3 := (Int.mul_assoc _ _ _).symm
      _ = dx3 * (dx2 * dy1) := Int.mul_comm _ _
      _ = dx3 * (dy1 * dx2) := by rw [Int.mul_comm dx2 dy1]
  have c3 : dx3 * (dx1 * dy2) = dx1 * (dy2 * dx3) := by
    calc dx3 * (dx1 * dy2) = (dx3 * dx1) * dy2 := (Int.mul_assoc _ _ _).symm
      _ = (dx1 * dx3) * dy2 := by rw [Int.mul_comm dx3 dx1]
      _ = dx1 * (dx3 * dy2) := Int.mul_assoc _ _ _
      _ = dx1 * (dy2 * dx3) := by rw [Int.mul_comm dx3 dy2]
  omega

theorem orient_trans_pos {p q r s : Pt}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : orient p q r > 0) (h2 : orient q r s > 0) :
    orient p q s > 0 ∧ orient p r s > 0 := by
  have hd1 : 0 < q.1 - p.1 := by omega
  have hd2 : 0 < r.1 - q.1 := by omega
  have hd3 : 0 < s.1 - r.1 := by omega
  have hsq : 0 < s.1 - q.1 := by omega
  have hrp : 0 < r.1 - p.1 := by omega
  have hpqs_mul : 0 < (r.1 - q.1) * orient p q s := by
    rw [orient_identity_pqs p q r s]
    exact Int.add_pos (Int.mul_pos hsq h1) (Int.mul_pos hd1 h2)
  have hprs_mul : 0 < (r.1 - q.1) * orient p r s := by
    rw [orient_identity_prs p q r s]
    exact Int.add_pos (Int.mul_pos hd3 h1) (Int.mul_pos hrp h2)
  constructor
  · by_cases h : orient p q s > 0
    · exact h
    · have hle : orient p q s ≤ 0 := by omega
      have hmul : (r.1 - q.1) * orient p q s ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
  · by_cases h : orient p r s > 0
    · exact h
    · have hle : orient p r s ≤ 0 := by omega
      have hmul : (r.1 - q.1) * orient p r s ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega

theorem orient_trans_neg {p q r s : Pt}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : orient p q r < 0) (h2 : orient q r s < 0) :
    orient p q s < 0 ∧ orient p r s < 0 := by
  have hd1 : 0 < q.1 - p.1 := by omega
  have hd2 : 0 < r.1 - q.1 := by omega
  have hd3 : 0 < s.1 - r.1 := by omega
  have hsq : 0 < s.1 - q.1 := by omega
  have hrp : 0 < r.1 - p.1 := by omega
  have hpqs_mul : (r.1 - q.1) * orient p q s < 0 := by
    rw [orient_identity_pqs p q r s]
    have t1 : (s.1 - q.1) * orient p q r < 0 := Int.mul_neg_of_pos_of_neg hsq h1
    have t2 : (q.1 - p.1) * orient q r s < 0 := Int.mul_neg_of_pos_of_neg hd1 h2
    omega
  have hprs_mul : (r.1 - q.1) * orient p r s < 0 := by
    rw [orient_identity_prs p q r s]
    have t1 : (s.1 - r.1) * orient p q r < 0 := Int.mul_neg_of_pos_of_neg hd3 h1
    have t2 : (r.1 - p.1) * orient q r s < 0 := Int.mul_neg_of_pos_of_neg hrp h2
    omega
  constructor
  · by_cases h : orient p q s < 0
    · exact h
    · have hge : 0 ≤ orient p q s := by omega
      have hmul : 0 ≤ (r.1 - q.1) * orient p q s := Int.mul_nonneg (by omega) hge
      omega
  · by_cases h : orient p r s < 0
    · exact h
    · have hge : 0 ≤ orient p r s := by omega
      have hmul : 0 ≤ (r.1 - q.1) * orient p r s := Int.mul_nonneg (by omega) hge
      omega

/-- Every ordered triple `(p, q, r)` in a Cup turns strictly left (`orient p q r > 0`). -/
theorem cup_all_triples_pos : ∀ {L : List Pt}, IsCup L →
    ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p.1 < q.1 → q.1 < r.1 → orient p q r > 0
  | [], _, _, hp, _, _, _, _, _, _ => absurd hp (List.not_mem_nil)
  | [_], _, p, hp, q, hq, _, _, hpq, _ => by
      simp only [List.mem_singleton] at hp hq; subst hp; subst hq; omega
  | [a, b], hcup, p, hp, q, hq, r, hr, hpq, hqr => by
      have hab : a.1 < b.1 := (List.pairwise_cons.mp hcup.1).1 b List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq hr
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
  | a :: b :: c :: rest, hcup, p, hp, q, hq, r, hr, hpq, hqr => by
      have htail : IsCup (b :: c :: rest) := ⟨(List.pairwise_cons.mp hcup.1).2, hcup.2.2⟩
      have ih := cup_all_triples_pos htail
      have ha_lt : ∀ x ∈ b :: c :: rest, a.1 < x.1 := (List.pairwise_cons.mp hcup.1).1
      have hab : a.1 < b.1 := ha_lt b List.mem_cons_self
      have hbc : b.1 < c.1 := (List.pairwise_cons.mp htail.1).1 c List.mem_cons_self
      have habc : orient a b c > 0 := hcup.2.1
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · rcases List.mem_cons.mp hr with rfl | hr'
          · omega
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · rcases List.mem_cons.mp hr' with rfl | hr''
              · omega
              · rcases List.mem_cons.mp hr'' with rfl | hr'''
                · exact habc
                · have hcr : c.1 < r.1 :=
                    (List.pairwise_cons.mp (List.pairwise_cons.mp htail.1).2).1 r hr'''
                  have hbcr : orient q c r > 0 :=
                    ih q List.mem_cons_self c (List.mem_cons_of_mem q List.mem_cons_self)
                      r (List.mem_cons_of_mem q (List.mem_cons_of_mem c hr''')) hbc hcr
                  exact (orient_trans_pos hab hbc hcr habc hbcr).1
            · have hbq : b.1 < q.1 := (List.pairwise_cons.mp htail.1).1 q hq''
              have hbqr : orient b q r > 0 :=
                ih b List.mem_cons_self q hq' r hr' hbq hqr
              have habq : orient p b q > 0 := by
                rcases List.mem_cons.mp hq'' with rfl | hq'''
                · exact habc
                · have hcq : c.1 < q.1 :=
                    (List.pairwise_cons.mp (List.pairwise_cons.mp htail.1).2).1 q hq'''
                  have hbcq : orient b c q > 0 :=
                    ih b List.mem_cons_self c (List.mem_cons_of_mem b List.mem_cons_self)
                      q (List.mem_cons_of_mem b (List.mem_cons_of_mem c hq''')) hbc hcq
                  exact (orient_trans_pos hab hbc hcq habc hbcq).1
              exact (orient_trans_pos hab hbq hqr habq hbqr).2
      · rcases List.mem_cons.mp hq with rfl | hq'
        · have := ha_lt p hp'; omega
        · rcases List.mem_cons.mp hr with rfl | hr'
          · have := ha_lt p hp'; omega
          · exact ih p hp' q hq' r hr' hpq hqr

/-- Every ordered triple `(p, q, r)` in a Cap turns strictly right (`orient p q r < 0`). -/
theorem cap_all_triples_neg : ∀ {L : List Pt}, IsCap L →
    ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p.1 < q.1 → q.1 < r.1 → orient p q r < 0
  | [], _, _, hp, _, _, _, _, _, _ => absurd hp (List.not_mem_nil)
  | [_], _, p, hp, q, hq, _, _, hpq, _ => by
      simp only [List.mem_singleton] at hp hq; subst hp; subst hq; omega
  | [a, b], hcap, p, hp, q, hq, r, hr, hpq, hqr => by
      have hab : a.1 < b.1 := (List.pairwise_cons.mp hcap.1).1 b List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq hr
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
  | a :: b :: c :: rest, hcap, p, hp, q, hq, r, hr, hpq, hqr => by
      have htail : IsCap (b :: c :: rest) := ⟨(List.pairwise_cons.mp hcap.1).2, hcap.2.2⟩
      have ih := cap_all_triples_neg htail
      have ha_lt : ∀ x ∈ b :: c :: rest, a.1 < x.1 := (List.pairwise_cons.mp hcap.1).1
      have hab : a.1 < b.1 := ha_lt b List.mem_cons_self
      have hbc : b.1 < c.1 := (List.pairwise_cons.mp htail.1).1 c List.mem_cons_self
      have habc : orient a b c < 0 := hcap.2.1
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · rcases List.mem_cons.mp hr with rfl | hr'
          · omega
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · rcases List.mem_cons.mp hr' with rfl | hr''
              · omega
              · rcases List.mem_cons.mp hr'' with rfl | hr'''
                · exact habc
                · have hcr : c.1 < r.1 :=
                    (List.pairwise_cons.mp (List.pairwise_cons.mp htail.1).2).1 r hr'''
                  have hbcr : orient q c r < 0 :=
                    ih q List.mem_cons_self c (List.mem_cons_of_mem q List.mem_cons_self)
                      r (List.mem_cons_of_mem q (List.mem_cons_of_mem c hr''')) hbc hcr
                  exact (orient_trans_neg hab hbc hcr habc hbcr).1
            · have hbq : b.1 < q.1 := (List.pairwise_cons.mp htail.1).1 q hq''
              have hbqr : orient b q r < 0 :=
                ih b List.mem_cons_self q hq' r hr' hbq hqr
              have habq : orient p b q < 0 := by
                rcases List.mem_cons.mp hq'' with rfl | hq'''
                · exact habc
                · have hcq : c.1 < q.1 :=
                    (List.pairwise_cons.mp (List.pairwise_cons.mp htail.1).2).1 q hq'''
                  have hbcq : orient b c q < 0 :=
                    ih b List.mem_cons_self c (List.mem_cons_of_mem b List.mem_cons_self)
                      q (List.mem_cons_of_mem b (List.mem_cons_of_mem c hq''')) hbc hcq
                  exact (orient_trans_neg hab hbc hcq habc hbcq).1
              exact (orient_trans_neg hab hbq hqr habq hbqr).2
      · rcases List.mem_cons.mp hq with rfl | hq'
        · have := ha_lt p hp'; omega
        · rcases List.mem_cons.mp hr with rfl | hr'
          · have := ha_lt p hp'; omega
          · exact ih p hp' q hq' r hr' hpq hqr

/-- Strict convex-position separation certificate: every vertex `q` of `L` admits an exact
    integer linear functional `(a, b)` that strictly separates `q` from `L \ {q}`
    (so no vertex of `L` can lie in the convex hull of the remaining vertices!). -/
def StrictlyConvexPosition (L : List Pt) : Prop :=
  StrictX L ∧
  ∀ q ∈ L, ∃ a b : Int,
    ∀ t ∈ L, t ≠ q → a * q.1 + b * q.2 < a * t.1 + b * t.2

/-- Exact helper: in a `StrictX` list `L`, every element `q ∈ L` is either the leftmost,
    the rightmost, or has immediate neighbors `p, r ∈ L` with `p.1 < q.1 < r.1` and no
    element of `L` strictly between `p` and `q` or strictly between `q` and `r`. -/
theorem strictX_neighbors : ∀ {L : List Pt}, StrictX L → ∀ q ∈ L,
    (∀ t ∈ L, t ≠ q → q.1 < t.1) ∨
    (∀ t ∈ L, t ≠ q → t.1 < q.1) ∨
    (∃ p r : Pt, p ∈ L ∧ r ∈ L ∧ p.1 < q.1 ∧ q.1 < r.1 ∧
      ∀ t ∈ L, t ≠ q → t.1 ≤ p.1 ∨ r.1 ≤ t.1)
  | [], _, _, hq => absurd hq List.not_mem_nil
  | [x], _, q, hq => by
      simp only [List.mem_singleton] at hq; subst hq
      left; intro t ht hne
      simp only [List.mem_singleton] at ht; exact absurd ht hne
  | x :: y :: rest, hX, q, hq => by
      have hxy : x.1 < y.1 := (List.pairwise_cons.mp hX).1 y List.mem_cons_self
      have hx_all : ∀ t ∈ y :: rest, x.1 < t.1 := (List.pairwise_cons.mp hX).1
      rcases List.mem_cons.mp hq with rfl | hq'
      · left
        intro t ht hne
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact absurd rfl hne
        · exact hx_all t ht'
      · have htail : StrictX (y :: rest) := (List.pairwise_cons.mp hX).2
        rcases strictX_neighbors htail q hq' with hleft | hright | hmid
        · -- q is leftmost in `y :: rest`, so q = y!
          have hqy : q = y := by
            by_cases heq : y = q
            · exact heq.symm
            · have hlt := hleft y List.mem_cons_self heq
              rcases List.mem_cons.mp hq' with rfl | hqr
              · exact absurd rfl heq
              · have hylt := (List.pairwise_cons.mp htail).1 q hqr
                omega
          subst hqy
          cases rest with
          | nil =>
              right; left
              intro t ht hne
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hxy
              · simp only [List.mem_singleton] at ht'; exact absurd ht' hne
          | cons z zs =>
              right; right
              refine ⟨x, z, List.mem_cons_self,
                List.mem_cons_of_mem x (List.mem_cons_of_mem q List.mem_cons_self),
                hxy, (List.pairwise_cons.mp htail).1 z List.mem_cons_self, ?_⟩
              intro t ht hne
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inl (Int.le_refl t.1)
              · rcases List.mem_cons.mp ht' with rfl | ht''
                · exact absurd rfl hne
                · rcases List.mem_cons.mp ht'' with rfl | ht'''
                  · exact Or.inr (Int.le_refl t.1)
                  · have hzlt := (List.pairwise_cons.mp (List.pairwise_cons.mp htail).2).1 t ht'''
                    exact Or.inr (Int.le_of_lt hzlt)
        · right; left
          intro t ht hne
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hx_all q hq'
          · exact hright t ht' hne
        · rcases hmid with ⟨p, r, hp, hr, hpq, hqr, hgap⟩
          right; right
          refine ⟨p, r, List.mem_cons_of_mem x hp, List.mem_cons_of_mem x hr, hpq, hqr, ?_⟩
          intro t ht hne
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl (Int.le_of_lt (hx_all p hp))
          · exact hgap t ht' hne

/-- Cyclic symmetry of orientation determinant: `orient p r t = orient t p r`. -/
theorem orient_cyclic (p r t : Pt) : orient p r t = orient t p r := by
  unfold orient
  simp only [Int.mul_sub, Int.sub_mul]
  have c1 : r.1 * t.2 = t.2 * r.1 := Int.mul_comm _ _
  have c2 : p.1 * t.2 = t.2 * p.1 := Int.mul_comm _ _
  have c3 : r.2 * t.1 = t.1 * r.2 := Int.mul_comm _ _
  have c4 : p.2 * t.1 = t.1 * p.2 := Int.mul_comm _ _
  have c5 : p.1 * p.2 = p.2 * p.1 := Int.mul_comm _ _
  have c6 : t.1 * t.2 = t.2 * t.1 := Int.mul_comm _ _
  have c7 : r.1 * p.2 = p.2 * r.1 := Int.mul_comm _ _
  have c8 : r.2 * p.1 = p.1 * r.2 := Int.mul_comm _ _
  omega

/-- Antisymmetry of orientation determinant: `orient p r q = -orient p q r`. -/
theorem orient_swap_23 (p q r : Pt) : orient p r q = -orient p q r := by
  unfold orient
  simp only [Int.mul_sub, Int.sub_mul]
  have c1 : r.1 * q.2 = q.2 * r.1 := Int.mul_comm _ _
  have c2 : p.1 * q.2 = q.2 * p.1 := Int.mul_comm _ _
  have c3 : r.2 * q.1 = q.1 * r.2 := Int.mul_comm _ _
  have c4 : p.2 * q.1 = q.1 * p.2 := Int.mul_comm _ _
  have c5 : r.1 * p.2 = p.2 * r.1 := Int.mul_comm _ _
  have c6 : p.1 * p.2 = p.2 * p.1 := Int.mul_comm _ _
  have c7 : r.2 * p.1 = p.1 * r.2 := Int.mul_comm _ _
  omega

/-- Linear form representation of `orient p r t`. -/
theorem orient_as_linear (p r t : Pt) :
    orient p r t = (-(r.2 - p.2)) * t.1 + (r.1 - p.1) * t.2 +
      ((r.2 - p.2) * p.1 - (r.1 - p.1) * p.2) := by
  unfold orient
  simp only [Int.mul_sub, Int.sub_mul, Int.neg_mul]
  omega

theorem orient_self_right (p r : Pt) : orient p r r = 0 := by
  unfold orient
  have c : (r.1 - p.1) * (r.2 - p.2) = (r.2 - p.2) * (r.1 - p.1) := Int.mul_comm _ _
  omega

/-- Every Cup is in Strictly Convex Position (every vertex is strictly linearly separated
    from all other vertices). -/
theorem isCup_strictlyConvexPosition {L : List Pt} (hcup : IsCup L) :
    StrictlyConvexPosition L := by
  refine ⟨hcup.1, ?_⟩
  intro q hq
  rcases strictX_neighbors hcup.1 q hq with hleft | hright | hmid
  · refine ⟨1, 0, fun t ht hne => by have := hleft t ht hne; omega⟩
  · refine ⟨-1, 0, fun t ht hne => by have := hright t ht hne; omega⟩
  · rcases hmid with ⟨p, r, hp, hr, hpq, hqr, hgap⟩
    -- Line through `p` and `r`: for `t` outside `(p, r)`, `orient p r t >= 0` while `orient p r q < 0`.
    -- Using `a = -(r.2 - p.2), b = (r.1 - p.1)`, `a*t.1 + b*t.2` differs from `orient p r t` by a constant!
    refine ⟨-(r.2 - p.2), r.1 - p.1, ?_⟩
    intro t ht hne
    have hq_neg : orient p r q < 0 := by
      rw [orient_swap_23]
      have hpos := cup_all_triples_pos hcup p hp q hq r hr hpq hqr
      omega
    have ht_nonneg : 0 ≤ orient p r t := by
      rcases hgap t ht hne with hle | hge
      · cases Int.lt_or_eq_of_le hle with
        | inl hlt =>
            rw [orient_cyclic]
            exact Int.le_of_lt (cup_all_triples_pos hcup t ht p hp r hr hlt (Int.lt_trans hpq hqr))
        | inr heq =>
            have htp : t = p := eq_of_mem_strictX_fst_eq hcup.1 ht hp heq
            subst htp; unfold orient; simp
      · cases Int.lt_or_eq_of_le hge with
        | inl hlt =>
            exact Int.le_of_lt (cup_all_triples_pos hcup p hp r hr t ht (Int.lt_trans hpq hqr) hlt)
        | inr heq =>
            have htr : t = r := eq_of_mem_strictX_fst_eq hcup.1 ht hr heq.symm
            subst htr; rw [orient_self_right]; exact Int.le_refl 0
    have hq_lin := orient_as_linear p r q
    have ht_lin := orient_as_linear p r t
    omega

/-- Every Cap is in Strictly Convex Position (every vertex is strictly linearly separated
    from all other vertices). -/
theorem isCap_strictlyConvexPosition {L : List Pt} (hcap : IsCap L) :
    StrictlyConvexPosition L := by
  refine ⟨hcap.1, ?_⟩
  intro q hq
  rcases strictX_neighbors hcap.1 q hq with hleft | hright | hmid
  · refine ⟨1, 0, fun t ht hne => by have := hleft t ht hne; omega⟩
  · refine ⟨-1, 0, fun t ht hne => by have := hright t ht hne; omega⟩
  · rcases hmid with ⟨p, r, hp, hr, hpq, hqr, hgap⟩
    refine ⟨r.2 - p.2, -(r.1 - p.1), ?_⟩
    intro t ht hne
    have hq_pos : 0 < orient p r q := by
      rw [orient_swap_23]
      have hneg := cap_all_triples_neg hcap p hp q hq r hr hpq hqr
      omega
    have ht_nonpos : orient p r t ≤ 0 := by
      rcases hgap t ht hne with hle | hge
      · cases Int.lt_or_eq_of_le hle with
        | inl hlt =>
            rw [orient_cyclic]
            exact Int.le_of_lt (cap_all_triples_neg hcap t ht p hp r hr hlt (Int.lt_trans hpq hqr))
        | inr heq =>
            have htp : t = p := eq_of_mem_strictX_fst_eq hcap.1 ht hp heq
            subst htp; unfold orient; simp
      · cases Int.lt_or_eq_of_le hge with
        | inl hlt =>
            exact Int.le_of_lt (cap_all_triples_neg hcap p hp r hr t ht (Int.lt_trans hpq hqr) hlt)
        | inr heq =>
            have htr : t = r := eq_of_mem_strictX_fst_eq hcap.1 ht hr heq.symm
            subst htr; rw [orient_self_right]; exact Int.le_refl 0
    have hq_lin := orient_as_linear p r q
    have ht_lin := orient_as_linear p r t
    have hq_neg_lin : (r.2 - p.2) * q.1 + (-(r.1 - p.1)) * q.2 =
        -orient p r q + ((r.2 - p.2) * p.1 - (r.1 - p.1) * p.2) := by
      simp only [Int.neg_mul] at hq_lin ⊢; omega
    have ht_neg_lin : (r.2 - p.2) * t.1 + (-(r.1 - p.1)) * t.2 =
        -orient p r t + ((r.2 - p.2) * p.1 - (r.1 - p.1) * p.2) := by
      simp only [Int.neg_mul] at ht_lin ⊢; omega
    omega

/-- Exact-integer weighted sum over a list of points. -/
def sumWeights (w : Pt → Int) : List Pt → Int
  | [] => 0
  | p :: ps => w p + sumWeights w ps

def sumWeightedX (w : Pt → Int) : List Pt → Int
  | [] => 0
  | p :: ps => w p * p.1 + sumWeightedX w ps

def sumWeightedY (w : Pt → Int) : List Pt → Int
  | [] => 0
  | p :: ps => w p * p.2 + sumWeightedY w ps

private theorem int_lin_factor (a b c x y : Int) :
    a * (c * x) + b * (c * y) = c * (a * x + b * y) := by
  have h1 : a * (c * x) = c * (a * x) := by
    rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
  have h2 : b * (c * y) = c * (b * y) := by
    rw [← Int.mul_assoc, Int.mul_comm b c, Int.mul_assoc]
  rw [h1, h2, ← Int.mul_add]

private theorem linear_weighted_strict_gt (a b : Int) (q : Pt) (w : Pt → Int) :
    ∀ L : List Pt,
      (∀ t ∈ L, 0 ≤ w t) →
      (∀ t ∈ L, w t > 0 → a * q.1 + b * q.2 < a * t.1 + b * t.2) →
      0 < sumWeights w L →
      (sumWeights w L) * (a * q.1 + b * q.2) < a * sumWeightedX w L + b * sumWeightedY w L
  | [], _, _, hpos => absurd hpos (by simp [sumWeights])
  | p :: ps, hnn, hsep, hpos => by
      have hwp : 0 ≤ w p := hnn p List.mem_cons_self
      have hnn_ps : ∀ t ∈ ps, 0 ≤ w t := fun t ht => hnn t (List.mem_cons_of_mem p ht)
      have hsep_ps : ∀ t ∈ ps, w t > 0 → a * q.1 + b * q.2 < a * t.1 + b * t.2 :=
        fun t ht hwt => hsep t (List.mem_cons_of_mem p ht) hwt
      have hlin_nonneg : ∀ M : List Pt,
          (∀ t ∈ M, 0 ≤ w t) →
          (∀ t ∈ M, w t > 0 → a * q.1 + b * q.2 < a * t.1 + b * t.2) →
          (sumWeights w M) * (a * q.1 + b * q.2) ≤ a * sumWeightedX w M + b * sumWeightedY w M := by
        intro M
        induction M with
        | nil => intro _ _; simp [sumWeights, sumWeightedX, sumWeightedY]
        | cons x xs ih =>
            intro hm hsm
            have hwx := hm x List.mem_cons_self
            have hih := ih (fun y hy => hm y (List.mem_cons_of_mem x hy))
              (fun y hy hwy => hsm y (List.mem_cons_of_mem x hy) hwy)
            simp only [sumWeights, sumWeightedX, sumWeightedY]
            rw [Int.add_mul, Int.mul_add a, Int.mul_add b]
            have hxterm : w x * (a * q.1 + b * q.2) ≤ a * (w x * x.1) + b * (w x * x.2) := by
              rw [int_lin_factor]
              cases Int.lt_or_eq_of_le hwx with
              | inl hgt =>
                  have hlt := hsm x List.mem_cons_self hgt
                  have hsub : 0 < w x * ((a * x.1 + b * x.2) - (a * q.1 + b * q.2)) :=
                    Int.mul_pos hgt (by omega)
                  rw [Int.mul_sub] at hsub
                  omega
              | inr heq => rw [← heq]; simp
            omega
      simp only [sumWeights, sumWeightedX, sumWeightedY] at hpos ⊢
      rw [Int.add_mul, Int.mul_add a, Int.mul_add b]
      have hrearr : a * (w p * p.1) + b * (w p * p.2) = w p * (a * p.1 + b * p.2) :=
        int_lin_factor a b (w p) p.1 p.2
      cases Int.lt_or_eq_of_le hwp with
      | inl hwp_pos =>
          have hlt := hsep p List.mem_cons_self hwp_pos
          have hsub : 0 < w p * ((a * p.1 + b * p.2) - (a * q.1 + b * q.2)) :=
            Int.mul_pos hwp_pos (by omega)
          rw [Int.mul_sub] at hsub
          have hrest := hlin_nonneg ps hnn_ps hsep_ps
          omega
      | inr hwp0 =>
          have hps_pos : 0 < sumWeights w ps := by omega
          have hih := linear_weighted_strict_gt a b q w ps hnn_ps hsep_ps hps_pos
          rw [← hwp0]
          simp only [Int.zero_mul, Int.mul_zero, Int.zero_add]
          exact hih

/-- **Geometric Convex-Hull Exclusion Theorem (`strictlyConvexPosition_no_convex_combination`):**
    If `L` is in `StrictlyConvexPosition`, then NO vertex `q ∈ L` can be expressed as a
    non-negative integer convex (barycentric) combination of the remaining vertices `L \ {q}`. -/
theorem strictlyConvexPosition_no_convex_combination {L : List Pt}
    (hconv : StrictlyConvexPosition L) {q : Pt} (hq : q ∈ L) (w : Pt → Int)
    (hnn : ∀ t ∈ L, 0 ≤ w t) (hwq : w q = 0) (hpos : 0 < sumWeights w L) :
    ¬ (sumWeightedX w L = sumWeights w L * q.1 ∧ sumWeightedY w L = sumWeights w L * q.2) := by
  rcases hconv.2 q hq with ⟨a, b, hsep⟩
  intro ⟨hx, hy⟩
  have hstrict := linear_weighted_strict_gt a b q w L hnn
    (fun t ht hwt => hsep t ht (fun heq => by subst heq; omega)) hpos
  rw [hx, hy, int_lin_factor] at hstrict
  exact Int.lt_irrefl _ hstrict

/-- **THEOREM 3C — Universal Erdos-Szekeres Happy Ending Convex m-Gon Theorem
    (`erdos_szekeres_happy_ending_all_m`):**
    For all `m >= 3`, every set `P` of at least `binom (2 * m - 4) (m - 2) + 1` points
    in general position in `Z^2` (ordered by x-coordinate) contains an `m`-element subset
    in **strictly convex position** (every vertex strictly linearly separated from all
    remaining `m - 1` vertices, and all triples uniformly oriented). -/
theorem erdos_szekeres_happy_ending_all_m (m : Nat) (hm : 3 ≤ m)
    (P : List Pt) (hX : StrictX P) (hGP : GeneralPos P)
    (hlen : binom (2 * m - 4) (m - 2) + 1 ≤ P.length) :
    ∃ Q : List Pt, (∀ x ∈ Q, x ∈ P) ∧ Q.length = m ∧ StrictlyConvexPosition Q := by
  have hlen' : binom (m + m - 4) (m - 2) + 1 ≤ P.length := by
    have heq : m + m - 4 = 2 * m - 4 := by omega
    rw [heq]; exact hlen
  cases erdos_szekeres_cup_cap_all_ab m m (by omega) (by omega) P hX hGP hlen' with
  | inl hCup =>
      rcases hCup with ⟨C, hCP, hClen, hCcup⟩
      exact ⟨C, hCP, hClen, isCup_strictlyConvexPosition hCcup⟩
  | inr hCap =>
      rcases hCap with ⟨D, hDP, hDlen, hDcap⟩
      exact ⟨D, hDP, hDlen, isCap_strictlyConvexPosition hDcap⟩

end UniversalRamsey
