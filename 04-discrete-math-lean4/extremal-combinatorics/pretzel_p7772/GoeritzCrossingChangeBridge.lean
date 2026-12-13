-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

import Defs
import GoeritzCore
import SylvesterSEquiv

/-!
# Gordon–Litherland Crossing-Change Bridge & Master OP-1 Induction Driver

Zero-Mathlib (`Init`-only), zero-`Classical.choice`, zero-`sorry`, zero-`native_decide`
welding module connecting:
- `OP1Unknotting` (`Defs.lean`),
- `OP1Goeritz` (`goeritz_route/GoeritzCore.lean`), and
- `SylvesterSEquiv` (`sylvester_s_equiv/SylvesterSEquiv.lean`).

## Main Theorems
1. **Exact Signature Identification (`glSig`):**
   - `glSig D c := SylvesterSEquiv.matSig (blackFacesOf D c).length (goeritzMatrix D c) - muTotal D c`.
   - `matSig_eq_goeritz_sigOf`: bridges `OP1Goeritz.QuasiInv` + `Diagonalizes` to `SylvesterSEquiv.matSig`.
   - `glSig_trivial` (`0`), `glSig_D71_B` (`-6`), `glSig_D71_W` (`-6`),
     `glSig_D71bar_B` (`+6`), `glSig_D71bar_W` (`+6`).
2. **Unconditional Crossing-Change Bound for Arbitrary Valid Diagrams:**
   - `crossingChange_preserves_valid`: `D.Valid → i < D.xs.length → (crossingChange D i).Valid`.
   - `glSig_crossingChange_bound`: for EVERY valid diagram `D`, every `i < D.xs.length`, and every
     valid checkerboard 2-coloring `c` of `D`,
     `Int.natAbs (glSig (crossingChange D i) c - glSig D c) ≤ 2`.
3. **Master OP-1 Unknotting-Number Induction Driver:**
   - `reach_glSig_bound`: given Reidemeister transport & invariance of `glSig` (`RMGLInvariant`),
     `D.Valid → Reach k D → ColoringValid D c → Int.natAbs (glSig D c) ≤ 2 * k`.
   - `not_unknotsIn_two_of_rm_invariant`: `RMGLInvariant → ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`.
-/

namespace OP1GoeritzBridge

open OP1Unknotting
open OP1Goeritz

/-! ## Section 1: Canonical Computable `glSig` and Exact Evaluations on `trivial`, `D71`, `D71bar` -/

/-- Canonical computable Gordon–Litherland signature `σ(G̃(D, c)) - μ(D, c)` using
    `SylvesterSEquiv.matSig` on the unreduced Black-face Goeritz matrix. -/
def glSig (D : Diagram) (c : HalfEdge → Bool) : Int :=
  SylvesterSEquiv.matSig (blackFacesOf D c).length (goeritzMatrix D c) - muTotal D c

theorem op1_sumTo_eq (f : Nat → Int) : ∀ n, OP1Goeritz.sumTo n f = SylvesterSEquiv.sumTo n f
  | 0 => rfl
  | n + 1 => by
    show OP1Goeritz.sumTo n f + f n = SylvesterSEquiv.sumTo n f + f n
    rw [op1_sumTo_eq f n]

theorem op1_matMul_eq (n : Nat) (A B : OP1Goeritz.Mat) (i j : Nat) :
    OP1Goeritz.matMul n A B i j = SylvesterSEquiv.mmul n A B i j :=
  op1_sumTo_eq _ n

theorem op1_matCong_eq (n : Nat) (P A : OP1Goeritz.Mat) (i j : Nat) :
    OP1Goeritz.matCong n P A i j = SylvesterSEquiv.cong n P A i j := by
  unfold OP1Goeritz.matCong SylvesterSEquiv.cong
  have h1 : OP1Goeritz.matMul n (OP1Goeritz.matMul n P A) (OP1Goeritz.matTrans P) i j =
      SylvesterSEquiv.mmul n (SylvesterSEquiv.mmul n P A) (SylvesterSEquiv.tr P) i j := by
    rw [op1_matMul_eq]
    exact SylvesterSEquiv.sumTo_congr _ _ n (fun k _ => by
      show OP1Goeritz.matMul n P A i k * P j k = SylvesterSEquiv.mmul n P A i k * P j k
      rw [op1_matMul_eq])
  rw [h1, SylvesterSEquiv.mmul_assoc]

theorem op1_quasiInv_to_sylvester (n : Nat) (P Q : OP1Goeritz.Mat) (c : Int)
    (h : OP1Goeritz.QuasiInv n P Q c) : SylvesterSEquiv.QuasiInv n P Q c := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i hi j hj
    rw [← op1_matMul_eq]
    exact h.2.1 i j hi hj
  · intro i hi j hj
    rw [← op1_matMul_eq]
    exact h.2.2 i j hi hj

theorem op1_diag_to_sylvester (n : Nat) (A P : OP1Goeritz.Mat) (d : Nat → Int)
    (h : OP1Goeritz.Diagonalizes n A P d) : SylvesterSEquiv.Diagonalizes n A P d := by
  intro i hi j hj
  rw [← op1_matCong_eq]
  exact h i j hi hj

theorem op1_sigOf_eq (n : Nat) (d : Nat → Int) :
    OP1Goeritz.sigOf n d = SylvesterSEquiv.sigOf n d := by
  rw [SylvesterSEquiv.sigOf_eq_sum_sgn]
  unfold OP1Goeritz.sigOf
  rw [op1_sumTo_eq]
  exact SylvesterSEquiv.sumTo_congr _ _ n (fun i _ => by
    unfold OP1Goeritz.signInt SylvesterSEquiv.sgn
    by_cases hneg : d i < 0
    · rw [ite_eq_right (by omega), ite_eq_left hneg, ite_eq_left hneg]
    · by_cases hpos : 0 < d i
      · rw [ite_eq_left hpos, ite_eq_right hneg, ite_eq_left hpos]
      · rw [ite_eq_right hpos, ite_eq_right hneg, ite_eq_right hneg, ite_eq_right hpos])

/-- Exact bridge: any `OP1Goeritz` diagonalization computes `SylvesterSEquiv.matSig`. -/
theorem matSig_eq_goeritz_sigOf (n : Nat) (A P Q : OP1Goeritz.Mat) (c : Int) (d : Nat → Int)
    (hSym : SylvesterSEquiv.Sym n A)
    (hQI : OP1Goeritz.QuasiInv n P Q c)
    (hDiag : OP1Goeritz.Diagonalizes n A P d) :
    SylvesterSEquiv.matSig n A = OP1Goeritz.sigOf n d := by
  rw [SylvesterSEquiv.matSig_eq_of_diagForm n A P d hSym
      (SylvesterSEquiv.quasiInv_rowIndep n P Q c (op1_quasiInv_to_sylvester n P Q c hQI))
      (SylvesterSEquiv.diagForm_of_diagonalizes n A P d (op1_diag_to_sylvester n A P d hDiag)),
    op1_sigOf_eq]

theorem goeritzMatrix_sylvesterSym (D : Diagram) (c : HalfEdge → Bool) (n : Nat) :
    SylvesterSEquiv.Sym n (goeritzMatrix D c) :=
  fun i _ j _ => goeritzMatrix_symm D c i j

/-- `glSig trivial c = 0` for EVERY coloring `c`. -/
theorem glSig_trivial (c : HalfEdge → Bool) : glSig trivial c = 0 := by
  unfold glSig
  have hbf : (blackFacesOf trivial c).length = 0 := rfl
  have hmu : muTotal trivial c = 0 := rfl
  rw [hbf, hmu, SylvesterSEquiv.matSig_zero]
  rfl

/-- Exact signature `glSig D71 c71_B = -6` (2×2 matrix). -/
theorem glSig_D71_B : glSig D71 c71_B = -6 := by
  rcases D71_glSig_B with ⟨_, hlen, _, hqi, hdiag, hsig⟩
  unfold glSig
  rw [hlen, matSig_eq_goeritz_sigOf 2 _ _ _ _ _ (goeritzMatrix_sylvesterSym D71 c71_B 2) hqi hdiag]
  exact hsig

/-- Exact signature `glSig D71 c71_W = -6` (7×7 matrix). -/
theorem glSig_D71_W : glSig D71 c71_W = -6 := by
  rcases D71_glSig_W with ⟨_, hlen, _, hqi, hdiag, hsig⟩
  unfold glSig
  rw [hlen, matSig_eq_goeritz_sigOf 7 _ _ _ _ _ (goeritzMatrix_sylvesterSym D71 c71_W 7) hqi hdiag]
  exact hsig

/-- Exact signature `glSig D71bar c71bar_B = +6` (7×7 matrix). -/
theorem glSig_D71bar_B : glSig D71bar c71bar_B = 6 := by
  rcases D71bar_glSig_B with ⟨_, hlen, _, hqi, hdiag, hsig⟩
  unfold glSig
  rw [hlen, matSig_eq_goeritz_sigOf 7 _ _ _ _ _ (goeritzMatrix_sylvesterSym D71bar c71bar_B 7) hqi hdiag]
  exact hsig

/-- Exact signature `glSig D71bar c71bar_W = +6` (2×2 matrix). -/
theorem glSig_D71bar_W : glSig D71bar c71bar_W = 6 := by
  rcases D71bar_glSig_W with ⟨_, hlen, _, hqi, hdiag, hsig⟩
  unfold glSig
  rw [hlen, matSig_eq_goeritz_sigOf 2 _ _ _ _ _ (goeritzMatrix_sylvesterSym D71bar c71bar_W 2) hqi hdiag]
  exact hsig

/-! ## Section 2: Zero-Mathlib Finite List, `NoDup`, and Pigeonhole Toolkit -/

/-- Choice-free duplicate-free predicate on lists. -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ NoDup t

theorem contains_eq_true_iff_mem {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

theorem nodupNat_iff_noDup : ∀ l : List Nat, nodupNat l = true ↔ NoDup l
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | a :: t => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', NoDup]
    rw [nodupNat_iff_noDup t]
    constructor
    · rintro ⟨hc, ht⟩
      refine ⟨fun hm => ?_, ht⟩
      have h1 := (contains_eq_true_iff_mem t a).mpr hm
      rw [h1] at hc; cases hc
    · rintro ⟨hnm, ht⟩
      refine ⟨?_, ht⟩
      cases h : t.contains a
      · rfl
      · exact absurd ((contains_eq_true_iff_mem t a).mp h) hnm

private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: t => if x = a then t else x :: eraseOne a t

private theorem eraseOne_length_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => by cases h
  | x :: t, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]; rfl
    · rw [ite_eq_right hxa]
      have hat : a ∈ t := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      show (eraseOne a t).length + 1 + 1 = t.length + 1
      rw [eraseOne_length_of_mem a t hat]

private theorem mem_eraseOne_of_mem_ne {α : Type} [DecidableEq α] (a y : α) :
    ∀ l : List α, y ∈ l → y ≠ a → y ∈ eraseOne a l
  | [], h, _ => by cases h
  | x :: t, h, hne => by
    unfold eraseOne
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]
      cases h with
      | head => exact absurd hxa hne
      | tail _ hm => exact hm
    · rw [ite_eq_right hxa]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_eraseOne_of_mem_ne a y t hm hne)

private theorem mem_of_mem_eraseOne {α : Type} [DecidableEq α] (a y : α) :
    ∀ l : List α, y ∈ eraseOne a l → y ∈ l
  | [], h => by cases h
  | x :: t, h => by
    unfold eraseOne at h
    by_cases hxa : x = a
    · rw [ite_eq_left hxa] at h
      exact List.Mem.tail _ h
    · rw [ite_eq_right hxa] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_of_mem_eraseOne a y t hm)

private theorem noDup_eraseOne {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, NoDup l → NoDup (eraseOne a l)
  | [], _ => trivial
  | x :: t, ⟨hxt, ht⟩ => by
    unfold eraseOne
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]; exact ht
    · rw [ite_eq_right hxa]
      exact ⟨fun hm => hxt (mem_of_mem_eraseOne a x t hm), noDup_eraseOne a t ht⟩

/-- Finite pigeonhole length bound: a `NoDup` subset of `U` has length `≤ U.length`. -/
theorem noDup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l U : List α), NoDup l → (∀ x ∈ l, x ∈ U) → l.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, U, ⟨hat, ht⟩, hsub => by
    have haU : a ∈ U := hsub a (List.Mem.head _)
    have hlen := eraseOne_length_of_mem a U haU
    have hsub' : ∀ x ∈ t, x ∈ eraseOne a U := fun x hx =>
      mem_eraseOne_of_mem_ne a x U (hsub x (List.Mem.tail _ hx)) (fun e => hat (e ▸ hx))
    have ih := noDup_length_le_of_subset t (eraseOne a U) ht hsub'
    show t.length + 1 ≤ U.length
    omega

/-- Equal-length `NoDup` subset is an exact set equality. -/
theorem noDup_subset_eq_length_mem {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), NoDup l1 → l1.length = l2.length → (∀ x ∈ l1, x ∈ l2) → ∀ y ∈ l2, y ∈ l1
  | [], l2, _, hlen, _, y, hy => by
    cases l2 with
    | nil => cases hy
    | cons _ _ => cases hlen
  | a :: t, l2, ⟨hat, ht⟩, hlen, hsub, y, hy => by
    by_cases hya : y = a
    · rw [hya]; exact List.Mem.head _
    · have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
      have he := eraseOne_length_of_mem a l2 ha2
      have hlen' : t.length = (eraseOne a l2).length := by
        show t.length = (eraseOne a l2).length
        have : t.length + 1 = l2.length := hlen
        omega
      have hsub' : ∀ x ∈ t, x ∈ eraseOne a l2 := fun x hx =>
        mem_eraseOne_of_mem_ne a x l2 (hsub x (List.Mem.tail _ hx)) (fun e => hat (e ▸ hx))
      have hy' : y ∈ eraseOne a l2 := mem_eraseOne_of_mem_ne a y l2 hy hya
      exact List.Mem.tail _ (noDup_subset_eq_length_mem t (eraseOne a l2) ht hlen' hsub' y hy')

/-- Any list with `U.length < l.length` whose elements lie in `U` has a duplicate pair `i < j`. -/
theorem pigeonhole_dup_indices {α : Type} [DecidableEq α] :
    ∀ (l U : List α), (∀ x ∈ l, x ∈ U) → U.length < l.length →
      ∃ i j, i < j ∧ j < l.length ∧ l[i]? = l[j]?
  | [], _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | a :: t, U, hsub, hlt => by
    by_cases hat : a ∈ t
    · have hex : ∀ (xs : List α), a ∈ xs → ∃ k, k < xs.length ∧ xs[k]? = some a := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons b rest ih =>
          intro h
          cases h with
          | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
          | tail _ hm =>
            obtain ⟨k, hk, heq⟩ := ih hm
            exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩
      obtain ⟨k, hk, heq⟩ := hex t hat
      exact ⟨0, k + 1, Nat.zero_lt_succ k, Nat.succ_lt_succ hk, heq.symm⟩
    · have haU : a ∈ U := hsub a (List.Mem.head _)
      have he := eraseOne_length_of_mem a U haU
      have hsub' : ∀ x ∈ t, x ∈ eraseOne a U := fun x hx =>
        mem_eraseOne_of_mem_ne a x U (hsub x (List.Mem.tail _ hx)) (fun e => hat (e ▸ hx))
      have hlt' : (eraseOne a U).length < t.length := by
        have : t.length + 1 = (a :: t).length := rfl
        omega
      obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_dup_indices t (eraseOne a U) hsub' hlt'
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, heq⟩

private theorem getElem?_map_range {α : Type} (f : Nat → α) (m k : Nat) (hk : k < m) :
    ((List.range m).map f)[k]? = some (f k) := by
  simp [List.getElem?_map, List.getElem?_range hk]

/-- Any two-sided bijection between `{0, ..., m - 1}` and `{0, ..., n - 1}` forces `m = n`. -/
theorem bijection_length_eq (m n : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i < m → f i < n ∧ g (f i) = i)
    (hg : ∀ j, j < n → g j < m ∧ f (g j) = j) : m = n := by
  have hle : ∀ (a b : Nat) (φ ψ : Nat → Nat),
      (∀ i, i < a → φ i < b ∧ ψ (φ i) = i) → a ≤ b := by
    intro a b φ ψ hφ
    by_cases hgt : b < a
    · have hsub : ∀ x ∈ (List.range a).map φ, x ∈ List.range b := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact List.mem_range.mpr (hφ i (List.mem_range.mp hi)).1
      have hlen : (List.range b).length < ((List.range a).map φ).length := by
        simp [hgt]
      obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_dup_indices ((List.range a).map φ) (List.range b) hsub hlen
      have hj' : j < a := by simp at hj; exact hj
      have hi' : i < a := Nat.lt_trans hij hj'
      rw [getElem?_map_range φ a i hi', getElem?_map_range φ a j hj'] at heq
      have hfeq : φ i = φ j := Option.some.inj heq
      have hgi := (hφ i hi').2
      have hgj := (hφ j hj').2
      rw [hfeq] at hgi
      omega
    · omega
  have h1 := hle m n f g hf
  have h2 := hle n m g f hg
  omega

/-! ## Section 3: Validity Extraction & Rotation-System Bijectivity -/

theorem inArcs_length : ∀ xs : List Crossing, (inArcs xs).length = 2 * xs.length
  | [] => rfl
  | _ :: rest => by
    show (inArcs rest).length + 2 = 2 * (rest.length + 1)
    rw [inArcs_length rest]; omega

theorem outArcs_length : ∀ xs : List Crossing, (outArcs xs).length = 2 * xs.length
  | [] => rfl
  | _ :: rest => by
    show (outArcs rest).length + 2 = 2 * (rest.length + 1)
    rw [outArcs_length rest]; omega

theorem allHalfEdges_length : ∀ xs : List Crossing, (allHalfEdges xs).length = 4 * xs.length
  | [] => rfl
  | _ :: rest => by
    show (allHalfEdges rest).length + 4 = 4 * (rest.length + 1)
    rw [allHalfEdges_length rest]; omega

theorem valid_components (D : Diagram) (hne : D.xs ≠ []) (hV : D.Valid) :
    NoDup (inArcs D.xs) ∧
    NoDup (outArcs D.xs) ∧
    (∀ e, e ∈ inArcs D.xs → e ∈ outArcs D.xs) ∧
    (∀ x0 rest, D.xs = x0 :: rest →
      traceComponentLen D.xs x0.a (2 * D.xs.length + 1) x0.a 0 = 2 * D.xs.length) ∧
    faceCount D = D.xs.length + 2 := by
  rcases D with ⟨xs⟩
  cases xs with
  | nil => exact absurd rfl hne
  | cons x0 rest =>
    unfold Diagram.Valid Diagram.isValid at hV
    dsimp only at hV
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hV
    rcases hV with ⟨⟨⟨⟨hni, hno⟩, hall⟩, htr⟩, hfc⟩
    refine ⟨(nodupNat_iff_noDup _).mp hni, (nodupNat_iff_noDup _).mp hno, ?_, ?_, hfc⟩
    · intro e he
      exact (contains_eq_true_iff_mem _ e).mp (hall e he)
    · intro x0' rest' heq
      cases heq
      exact htr

theorem valid_inArcs_iff_outArcs (D : Diagram) (hV : D.Valid) (e : Nat) :
    e ∈ inArcs D.xs ↔ e ∈ outArcs D.xs := by
  cases hxs : D.xs with
  | nil => simp [inArcs, outArcs]
  | cons x0 rest =>
    have hne : D.xs ≠ [] := by rw [hxs]; intro h; cases h
    rcases valid_components D hne hV with ⟨hni, _, hsub, _, _⟩
    have hlen : (inArcs D.xs).length = (outArcs D.xs).length := by
      rw [inArcs_length, outArcs_length]
    rw [← hxs]
    exact ⟨hsub e, noDup_subset_eq_length_mem (inArcs D.xs) (outArcs D.xs) hni hlen hsub e⟩

theorem allHalfEdges_cons (x : Crossing) (rest : List Crossing) :
    allHalfEdges (x :: rest) =
      (ccwHalfEdges x).1 :: (ccwHalfEdges x).2.1 :: (ccwHalfEdges x).2.2.1 ::
      (ccwHalfEdges x).2.2.2 :: allHalfEdges rest := rfl

theorem mem_allHalfEdges_iff : ∀ (xs : List Crossing) (h : HalfEdge),
    h ∈ allHalfEdges xs ↔ (if h.2 then h.1 ∈ outArcs xs else h.1 ∈ inArcs xs)
  | [], ⟨e, b⟩ => by cases b <;> simp [allHalfEdges, inArcs, outArcs]
  | x :: rest, ⟨e, b⟩ => by
    have ih := mem_allHalfEdges_iff rest (e, b)
    rcases x with ⟨a, b0, c0, d0, pos⟩
    cases pos <;> cases b
    · simp only [allHalfEdges_cons, ccwHalfEdges, inArcs, outArcs, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, List.foldr_cons, List.mem_cons, Prod.mk.injEq,
        Bool.false_eq_true, ite_false, and_false, and_true, false_or] at ih ⊢
      rw [ih]
    · simp only [allHalfEdges_cons, ccwHalfEdges, inArcs, outArcs, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, List.foldr_cons, List.mem_cons, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
        and_false, and_true, false_or] at ih ⊢
      rw [ih]
    · simp only [allHalfEdges_cons, ccwHalfEdges, inArcs, outArcs, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, List.foldr_cons, List.mem_cons, Prod.mk.injEq,
        Bool.false_eq_true, ite_true, ite_false, and_false, and_true, false_or] at ih ⊢
      rw [ih]
    · simp only [allHalfEdges_cons, ccwHalfEdges, inArcs, outArcs, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, List.foldr_cons, List.mem_cons, Prod.mk.injEq,
        Bool.true_eq_false, ite_true, and_false, and_true, false_or] at ih ⊢
      rw [ih]
      constructor
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)

theorem mem_allHalfEdges_opp_iff (D : Diagram) (hV : D.Valid) (h : HalfEdge) :
    (h.1, !h.2) ∈ allHalfEdges D.xs ↔ h ∈ allHalfEdges D.xs := by
  rw [mem_allHalfEdges_iff, mem_allHalfEdges_iff]
  cases h.2
  · exact (valid_inArcs_iff_outArcs D hV h.1).symm
  · exact valid_inArcs_iff_outArcs D hV h.1

theorem crossingDistinctIO_of_noDup : ∀ (xs : List Crossing),
    NoDup (inArcs xs) → NoDup (outArcs xs) → ∀ x ∈ xs, CrossingDistinctIO x
  | [], _, _, _, hm => by cases hm
  | x :: rest, hni, hno, y, hm => by
    simp only [inArcs, outArcs, List.foldr_cons, NoDup, List.mem_cons] at hni hno
    cases hm with
    | head =>
      exact ⟨fun e => hni.1 (Or.inl e), fun e => hno.1 (Or.inl e)⟩
    | tail _ hmr =>
      exact crossingDistinctIO_of_noDup rest hni.2.2 hno.2.2 y hmr

theorem valid_crossingDistinctIO (D : Diagram) (hV : D.Valid) (x : Crossing) (hx : x ∈ D.xs) :
    CrossingDistinctIO x := by
  cases hxs : D.xs with
  | nil => rw [hxs] at hx; cases hx
  | cons x0 rest =>
    have hne : D.xs ≠ [] := by rw [hxs]; intro h; cases h
    rcases valid_components D hne hV with ⟨hni, hno, _, _, _⟩
    exact crossingDistinctIO_of_noDup D.xs hni hno x hx

theorem noDup_allHalfEdges_of_noDup : ∀ (xs : List Crossing),
    NoDup (inArcs xs) → NoDup (outArcs xs) → NoDup (allHalfEdges xs)
  | [], _, _ => trivial
  | x :: rest, hni, hno => by
    have ih := noDup_allHalfEdges_of_noDup rest hni.2.2 hno.2.2
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos
    ·
      simp only [inArcs, outArcs, Crossing.inUnder, Crossing.inOver, Crossing.outUnder,
        Crossing.outOver, List.foldr_cons, NoDup, List.mem_cons, not_or,
        Bool.false_eq_true, ite_false] at hni hno
      rw [allHalfEdges_cons]
      simp only [ccwHalfEdges, NoDup, List.mem_cons, not_or,
        Bool.false_eq_true, ite_false, Prod.mk.injEq, and_false, and_true,
        mem_allHalfEdges_iff, ite_true]
      exact ⟨⟨hni.1.1, ⟨not_false, ⟨not_false, hni.1.2⟩⟩⟩,
             ⟨not_false, ⟨not_false, hni.2.1⟩⟩,
             ⟨hno.1.1, hno.1.2⟩,
             hno.2.1, ih⟩
    ·
      simp only [inArcs, outArcs, Crossing.inUnder, Crossing.inOver, Crossing.outUnder,
        Crossing.outOver, List.foldr_cons, NoDup, List.mem_cons, not_or,
        ite_true] at hni hno
      rw [allHalfEdges_cons]
      simp only [ccwHalfEdges, NoDup, List.mem_cons, not_or,
        ite_true, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
        mem_allHalfEdges_iff, ite_false]
      have hcb : b ≠ c := fun e => hno.1.1 e.symm
      exact ⟨⟨not_false, ⟨not_false, ⟨hni.1.1, hni.1.2⟩⟩⟩,
             ⟨hcb, ⟨not_false, hno.2.1⟩⟩,
             ⟨not_false, hno.1.2⟩,
             hni.2.1, ih⟩

theorem valid_nodup_allHalfEdges (D : Diagram) (hV : D.Valid) : NoDup (allHalfEdges D.xs) := by
  cases hxs : D.xs with
  | nil => simp [allHalfEdges, NoDup]
  | cons x0 rest =>
    have hne : D.xs ≠ [] := by rw [hxs]; intro h; cases h
    rcases valid_components D hne hV with ⟨hni, hno, _, _, _⟩
    rw [← hxs]
    exact noDup_allHalfEdges_of_noDup D.xs hni hno

private theorem he_beq_false_of_ne {h1 h2 : HalfEdge} (hne : h1 ≠ h2) : (h1 == h2) = false := by
  cases hq : (h1 == h2)
  · rfl
  · exact absurd (beq_iff_eq.mp hq) hne

private theorem mem_allHalfEdges_of_crossing_mem : ∀ (xs : List Crossing) (x : Crossing),
    x ∈ xs → ∀ h, (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
      h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) → h ∈ allHalfEdges xs
  | [], _, hx, _, _ => by cases hx
  | z :: zs, x, hx, h, hh => by
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
    cases hx with
    | head =>
      rcases hh with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    | tail _ hm => exact Or.inr (Or.inr (Or.inr (Or.inr (mem_allHalfEdges_of_crossing_mem zs x hm h hh))))

private theorem cwNextAtCrossing_some_iff (x : Crossing) (h : HalfEdge) :
    (cwNextAtCrossing x h).isSome = true ↔
      (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
       h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) := by
  unfold cwNextAtCrossing
  rcases hccw : ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
  dsimp only
  by_cases e0 : h = h0
  · subst e0; rw [he_beq_refl]; simp only [ite_true]
    exact ⟨fun _ => Or.inl trivial, fun _ => rfl⟩
  · rw [he_beq_false_of_ne e0]; simp only [Bool.false_eq_true, ite_false]
    by_cases e1 : h = h1
    · subst e1; rw [he_beq_refl]; simp only [ite_true]
      exact ⟨fun _ => Or.inr (Or.inl trivial), fun _ => rfl⟩
    · rw [he_beq_false_of_ne e1]; simp only [Bool.false_eq_true, ite_false]
      by_cases e2 : h = h2
      · subst e2; rw [he_beq_refl]; simp only [ite_true]
        exact ⟨fun _ => Or.inr (Or.inr (Or.inl trivial)), fun _ => rfl⟩
      · rw [he_beq_false_of_ne e2]; simp only [Bool.false_eq_true, ite_false]
        by_cases e3 : h = h3
        · subst e3; rw [he_beq_refl]; simp only [ite_true]
          exact ⟨fun _ => Or.inr (Or.inr (Or.inr trivial)), fun _ => rfl⟩
        · rw [he_beq_false_of_ne e3]; simp only [Bool.false_eq_true, ite_false]
          constructor
          · intro hnone; cases hnone
          · rintro (rfl | rfl | rfl | rfl)
            · exact absurd rfl e0
            · exact absurd rfl e1
            · exact absurd rfl e2
            · exact absurd rfl e3

private theorem cwNextAtCrossing_mem_self (x : Crossing) (h h' : HalfEdge)
    (hs : cwNextAtCrossing x h = some h') :
    (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
     h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) ∧
    (h' = (ccwHalfEdges x).1 ∨ h' = (ccwHalfEdges x).2.1 ∨
     h' = (ccwHalfEdges x).2.2.1 ∨ h' = (ccwHalfEdges x).2.2.2) := by
  refine ⟨(cwNextAtCrossing_some_iff x h).mp (by rw [hs]; rfl), ?_⟩
  unfold cwNextAtCrossing at hs
  rcases hccw : ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
  rw [hccw] at hs
  dsimp only at hs ⊢
  by_cases e0 : (h == h0) = true
  · rw [e0] at hs; cases hs; exact Or.inr (Or.inr (Or.inr rfl))
  · have b0 : (h == h0) = false := by cases hq : (h == h0); rfl; exact absurd hq e0
    rw [b0] at hs
    by_cases e1 : (h == h1) = true
    · rw [e1] at hs; cases hs; exact Or.inl rfl
    · have b1 : (h == h1) = false := by cases hq : (h == h1); rfl; exact absurd hq e1
      rw [b1] at hs
      by_cases e2 : (h == h2) = true
      · rw [e2] at hs; cases hs; exact Or.inr (Or.inl rfl)
      · have b2 : (h == h2) = false := by cases hq : (h == h2); rfl; exact absurd hq e2
        rw [b2] at hs
        by_cases e3 : (h == h3) = true
        · rw [e3] at hs; cases hs; exact Or.inr (Or.inr (Or.inl rfl))
        · have b3 : (h == h3) = false := by cases hq : (h == h3); rfl; exact absurd hq e3
          rw [b3] at hs; cases hs

private theorem cwNextAtCrossing_inj (x : Crossing) (hDist : CrossingDistinctIO x)
    (h1 h2 h' : HalfEdge)
    (hs1 : cwNextAtCrossing x h1 = some h') (hs2 : cwNextAtCrossing x h2 = some h') :
    h1 = h2 := by
  have h4dist : let (a0, a1, a2, a3) := ccwHalfEdges x
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
    rcases x with ⟨a, b, c, d, pos⟩
    cases pos
    · have hab : a ≠ b := hDist.1
      have hcd : c ≠ d := hDist.2
      simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ne_eq, Prod.mk.injEq,
        and_false, and_true, not_false_eq_true, hab, hcd, and_self]
    · have had : a ≠ d := hDist.1
      have hcb : c ≠ b := hDist.2
      have hbc : b ≠ c := fun e => hcb e.symm
      simp only [ccwHalfEdges, ite_true, ne_eq, Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, not_false_eq_true, had, hbc, and_self]
  unfold cwNextAtCrossing at hs1 hs2
  rcases hccw : ccwHalfEdges x with ⟨a0, a1, a2, a3⟩
  rw [hccw] at hs1 hs2 h4dist
  dsimp only at hs1 hs2 h4dist
  rcases h4dist with ⟨d01, d02, d03, d12, d13, d23⟩
  have hval : ∀ h, (if h == a0 then some a3 else if h == a1 then some a0
      else if h == a2 then some a1 else if h == a3 then some a2 else none) = some h' →
      (h = a0 ∧ h' = a3) ∨ (h = a1 ∧ h' = a0) ∨ (h = a2 ∧ h' = a1) ∨ (h = a3 ∧ h' = a2) := by
    intro h hs
    by_cases e0 : h = a0
    · subst e0; rw [he_beq_refl] at hs; simp only [ite_true, Option.some.injEq] at hs
      exact Or.inl ⟨rfl, hs.symm⟩
    · rw [he_beq_false_of_ne e0] at hs; simp only [Bool.false_eq_true, ite_false] at hs
      by_cases e1 : h = a1
      · subst e1; rw [he_beq_refl] at hs; simp only [ite_true, Option.some.injEq] at hs
        exact Or.inr (Or.inl ⟨rfl, hs.symm⟩)
      · rw [he_beq_false_of_ne e1] at hs; simp only [Bool.false_eq_true, ite_false] at hs
        by_cases e2 : h = a2
        · subst e2; rw [he_beq_refl] at hs; simp only [ite_true, Option.some.injEq] at hs
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hs.symm⟩))
        · rw [he_beq_false_of_ne e2] at hs; simp only [Bool.false_eq_true, ite_false] at hs
          by_cases e3 : h = a3
          · subst e3; rw [he_beq_refl] at hs; simp only [ite_true, Option.some.injEq] at hs
            exact Or.inr (Or.inr (Or.inr ⟨rfl, hs.symm⟩))
          · rw [he_beq_false_of_ne e3] at hs; simp only [Bool.false_eq_true, ite_false] at hs; cases hs
  rcases hval h1 hs1 with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
  rcases hval h2 hs2 with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
  try rfl
  all_goals
    exfalso; rw [e1] at e2
    first
      | exact d01 e2 | exact d01 e2.symm
      | exact d02 e2 | exact d02 e2.symm | exact d03 e2 | exact d03 e2.symm
      | exact d12 e2 | exact d12 e2.symm | exact d13 e2 | exact d13 e2.symm
      | exact d23 e2 | exact d23 e2.symm

theorem cwNextInList_at_crossing : ∀ (xs : List Crossing),
    NoDup (allHalfEdges xs) → ∀ x ∈ xs, ∀ h h',
      cwNextAtCrossing x h = some h' → cwNextInList xs h = some h'
  | [], _, _, hm, _, _, _ => by cases hm
  | y :: rest, hnd, x, hm, h, h', hs => by
    simp only [allHalfEdges, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd
    cases hm with
    | head =>
      simp only [cwNextInList, hs]
    | tail _ hmr =>
      simp only [cwNextInList]
      cases hy : cwNextAtCrossing y h with
      | some nxt =>
        exfalso
        have h1 := (cwNextAtCrossing_mem_self y h nxt hy).1
        have h2 := (cwNextAtCrossing_mem_self x h h' hs).1
        have hmem_rest : h ∈ allHalfEdges rest := by
          clear hnd hy hs
          induction rest with
          | nil => cases hmr
          | cons z zs ih =>
            simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
            cases hmr with
            | head =>
              rcases h2 with e | e | e | e
              · exact Or.inl e
              · exact Or.inr (Or.inl e)
              · exact Or.inr (Or.inr (Or.inl e))
              · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
            | tail _ hz => exact Or.inr (Or.inr (Or.inr (Or.inr (ih hz))))
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hnd.1.2.2.2 hmem_rest
        · exact hnd.2.1.2.2 hmem_rest
        · exact hnd.2.2.1.2 hmem_rest
        · exact hnd.2.2.2.1 hmem_rest
      | none =>
        exact cwNextInList_at_crossing rest hnd.2.2.2.2 x hmr h h' hs

theorem cwNextInList_total_mem : ∀ (xs : List Crossing) (h : HalfEdge),
    h ∈ allHalfEdges xs → ∃ h', h' ∈ allHalfEdges xs ∧ cwNextInList xs h = some h'
  | [], _, hm => by cases hm
  | y :: rest, h, hm => by
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons] at hm ⊢
    cases hy : cwNextAtCrossing y h with
    | some nxt =>
      have hnxt := (cwNextAtCrossing_mem_self y h nxt hy).2
      refine ⟨nxt, ?_, by simp [cwNextInList, hy]⟩
      rcases hnxt with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    | none =>
      have hnot : ¬ (h = (ccwHalfEdges y).1 ∨ h = (ccwHalfEdges y).2.1 ∨
          h = (ccwHalfEdges y).2.2.1 ∨ h = (ccwHalfEdges y).2.2.2) := by
        intro hc
        have := (cwNextAtCrossing_some_iff y h).mpr hc
        rw [hy] at this; cases this
      have hmr : h ∈ allHalfEdges rest := by
        rcases hm with e | e | e | e | hr
        · exact absurd (Or.inl e) hnot
        · exact absurd (Or.inr (Or.inl e)) hnot
        · exact absurd (Or.inr (Or.inr (Or.inl e))) hnot
        · exact absurd (Or.inr (Or.inr (Or.inr e))) hnot
        · exact hr
      obtain ⟨h', hh', hstep⟩ := cwNextInList_total_mem rest h hmr
      exact ⟨h', Or.inr (Or.inr (Or.inr (Or.inr hh'))), by simp [cwNextInList, hy, hstep]⟩

theorem cwNextInList_mem_of_some : ∀ (xs : List Crossing) (h h' : HalfEdge),
    cwNextInList xs h = some h' → h ∈ allHalfEdges xs ∧ h' ∈ allHalfEdges xs
  | [], _, _, hs => by cases hs
  | y :: rest, h, h', hs => by
    simp only [cwNextInList] at hs
    simp only [allHalfEdges, List.foldr_cons, List.mem_cons]
    cases hy : cwNextAtCrossing y h with
    | some nxt =>
      rw [hy] at hs; cases hs
      have hboth := cwNextAtCrossing_mem_self y h h' hy
      constructor
      · rcases hboth.1 with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · rcases hboth.2 with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    | none =>
      rw [hy] at hs
      have ih := cwNextInList_mem_of_some rest h h' hs
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ih.1))), Or.inr (Or.inr (Or.inr (Or.inr ih.2)))⟩

theorem cwNextInList_inj : ∀ (xs : List Crossing),
    NoDup (allHalfEdges xs) → (∀ x ∈ xs, CrossingDistinctIO x) →
    ∀ h1 h2 h', cwNextInList xs h1 = some h' → cwNextInList xs h2 = some h' → h1 = h2
  | [], _, _, _, _, _, hs1, _ => by cases hs1
  | y :: rest, hnd, hDist, h1, h2, h', hs1, hs2 => by
    simp only [allHalfEdges, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd
    simp only [cwNextInList] at hs1 hs2
    cases hy1 : cwNextAtCrossing y h1 with
    | some n1 =>
      rw [hy1] at hs1; cases hs1
      cases hy2 : cwNextAtCrossing y h2 with
      | some n2 =>
        rw [hy2] at hs2; cases hs2
        exact cwNextAtCrossing_inj y (hDist y (List.Mem.head _)) h1 h2 h' hy1 hy2
      | none =>
        rw [hy2] at hs2
        exfalso
        have hmem_rest := (cwNextInList_mem_of_some rest h2 h' hs2).2
        have hmem_y := (cwNextAtCrossing_mem_self y h1 h' hy1).2
        rcases hmem_y with rfl | rfl | rfl | rfl
        · exact hnd.1.2.2.2 hmem_rest
        · exact hnd.2.1.2.2 hmem_rest
        · exact hnd.2.2.1.2 hmem_rest
        · exact hnd.2.2.2.1 hmem_rest
    | none =>
      rw [hy1] at hs1
      cases hy2 : cwNextAtCrossing y h2 with
      | some n2 =>
        rw [hy2] at hs2; cases hs2
        exfalso
        have hmem_rest := (cwNextInList_mem_of_some rest h1 h' hs1).2
        have hmem_y := (cwNextAtCrossing_mem_self y h2 h' hy2).2
        rcases hmem_y with rfl | rfl | rfl | rfl
        · exact hnd.1.2.2.2 hmem_rest
        · exact hnd.2.1.2.2 hmem_rest
        · exact hnd.2.2.1.2 hmem_rest
        · exact hnd.2.2.2.1 hmem_rest
      | none =>
        rw [hy2] at hs2
        exact cwNextInList_inj rest hnd.2.2.2.2 (fun z hz => hDist z (List.Mem.tail _ hz)) h1 h2 h' hs1 hs2

/-- `faceStep D.xs` is a total injective map on `allHalfEdges D.xs` for every valid diagram `D`. -/
theorem valid_faceStep_total_inj (D : Diagram) (hV : D.Valid) :
    (∀ h ∈ allHalfEdges D.xs, ∃ h', h' ∈ allHalfEdges D.xs ∧ faceStep D.xs h = some h') ∧
    (∀ h1 h2 h', faceStep D.xs h1 = some h' → faceStep D.xs h2 = some h' → h1 = h2) := by
  refine ⟨?_, ?_⟩
  · intro h hm
    have hopp : (h.1, !h.2) ∈ allHalfEdges D.xs := (mem_allHalfEdges_opp_iff D hV h).mpr hm
    exact cwNextInList_total_mem D.xs (h.1, !h.2) hopp
  · intro h1 h2 h' hs1 hs2
    have heq := cwNextInList_inj D.xs (valid_nodup_allHalfEdges D hV)
      (valid_crossingDistinctIO D hV) (h1.1, !h1.2) (h2.1, !h2.2) h' hs1 hs2
    rcases h1 with ⟨e1, b1⟩
    rcases h2 with ⟨e2, b2⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hb⟩
    cases b1 <;> cases b2 <;> simp_all

/-- **Unconditional Crossing-Flip Color Alternation:**
    For EVERY valid diagram `D`, valid coloring `c`, and crossing `x ∈ D.xs`,
    `c (x.flip.a, false) = !(c (x.a, false))`. -/
theorem valid_flip_color_opp (D : Diagram) (hV : D.Valid) (c : HalfEdge → Bool)
    (hc : ColoringValid D c) (x : Crossing) (hx : x ∈ D.xs) :
    c (x.flip.a, false) = !(c (x.a, false)) := by
  have hnd := valid_nodup_allHalfEdges D hV
  have hDist := valid_crossingDistinctIO D hV x hx
  rcases x with ⟨a, b, c0, d, pos⟩
  cases pos
  ·
    have hbin : b ∈ inArcs D.xs := by
      have hm : (b, false) ∈ allHalfEdges D.xs :=
        mem_allHalfEdges_of_crossing_mem D.xs ⟨a, b, c0, d, false⟩ hx (b, false) (Or.inr (Or.inl rfl))
      exact (mem_allHalfEdges_iff D.xs (b, false)).mp hm
    have hbT : (b, true) ∈ allHalfEdges D.xs :=
      (mem_allHalfEdges_iff D.xs (b, true)).mpr ((valid_inArcs_iff_outArcs D hV b).mp hbin)
    have hcw : cwNextAtCrossing ⟨a, b, c0, d, false⟩ (b, false) = some (a, false) := by
      rw [cwNextAtCrossing_pos_false]
      have hba : b ≠ a := fun e => hDist.1 e.symm
      rw [he_beq_false_of_fst hba, he_beq_refl]; rfl
    have hfs : faceStep D.xs (b, true) = some (a, false) :=
      cwNextInList_at_crossing D.xs hnd _ hx (b, false) (a, false) hcw
    have hc1 : c (a, false) = c (b, true) := hc.1 (b, true) hbT (a, false) hfs
    have hc2 : c (b, true) = !(c (b, false)) := hc.2 b hbin
    rw [hc2] at hc1
    exact bool_flip_symm hc1
  ·
    have hain : a ∈ inArcs D.xs := by
      have hm : (a, false) ∈ allHalfEdges D.xs :=
        mem_allHalfEdges_of_crossing_mem D.xs ⟨a, b, c0, d, true⟩ hx (a, false) (Or.inl rfl)
      exact (mem_allHalfEdges_iff D.xs (a, false)).mp hm
    have haT : (a, true) ∈ allHalfEdges D.xs :=
      (mem_allHalfEdges_iff D.xs (a, true)).mpr ((valid_inArcs_iff_outArcs D hV a).mp hain)
    have hcw : cwNextAtCrossing ⟨a, b, c0, d, true⟩ (a, false) = some (d, false) := by
      rw [cwNextAtCrossing_pos_true, he_beq_refl]; rfl
    have hfs : faceStep D.xs (a, true) = some (d, false) :=
      cwNextInList_at_crossing D.xs hnd _ hx (a, false) (d, false) hcw
    have hc1 : c (d, false) = c (a, true) := hc.1 (a, true) haT (d, false) hfs
    have hc2 : c (a, true) = !(c (a, false)) := hc.2 a hain
    show c (d, false) = !(c (a, false))
    rw [hc1, hc2]

/-! ## Section 4: Finite Permutation Orbit Partition & `facesOf` / `blackFacesOf` Bijection -/

def iterOpt {α : Type} (step : α → Option α) : Nat → α → α
  | 0, x => x
  | k + 1, x =>
    match step x with
    | some y => iterOpt step k y
    | none => x

theorem iterOpt_add {α : Type} (step : α → Option α)
    (htot : ∀ x, ∃ y, step x = some y) :
    ∀ a b x, iterOpt step (a + b) x = iterOpt step b (iterOpt step a x)
  | 0, b, x => by simp [iterOpt]
  | a + 1, b, x => by
    rw [Nat.succ_add]
    obtain ⟨y, hy⟩ := htot x
    show (match step x with | some z => iterOpt step (a + b) z | none => x) =
      iterOpt step b (match step x with | some z => iterOpt step a z | none => x)
    rw [hy]
    exact iterOpt_add step htot a b y

theorem iterOpt_mem {α : Type} (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y) :
    ∀ k x, x ∈ U → iterOpt step k x ∈ U
  | 0, _, hx => hx
  | k + 1, x, hx => by
    obtain ⟨y, hyU, hy⟩ := hclosed x hx
    show (match step x with | some z => iterOpt step k z | none => x) ∈ U
    rw [hy]
    exact iterOpt_mem U step hclosed k y hyU

theorem iterOpt_add_mem {α : Type} (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y) :
    ∀ a b x, x ∈ U → iterOpt step (a + b) x = iterOpt step b (iterOpt step a x)
  | 0, _, _, _ => by simp [iterOpt]
  | a + 1, b, x, hx => by
    rw [Nat.succ_add]
    obtain ⟨y, hyU, hy⟩ := hclosed x hx
    show (match step x with | some z => iterOpt step (a + b) z | none => x) =
      iterOpt step b (match step x with | some z => iterOpt step a z | none => x)
    rw [hy]
    exact iterOpt_add_mem U step hclosed a b y hyU

theorem iterOpt_inj {α : Type} (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    (hinj : ∀ x1 x2 y, step x1 = some y → step x2 = some y → x1 = x2) :
    ∀ k x1 x2, x1 ∈ U → x2 ∈ U → iterOpt step k x1 = iterOpt step k x2 → x1 = x2
  | 0, _, _, _, _, heq => heq
  | k + 1, x1, x2, hx1, hx2, heq => by
    obtain ⟨y1, hy1U, hy1⟩ := hclosed x1 hx1
    obtain ⟨y2, hy2U, hy2⟩ := hclosed x2 hx2
    simp only [iterOpt, hy1, hy2] at heq
    have hy : y1 = y2 := iterOpt_inj U step hclosed hinj k y1 y2 hy1U hy2U heq
    subst hy
    exact hinj x1 x2 y1 hy1 hy2

/-- Every element of a finite set under a total injective endomap is periodic with period `1 ≤ p ≤ U.length`. -/
theorem iterOpt_periodic {α : Type} [DecidableEq α] (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    (hinj : ∀ x1 x2 y, step x1 = some y → step x2 = some y → x1 = x2)
    (x : α) (hx : x ∈ U) :
    ∃ p, 1 ≤ p ∧ p ≤ U.length ∧ iterOpt step p x = x := by
  let L := (List.range (U.length + 1)).map (fun k => iterOpt step k x)
  have hsub : ∀ z ∈ L, z ∈ U := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨k, _, rfl⟩
    exact iterOpt_mem U step hclosed k x hx
  have hlt : U.length < L.length := by simp [L]
  obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_dup_indices L U hsub hlt
  have hj' : j < U.length + 1 := by simp [L] at hj; exact hj
  have hi' : i < U.length + 1 := Nat.lt_trans hij hj'
  rw [getElem?_map_range _ (U.length + 1) i hi', getElem?_map_range _ (U.length + 1) j hj'] at heq
  have hit : iterOpt step i x = iterOpt step j x := Option.some.inj heq
  have hsplit : j = i + (j - i) := by omega
  rw [hsplit, iterOpt_add_mem U step hclosed i (j - i) x hx] at hit
  have hback : x = iterOpt step (j - i) x := by
    have h0 : iterOpt step i x = iterOpt step i (iterOpt step (j - i) x) := by
      rw [← iterOpt_add_mem U step hclosed (j - i) i x hx, Nat.add_comm (j - i) i,
        iterOpt_add_mem U step hclosed i (j - i) x hx, ← hit]
    exact iterOpt_inj U step hclosed hinj i x (iterOpt step (j - i) x) hx
      (iterOpt_mem U step hclosed (j - i) x hx) h0
  exact ⟨j - i, by omega, by omega, hback.symm⟩

/-- Constructive minimal period `1 ≤ p ≤ bound` (choice-free search!). -/
private def findMinPeriodAux {α : Type} [DecidableEq α] (step : α → Option α) (x : α) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, cur =>
    if iterOpt step cur x = x then some cur
    else findMinPeriodAux step x rem (cur + 1)

private theorem findMinPeriodAux_spec {α : Type} [DecidableEq α] (step : α → Option α) (x : α) :
    ∀ (rem cur : Nat),
      (∃ q, cur ≤ q ∧ q < cur + rem ∧ iterOpt step q x = x) →
      ∃ p, findMinPeriodAux step x rem cur = some p ∧ cur ≤ p ∧ p < cur + rem ∧
        iterOpt step p x = x ∧ ∀ j, cur ≤ j → j < p → iterOpt step j x ≠ x
  | 0, cur, ⟨q, h1, h2, _⟩ => False.elim (by omega)
  | rem + 1, cur, ⟨q, h1, h2, hq⟩ => by
    unfold findMinPeriodAux
    by_cases hc : iterOpt step cur x = x
    · rw [ite_eq_left hc]
      exact ⟨cur, rfl, Nat.le_refl _, by omega, hc, fun j hj1 hj2 => False.elim (by omega)⟩
    · rw [ite_eq_right hc]
      have hne : q ≠ cur := fun e => hc (e ▸ hq)
      have ih := findMinPeriodAux_spec step x rem (cur + 1) ⟨q, by omega, by omega, hq⟩
      rcases ih with ⟨p, hfp, hp1, hp2, hpx, hmin⟩
      refine ⟨p, hfp, by omega, by omega, hpx, fun j hj1 hj2 => ?_⟩
      by_cases hjc : j = cur
      · subst j; exact hc
      · exact hmin j (by omega) hj2

theorem iterOpt_min_period {α : Type} [DecidableEq α] (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    (hinj : ∀ x1 x2 y, step x1 = some y → step x2 = some y → x1 = x2)
    (x : α) (hx : x ∈ U) :
    ∃ p, 1 ≤ p ∧ p ≤ U.length ∧ iterOpt step p x = x ∧
      ∀ j, 1 ≤ j → j < p → iterOpt step j x ≠ x := by
  obtain ⟨q, hq1, hq2, hqx⟩ := iterOpt_periodic U step hclosed hinj x hx
  obtain ⟨p, _, hp1, hp2, hpx, hmin⟩ :=
    findMinPeriodAux_spec step x U.length 1 ⟨q, hq1, by omega, hqx⟩
  exact ⟨p, hp1, by omega, hpx, hmin⟩

theorem iterOpt_mod_period {α : Type} (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    (x : α) (hx : x ∈ U) (p : Nat) (_hp : 0 < p) (hpx : iterOpt step p x = x) :
    ∀ k, iterOpt step k x = iterOpt step (k % p) x := by
  intro k
  have hmul : ∀ q, iterOpt step (q * p) x = x := by
    intro q
    induction q with
    | zero => rw [Nat.zero_mul]; rfl
    | succ q ih =>
      rw [Nat.succ_mul, iterOpt_add_mem U step hclosed (q * p) p x hx, ih, hpx]
  have hdiv : k = (k / p) * p + k % p := by
    have := Nat.div_add_mod k p
    rw [Nat.mul_comm] at this
    exact this.symm
  have h0 : iterOpt step k x = iterOpt step ((k / p) * p + k % p) x :=
    congrArg (fun m => iterOpt step m x) hdiv
  rw [h0, iterOpt_add_mem U step hclosed ((k / p) * p) (k % p) x hx, hmul (k / p)]

def SameOrbit {α : Type} (step : α → Option α) (x y : α) : Prop :=
  ∃ k, iterOpt step k x = y

theorem sameOrbit_refl {α : Type} (step : α → Option α) (x : α) : SameOrbit step x x :=
  ⟨0, rfl⟩

theorem sameOrbit_trans {α : Type} (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    {x y z : α} (hx : x ∈ U) (h1 : SameOrbit step x y) (h2 : SameOrbit step y z) :
    SameOrbit step x z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k1 + k2, iterOpt_add_mem U step hclosed k1 k2 x hx⟩

theorem sameOrbit_symm {α : Type} [DecidableEq α] (U : List α) (step : α → Option α)
    (hclosed : ∀ x ∈ U, ∃ y ∈ U, step x = some y)
    (hinj : ∀ x1 x2 y, step x1 = some y → step x2 = some y → x1 = x2)
    {x y : α} (hx : x ∈ U) (hxy : SameOrbit step x y) : SameOrbit step y x := by
  obtain ⟨p, hp1, _, hpx⟩ := iterOpt_periodic U step hclosed hinj x hx
  rcases hxy with ⟨k, rfl⟩
  have hmod : iterOpt step k x = iterOpt step (k % p) x :=
    iterOpt_mod_period U step hclosed x hx p (by omega) hpx k
  have hlt : k % p < p := Nat.mod_lt k (by omega)
  refine ⟨p - k % p, ?_⟩
  rw [hmod, ← iterOpt_add_mem U step hclosed (k % p) (p - k % p) x hx,
    Nat.add_sub_cancel' (Nat.le_of_lt hlt), hpx]

/-- Exact characterization of `traceFaceAux` along a periodic orbit of length `p ≤ fuel`. -/
private theorem traceFaceAux_orbit_aux (xs : List Crossing) (U : List HalfEdge)
    (hclosed : ∀ h ∈ U, ∃ h' ∈ U, faceStep xs h = some h')
    (start : HalfEdge) (hstart : start ∈ U)
    (p : Nat) (hp : 1 ≤ p) (hper : iterOpt (faceStep xs) p start = start)
    (hmin : ∀ j, 1 ≤ j → j < p → iterOpt (faceStep xs) j start ≠ start) :
    ∀ (rem d : Nat) (fuel : Nat) (acc : List HalfEdge),
      1 ≤ rem →
      d + rem = p →
      rem ≤ fuel →
      (∀ z, z ∈ acc ↔ ∃ j, j ≤ d ∧ iterOpt (faceStep xs) j start = z) →
      ∀ z, z ∈ traceFaceAux xs start fuel (iterOpt (faceStep xs) d start) acc ↔
        ∃ j, j < p ∧ iterOpt (faceStep xs) j start = z
  | 0, _, _, _, hrem, _, _, _ => by omega
  | 1, d, 0, _, _, _, hfuel, _ => by omega
  | 1, d, fuel + 1, acc, _, hsum, _, hacc => by
    have hd : d + 1 = p := by omega
    have hcurU := iterOpt_mem U (faceStep xs) hclosed d start hstart
    obtain ⟨nxt, _, hstep⟩ := hclosed (iterOpt (faceStep xs) d start) hcurU
    have hnxt_eq : nxt = start := by
      have h1 : iterOpt (faceStep xs) (d + 1) start = nxt := by
        rw [iterOpt_add_mem U (faceStep xs) hclosed d 1 start hstart]
        unfold iterOpt
        rw [hstep]
        rfl
      rw [hd, hper] at h1
      exact h1.symm
    intro z
    unfold traceFaceAux
    rw [hstep, hnxt_eq]
    dsimp only
    rw [he_beq_refl]
    simp only [ite_true]
    rw [hacc z]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  | rem + 2, d, 0, _, _, _, hfuel, _ => by omega
  | rem + 2, d, fuel + 1, acc, _, hsum, hfuel, hacc => by
    have hcurU := iterOpt_mem U (faceStep xs) hclosed d start hstart
    obtain ⟨nxt, _, hstep⟩ := hclosed (iterOpt (faceStep xs) d start) hcurU
    have hnxt_eq : nxt = iterOpt (faceStep xs) (d + 1) start := by
      rw [iterOpt_add_mem U (faceStep xs) hclosed d 1 start hstart]
      unfold iterOpt
      rw [hstep]
      rfl
    have hne : nxt ≠ start := by
      rw [hnxt_eq]
      exact hmin (d + 1) (by omega) (by omega)
    have hbeq : (nxt == start) = false := he_beq_false_of_ne hne
    intro z
    unfold traceFaceAux
    rw [hstep]
    dsimp only
    rw [hbeq]
    simp only [Bool.false_eq_true, ite_false]
    rw [hnxt_eq]
    have hacc' : ∀ w, w ∈ iterOpt (faceStep xs) (d + 1) start :: acc ↔
        ∃ j, j ≤ d + 1 ∧ iterOpt (faceStep xs) j start = w := by
      intro w
      rw [List.mem_cons, hacc w]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨d + 1, Nat.le_refl _, rfl⟩
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases ej : j = d + 1
        · subst j; exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, rfl⟩
    exact traceFaceAux_orbit_aux xs U hclosed start hstart p hp hper hmin (rem + 1) (d + 1) fuel
      (iterOpt (faceStep xs) (d + 1) start :: acc) (by omega) (by omega) (by omega) hacc' z

theorem traceFaceAux_eq_sameOrbit (xs : List Crossing) (U : List HalfEdge)
    (hclosed : ∀ h ∈ U, ∃ h' ∈ U, faceStep xs h = some h')
    (hinj : ∀ h1 h2 h', faceStep xs h1 = some h' → faceStep xs h2 = some h' → h1 = h2)
    (fuel : Nat) (hfuel : U.length ≤ fuel)
    (start : HalfEdge) (hstart : start ∈ U) :
    (traceFaceAux xs start fuel start [start] ≠ []) ∧
    (∀ z, z ∈ traceFaceAux xs start fuel start [start] ↔ SameOrbit (faceStep xs) start z) := by
  obtain ⟨p, hp1, hpU, hper, hmin⟩ := iterOpt_min_period U (faceStep xs) hclosed hinj start hstart
  have hacc0 : ∀ z, z ∈ ([start] : List HalfEdge) ↔ ∃ j, j ≤ 0 ∧ iterOpt (faceStep xs) j start = z := by
    intro z
    simp only [List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, rfl⟩
    · rintro ⟨j, rfl, rfl⟩; rfl
  have hchar : ∀ z, z ∈ traceFaceAux xs start fuel start [start] ↔
      ∃ j, j < p ∧ iterOpt (faceStep xs) j start = z :=
    traceFaceAux_orbit_aux xs U hclosed start hstart p hp1 hper hmin p 0 fuel [start]
      hp1 (Nat.zero_add p) (Nat.le_trans hpU hfuel) hacc0
  have hmem_self : start ∈ traceFaceAux xs start fuel start [start] :=
    (hchar start).mpr ⟨0, by omega, rfl⟩
  refine ⟨(fun hnil => by rw [hnil] at hmem_self; cases hmem_self), (fun z => ?_)⟩
  rw [hchar z]
  constructor
  · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % p, Nat.mod_lt k (by omega),
      (iterOpt_mod_period U (faceStep xs) hclosed start hstart p (by omega) hper k).symm⟩

/-- `countFacesAux` equals `(collectFacesAux ...).length` on identical inputs. -/
theorem countFacesAux_eq_collectFacesAux_length (xs : List Crossing) (fuel : Nat) :
    ∀ (todo vis : List HalfEdge) (acc : List (List HalfEdge)),
      countFacesAux xs fuel todo vis acc.length = (collectFacesAux xs fuel todo vis acc).length
  | [], _, acc => by simp [countFacesAux, collectFacesAux]
  | h :: rest, vis, acc => by
    unfold countFacesAux collectFacesAux
    cases vis.contains h
    · exact countFacesAux_eq_collectFacesAux_length xs fuel rest
        (traceFaceAux xs h fuel h [h] ++ vis) (traceFaceAux xs h fuel h [h] :: acc)
    · exact countFacesAux_eq_collectFacesAux_length xs fuel rest vis acc

theorem faceCount_eq_facesOf_length (D : Diagram) : faceCount D = (facesOf D).length :=
  countFacesAux_eq_collectFacesAux_length D.xs ((allHalfEdges D.xs).length + 1) (allHalfEdges D.xs) [] []

/-- Orbit-partition invariant of `collectFacesAux`: every output cycle is a nonempty exact orbit
    of some `h0 ∈ U`, distinct cycles are pairwise disjoint, and every `z ∈ covered` is covered. -/
def OrbitPartition (step : HalfEdge → Option HalfEdge) (U : List HalfEdge)
    (fs : List (List HalfEdge)) (covered : List HalfEdge) : Prop :=
  (∀ f ∈ fs, ∃ h0 ∈ U, f ≠ [] ∧ (∀ z, z ∈ f ↔ SameOrbit step h0 z)) ∧
  (∀ f1 f2, ∀ (i1 i2 : Nat), fs[i1]? = some f1 → fs[i2]? = some f2 → i1 ≠ i2 →
    ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) ∧
  (∀ z ∈ covered, ∃ f ∈ fs, z ∈ f)

private theorem orbitPartition_reverse (step : HalfEdge → Option HalfEdge) (U : List HalfEdge)
    (fs : List (List HalfEdge)) (cov : List HalfEdge)
    (h : OrbitPartition step U fs cov) : OrbitPartition step U fs.reverse cov := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨fun f hf => h1 f (List.mem_reverse.mp hf), ?_, ?_⟩
  · intro f1 f2 i1 i2 hg1 hg2 hne z ⟨hz1, hz2⟩
    have hi1 : i1 < fs.length := by
      have : i1 < fs.reverse.length := by
        cases hlt : decide (i1 < fs.reverse.length)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hg1; cases hg1
        · exact of_decide_eq_true hlt
      simpa using this
    have hi2 : i2 < fs.length := by
      have : i2 < fs.reverse.length := by
        cases hlt : decide (i2 < fs.reverse.length)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hlt))] at hg2; cases hg2
        · exact of_decide_eq_true hlt
      simpa using this
    rw [List.getElem?_reverse (by omega)] at hg1
    rw [List.getElem?_reverse (by omega)] at hg2
    exact h2 f1 f2 (fs.length - 1 - i1) (fs.length - 1 - i2) hg1 hg2 (by omega) z ⟨hz1, hz2⟩
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := h3 z hz
    exact ⟨f, List.mem_reverse.mpr hf, hzf⟩

private theorem collectFacesAux_orbitPartition (xs : List Crossing) (U : List HalfEdge)
    (hclosed : ∀ h ∈ U, ∃ h' ∈ U, faceStep xs h = some h')
    (hinj : ∀ h1 h2 h', faceStep xs h1 = some h' → faceStep xs h2 = some h' → h1 = h2)
    (fuel : Nat) (hfuel : U.length ≤ fuel) :
    ∀ (todo vis : List HalfEdge) (acc : List (List HalfEdge)),
      (∀ h ∈ todo, h ∈ U) →
      (∀ z, z ∈ vis ↔ ∃ f ∈ acc, z ∈ f) →
      OrbitPartition (faceStep xs) U acc vis →
      OrbitPartition (faceStep xs) U (collectFacesAux xs fuel todo vis acc) (todo ++ vis)
  | [], vis, acc, _, _, hpart => by
    simpa [collectFacesAux] using orbitPartition_reverse (faceStep xs) U acc vis hpart
  | h :: rest, vis, acc, htodo, hvis_iff, hpart => by
    unfold collectFacesAux
    have hhU : h ∈ U := htodo h (List.Mem.head _)
    have hrestU : ∀ x ∈ rest, x ∈ U := fun x hx => htodo x (List.Mem.tail _ hx)
    cases hvis : vis.contains h with
    | true =>
      have hmem : h ∈ vis := (contains_eq_true_iff_mem vis h).mp hvis
      have ih := collectFacesAux_orbitPartition xs U hclosed hinj fuel hfuel rest vis acc hrestU hvis_iff hpart
      refine ⟨ih.1, ih.2.1, fun z hz => ?_⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with heq | hr | hv
      · rw [heq]; exact ih.2.2 h (List.mem_append.mpr (Or.inr hmem))
      · exact ih.2.2 z (List.mem_append.mpr (Or.inl hr))
      · exact ih.2.2 z (List.mem_append.mpr (Or.inr hv))
    | false =>
      have hnotmem : h ∉ vis := fun hm => by
        have := (contains_eq_true_iff_mem vis h).mpr hm
        rw [this] at hvis; cases hvis
      let cyc := traceFaceAux xs h fuel h [h]
      have hcyc := traceFaceAux_eq_sameOrbit xs U hclosed hinj fuel hfuel h hhU
      have hdisj_cyc : ∀ f ∈ acc, ∀ z, ¬ (z ∈ cyc ∧ z ∈ f) := by
        intro f hf z ⟨hzc, hzf⟩
        obtain ⟨h0, hh0U, _, hfchar⟩ := hpart.1 f hf
        have h1 : SameOrbit (faceStep xs) h z := (hcyc.2 z).mp hzc
        have h2 : SameOrbit (faceStep xs) h0 z := (hfchar z).mp hzf
        have h3 : SameOrbit (faceStep xs) h0 h :=
          sameOrbit_trans U (faceStep xs) hclosed hh0U h2
            (sameOrbit_symm U (faceStep xs) hclosed hinj hhU h1)
        have hinf : h ∈ f := (hfchar h).mpr h3
        exact hnotmem ((hvis_iff h).mpr ⟨f, hf, hinf⟩)
      have hvis_iff' : ∀ z, z ∈ cyc ++ vis ↔ ∃ f ∈ cyc :: acc, z ∈ f := by
        intro z
        rw [List.mem_append, hvis_iff z]
        constructor
        · rintro (hzc | ⟨f, hf, hzf⟩)
          · exact ⟨cyc, List.Mem.head _, hzc⟩
          · exact ⟨f, List.Mem.tail _ hf, hzf⟩
        · rintro ⟨f, hf, hzf⟩
          cases hf with
          | head => exact Or.inl hzf
          | tail _ hfa => exact Or.inr ⟨f, hfa, hzf⟩
      have hpart' : OrbitPartition (faceStep xs) U (cyc :: acc) (cyc ++ vis) := by
        refine ⟨?_, ?_, fun z hz => (hvis_iff' z).mp hz⟩
        · intro f hf
          cases hf with
          | head => exact ⟨h, hhU, hcyc.1, hcyc.2⟩
          | tail _ hfa => exact hpart.1 f hfa
        · intro f1 f2 i1 i2 hg1 hg2 hne z ⟨hz1, hz2⟩
          cases i1 with
          | zero =>
            cases i2 with
            | zero => exact absurd rfl hne
            | succ j2 =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hg1
              simp only [List.getElem?_cons_succ] at hg2
              subst hg1
              have hf2 : f2 ∈ acc := by
                have hlt : j2 < acc.length := by
                  cases hc : decide (j2 < acc.length)
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hg2; cases hg2
                  · exact of_decide_eq_true hc
                rw [List.getElem?_eq_getElem hlt] at hg2
                cases hg2; exact List.getElem_mem hlt
              exact hdisj_cyc f2 hf2 z ⟨hz1, hz2⟩
          | succ j1 =>
            cases i2 with
            | zero =>
              simp only [List.getElem?_cons_succ] at hg1
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hg2
              subst hg2
              have hf1 : f1 ∈ acc := by
                have hlt : j1 < acc.length := by
                  cases hc : decide (j1 < acc.length)
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hg1; cases hg1
                  · exact of_decide_eq_true hc
                rw [List.getElem?_eq_getElem hlt] at hg1
                cases hg1; exact List.getElem_mem hlt
              exact hdisj_cyc f1 hf1 z ⟨hz2, hz1⟩
            | succ j2 =>
              simp only [List.getElem?_cons_succ] at hg1 hg2
              exact hpart.2.1 f1 f2 j1 j2 hg1 hg2 (fun e => hne (congrArg Nat.succ e)) z ⟨hz1, hz2⟩
      have ih := collectFacesAux_orbitPartition xs U hclosed hinj fuel hfuel rest (cyc ++ vis) (cyc :: acc)
        hrestU hvis_iff' hpart'
      refine ⟨ih.1, ih.2.1, fun z hz => ?_⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with heq | hr | hv
      · rw [heq]; exact ih.2.2 h (List.mem_append.mpr (Or.inr (List.mem_append.mpr
          (Or.inl ((hcyc.2 h).mpr (sameOrbit_refl _ h))))))
      · exact ih.2.2 z (List.mem_append.mpr (Or.inl hr))
      · exact ih.2.2 z (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hv))))

theorem facesOf_orbitPartition (D : Diagram) (hV : D.Valid) :
    OrbitPartition (faceStep D.xs) (allHalfEdges D.xs) (facesOf D) (allHalfEdges D.xs) := by
  have hfs := valid_faceStep_total_inj D hV
  have h0 : OrbitPartition (faceStep D.xs) (allHalfEdges D.xs) [] [] :=
    ⟨(fun _ h => by cases h), (fun _ _ _ _ hg => by cases hg), (fun _ h => by cases h)⟩
  have hv0 : ∀ z, z ∈ ([] : List HalfEdge) ↔ ∃ f ∈ ([] : List (List HalfEdge)), z ∈ f := by
    intro z; simp
  have h := collectFacesAux_orbitPartition D.xs (allHalfEdges D.xs) hfs.1 hfs.2
    ((allHalfEdges D.xs).length + 1) (Nat.le_succ _) (allHalfEdges D.xs) [] [] (fun _ hz => hz) hv0 h0
  simpa [facesOf] using h

theorem facesOf_crossingChange_orbitPartition (D : Diagram) (hV : D.Valid) (i : Nat) :
    OrbitPartition (faceStep D.xs) (allHalfEdges D.xs) (facesOf (crossingChange D i)) (allHalfEdges D.xs) := by
  have hDist : ∀ x, D.xs[i]? = some x → CrossingDistinctIO x := by
    intro x hget
    have hlt : i < D.xs.length := by
      cases hc : decide (i < D.xs.length)
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hget; cases hget
      · exact of_decide_eq_true hc
    rw [List.getElem?_eq_getElem hlt] at hget
    cases hget
    exact valid_crossingDistinctIO D hV _ (List.getElem_mem hlt)
  have hstep_eq : faceStep (crossingChange D i).xs = faceStep D.xs := by
    funext h; exact crossingChange_preserves_faceStep D i h hDist
  have hmem_iff : ∀ h, h ∈ allHalfEdges (crossingChange D i).xs ↔ h ∈ allHalfEdges D.xs := by
    intro h
    unfold crossingChange
    cases hget : D.xs[i]? with
    | none => exact Iff.rfl
    | some x => exact mem_allHalfEdges_set_flip D.xs i x h hget
  have hlen_eq : (allHalfEdges (crossingChange D i).xs).length = (allHalfEdges D.xs).length := by
    rw [allHalfEdges_length, allHalfEdges_length]
    unfold crossingChange
    cases D.xs[i]? with
    | none => rfl
    | some x => simp
  have hfs := valid_faceStep_total_inj D hV
  have hclosed' : ∀ h ∈ allHalfEdges D.xs, ∃ h' ∈ allHalfEdges D.xs,
      faceStep (crossingChange D i).xs h = some h' := by
    rw [hstep_eq]; exact hfs.1
  have hinj' : ∀ h1 h2 h', faceStep (crossingChange D i).xs h1 = some h' →
      faceStep (crossingChange D i).xs h2 = some h' → h1 = h2 := by
    rw [hstep_eq]; exact hfs.2
  have h0 : OrbitPartition (faceStep (crossingChange D i).xs) (allHalfEdges D.xs) [] [] :=
    ⟨(fun _ h => by cases h), (fun _ _ _ _ hg => by cases hg), (fun _ h => by cases h)⟩
  have hv0 : ∀ z, z ∈ ([] : List HalfEdge) ↔ ∃ f ∈ ([] : List (List HalfEdge)), z ∈ f := by
    intro z; simp
  have h := collectFacesAux_orbitPartition (crossingChange D i).xs (allHalfEdges D.xs)
    hclosed' hinj' ((allHalfEdges (crossingChange D i).xs).length + 1)
    (by rw [hlen_eq]; exact Nat.le_succ _) (allHalfEdges (crossingChange D i).xs) [] []
    (fun z hz => (hmem_iff z).mp hz) hv0 h0
  rw [hstep_eq] at h
  refine ⟨h.1, h.2.1, fun z hz => h.2.2 z (List.mem_append.mpr (Or.inl ((hmem_iff z).mpr hz)))⟩

/-- Lookup lemma for `findFaceIdxAux` on pairwise-disjoint face lists. -/
private theorem findFaceIdxAux_spec (h : HalfEdge) :
    ∀ (fs : List (List HalfEdge)) (base : Nat),
      (∀ f1 f2 (i1 i2 : Nat), fs[i1]? = some f1 → fs[i2]? = some f2 → i1 ≠ i2 →
        ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) →
      ∀ (k : Nat) f, fs[k]? = some f → h ∈ f → findFaceIdxAux h fs base = base + k
  | [], _, _, _, _, hg, _ => by cases hg
  | f0 :: rest, base, hdisj, k, f, hg, hmem => by
    unfold findFaceIdxAux
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      rw [(contains_eq_true_iff_mem f0 h).mpr hmem]
      simp only [ite_true]
      exact (Nat.add_zero base).symm
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hg
      have hnot : f0.contains h = false := by
        cases hc : f0.contains h
        · rfl
        · exfalso
          exact hdisj f0 f 0 (k' + 1) rfl hg (Nat.zero_ne_add_one k') h
            ⟨(contains_eq_true_iff_mem f0 h).mp hc, hmem⟩
      rw [hnot]
      simp only [Bool.false_eq_true, ite_false]
      have hdisj' : ∀ f1 f2 (i1 i2 : Nat), rest[i1]? = some f1 → rest[i2]? = some f2 → i1 ≠ i2 →
          ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2) := fun f1 f2 i1 i2 hg1 hg2 hne =>
        hdisj f1 f2 (i1 + 1) (i2 + 1) hg1 hg2 (fun e => hne (Nat.succ.inj e))
      rw [findFaceIdxAux_spec h rest (base + 1) hdisj' k' f hg hmem]
      omega

theorem blackFaceIdx_eq_of_mem (fs : List (List HalfEdge))
    (hdisj : ∀ f1 f2 (i1 i2 : Nat), fs[i1]? = some f1 → fs[i2]? = some f2 → i1 ≠ i2 →
      ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2))
    (k : Nat) (f : List HalfEdge) (hg : fs[k]? = some f) (h : HalfEdge) (hmem : h ∈ f) :
    blackFaceIdx fs h = k := by
  unfold blackFaceIdx
  rw [findFaceIdxAux_spec h fs 0 hdisj k f hg hmem, Nat.zero_add]

/-- Any two `OrbitPartition`s of the same `step` and `U` covering the same set `S` have a
    canonical explicit two-sided bijection between their indices. -/
theorem orbitPartition_bijection (step : HalfEdge → Option HalfEdge) (U : List HalfEdge)
    (fs1 fs2 : List (List HalfEdge)) (S : HalfEdge → Prop)
    (h1 : (∀ f ∈ fs1, ∃ h0 ∈ U, f ≠ [] ∧ S h0 ∧ (∀ z, z ∈ f ↔ SameOrbit step h0 z)) ∧
          (∀ f1 f2 (i1 i2 : Nat), fs1[i1]? = some f1 → fs1[i2]? = some f2 → i1 ≠ i2 →
            ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) ∧
          (∀ z ∈ U, S z → ∃ f ∈ fs1, z ∈ f))
    (h2 : (∀ f ∈ fs2, ∃ h0 ∈ U, f ≠ [] ∧ S h0 ∧ (∀ z, z ∈ f ↔ SameOrbit step h0 z)) ∧
          (∀ f1 f2 (i1 i2 : Nat), fs2[i1]? = some f1 → fs2[i2]? = some f2 → i1 ≠ i2 →
            ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) ∧
          (∀ z ∈ U, S z → ∃ f ∈ fs2, z ∈ f))
    (hclosed : ∀ h ∈ U, ∃ h' ∈ U, step h = some h')
    (hinj : ∀ h1 h2 h', step h1 = some h' → step h2 = some h' → h1 = h2)
    (hS_inv : ∀ x y, x ∈ U → SameOrbit step x y → (S x ↔ S y)) :
    let fMap : Nat → Nat := fun j =>
      match fs1[j]? with | some (h :: _) => blackFaceIdx fs2 h | _ => j
    let gMap : Nat → Nat := fun j' =>
      match fs2[j']? with | some (h :: _) => blackFaceIdx fs1 h | _ => j'
    fs1.length = fs2.length ∧
    (∀ j, j < fs1.length → fMap j < fs2.length ∧ gMap (fMap j) = j) ∧
    (∀ j', j' < fs2.length → gMap j' < fs1.length ∧ fMap (gMap j') = j') ∧
    (∀ h ∈ U, S h → blackFaceIdx fs1 h < fs1.length ∧ blackFaceIdx fs2 h = fMap (blackFaceIdx fs1 h)) := by
  intro fMap gMap
  have hmem_idx : ∀ (fs : List (List HalfEdge)) (f : List HalfEdge),
      f ∈ fs → ∃ k, k < fs.length ∧ fs[k]? = some f := by
    intro fs f hf
    induction fs with
    | nil => cases hf
    | cons a t ih =>
      cases hf with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ hm =>
        obtain ⟨k, hk, hg⟩ := ih hm
        exact ⟨k + 1, Nat.succ_lt_succ hk, hg⟩
  have hstep_fwd : ∀ j, j < fs1.length →
      ∃ f1 f2, fs1[j]? = some f1 ∧ fs2[fMap j]? = some f2 ∧
        fMap j < fs2.length ∧ (∀ z, z ∈ f1 ↔ z ∈ f2) := by
    intro j hj
    have hg1 : fs1[j]? = some fs1[j] := List.getElem?_eq_getElem hj
    have hf1_mem : fs1[j] ∈ fs1 := List.getElem_mem hj
    obtain ⟨h0, hh0U, hne1, hSh0, hchar1⟩ := h1.1 fs1[j] hf1_mem
    cases hcons : fs1[j] with
    | nil => exact absurd hcons hne1
    | cons hd tl =>
      have hhd_in : hd ∈ fs1[j] := by rw [hcons]; exact List.Mem.head _
      have horb0 : SameOrbit step h0 hd := (hchar1 hd).mp hhd_in
      have hhdU : hd ∈ U := by rcases horb0 with ⟨k, rfl⟩; exact iterOpt_mem U step hclosed k h0 hh0U
      have hShd : S hd := (hS_inv h0 hd hh0U horb0).mp hSh0
      obtain ⟨f2, hf2_mem, hhd_in2⟩ := h2.2.2 hd hhdU hShd
      obtain ⟨k2, hk2, hg2⟩ := hmem_idx fs2 f2 hf2_mem
      have hfMap_eq : fMap j = k2 := by
        dsimp only [fMap]
        rw [hg1, hcons]
        exact blackFaceIdx_eq_of_mem fs2 h2.2.1 k2 f2 hg2 hd hhd_in2
      obtain ⟨h0', hh0'U, _, _, hchar2⟩ := h2.1 f2 hf2_mem
      have horb2 : SameOrbit step h0' hd := (hchar2 hd).mp hhd_in2
      refine ⟨fs1[j], f2, hg1, by rw [hfMap_eq]; exact hg2, by omega, fun z => ?_⟩
      rw [hchar1 z, hchar2 z]
      constructor
      · intro hz1
        have hhd_z := sameOrbit_trans U step hclosed hhdU
          (sameOrbit_symm U step hclosed hinj hh0U horb0) hz1
        exact sameOrbit_trans U step hclosed hh0'U horb2 hhd_z
      · intro hz2
        have hhd_z := sameOrbit_trans U step hclosed hhdU
          (sameOrbit_symm U step hclosed hinj hh0'U horb2) hz2
        exact sameOrbit_trans U step hclosed hh0U horb0 hhd_z
  have hstep_bwd : ∀ j', j' < fs2.length →
      ∃ f2 f1, fs2[j']? = some f2 ∧ fs1[gMap j']? = some f1 ∧
        gMap j' < fs1.length ∧ (∀ z, z ∈ f2 ↔ z ∈ f1) := by
    intro j' hj'
    have hg2 : fs2[j']? = some fs2[j'] := List.getElem?_eq_getElem hj'
    have hf2_mem : fs2[j'] ∈ fs2 := List.getElem_mem hj'
    obtain ⟨h0, hh0U, hne2, hSh0, hchar2⟩ := h2.1 fs2[j'] hf2_mem
    cases hcons : fs2[j'] with
    | nil => exact absurd hcons hne2
    | cons hd tl =>
      have hhd_in : hd ∈ fs2[j'] := by rw [hcons]; exact List.Mem.head _
      have horb0 : SameOrbit step h0 hd := (hchar2 hd).mp hhd_in
      have hhdU : hd ∈ U := by rcases horb0 with ⟨k, rfl⟩; exact iterOpt_mem U step hclosed k h0 hh0U
      have hShd : S hd := (hS_inv h0 hd hh0U horb0).mp hSh0
      obtain ⟨f1, hf1_mem, hhd_in1⟩ := h1.2.2 hd hhdU hShd
      obtain ⟨k1, hk1, hg1⟩ := hmem_idx fs1 f1 hf1_mem
      have hgMap_eq : gMap j' = k1 := by
        dsimp only [gMap]
        rw [hg2, hcons]
        exact blackFaceIdx_eq_of_mem fs1 h1.2.1 k1 f1 hg1 hd hhd_in1
      obtain ⟨h0', hh0'U, _, _, hchar1⟩ := h1.1 f1 hf1_mem
      have horb1 : SameOrbit step h0' hd := (hchar1 hd).mp hhd_in1
      refine ⟨fs2[j'], f1, hg2, by rw [hgMap_eq]; exact hg1, by omega, fun z => ?_⟩
      rw [hchar2 z, hchar1 z]
      constructor
      · intro hz2
        have hhd_z := sameOrbit_trans U step hclosed hhdU
          (sameOrbit_symm U step hclosed hinj hh0U horb0) hz2
        exact sameOrbit_trans U step hclosed hh0'U horb1 hhd_z
      · intro hz1
        have hhd_z := sameOrbit_trans U step hclosed hhdU
          (sameOrbit_symm U step hclosed hinj hh0'U horb1) hz1
        exact sameOrbit_trans U step hclosed hh0U horb0 hhd_z
  have hgf : ∀ j, j < fs1.length → fMap j < fs2.length ∧ gMap (fMap j) = j := by
    intro j hj
    obtain ⟨f1, f2, hg1, hg2, hlt2, heq12⟩ := hstep_fwd j hj
    refine ⟨hlt2, ?_⟩
    cases hcons : f2 with
    | nil =>
      have hf2m : f2 ∈ fs2 := by
        rw [List.getElem?_eq_getElem hlt2] at hg2; cases hg2; exact List.getElem_mem hlt2
      obtain ⟨_, _, hne2, _, _⟩ := h2.1 f2 hf2m
      exact absurd hcons hne2
    | cons hd tl =>
      have hhd2 : hd ∈ f2 := by rw [hcons]; exact List.Mem.head _
      have hhd1 : hd ∈ f1 := (heq12 hd).mpr hhd2
      dsimp only [gMap]
      rw [hg2, hcons]
      exact blackFaceIdx_eq_of_mem fs1 h1.2.1 j f1 hg1 hd hhd1
  have hfg : ∀ j', j' < fs2.length → gMap j' < fs1.length ∧ fMap (gMap j') = j' := by
    intro j' hj'
    obtain ⟨f2, f1, hg2, hg1, hlt1, heq21⟩ := hstep_bwd j' hj'
    refine ⟨hlt1, ?_⟩
    cases hcons : f1 with
    | nil =>
      have hf1m : f1 ∈ fs1 := by
        rw [List.getElem?_eq_getElem hlt1] at hg1; cases hg1; exact List.getElem_mem hlt1
      obtain ⟨_, _, hne1, _, _⟩ := h1.1 f1 hf1m
      exact absurd hcons hne1
    | cons hd tl =>
      have hhd1 : hd ∈ f1 := by rw [hcons]; exact List.Mem.head _
      have hhd2 : hd ∈ f2 := (heq21 hd).mpr hhd1
      dsimp only [fMap]
      rw [hg1, hcons]
      exact blackFaceIdx_eq_of_mem fs2 h2.2.1 j' f2 hg2 hd hhd2
  have hlen : fs1.length = fs2.length := bijection_length_eq fs1.length fs2.length fMap gMap hgf hfg
  refine ⟨hlen, hgf, hfg, fun h hhU hSh => ?_⟩
  obtain ⟨f1, hf1m, hhf1⟩ := h1.2.2 h hhU hSh
  obtain ⟨k1, hk1, hg1⟩ := hmem_idx fs1 f1 hf1m
  have hidx1 : blackFaceIdx fs1 h = k1 := blackFaceIdx_eq_of_mem fs1 h1.2.1 k1 f1 hg1 h hhf1
  obtain ⟨f1', f2, hg1', hg2, _, heq12⟩ := hstep_fwd k1 hk1
  rw [hg1] at hg1'; cases hg1'
  have hhf2 : h ∈ f2 := (heq12 h).mp hhf1
  have hidx2 : blackFaceIdx fs2 h = fMap k1 := blackFaceIdx_eq_of_mem fs2 h2.2.1 (fMap k1) f2 hg2 h hhf2
  rw [hidx1, hidx2]
  exact ⟨hk1, rfl⟩

/-- `faceCount (crossingChange D i) = faceCount D` for every valid diagram `D`. -/
theorem faceCount_crossingChange (D : Diagram) (hV : D.Valid) (i : Nat) :
    faceCount (crossingChange D i) = faceCount D := by
  rw [faceCount_eq_facesOf_length, faceCount_eq_facesOf_length]
  have hp1 := facesOf_orbitPartition D hV
  have hp2 := facesOf_crossingChange_orbitPartition D hV i
  have hfs := valid_faceStep_total_inj D hV
  have hbij := orbitPartition_bijection (faceStep D.xs) (allHalfEdges D.xs)
    (facesOf D) (facesOf (crossingChange D i)) (fun _ => True)
    ⟨fun f hf => let ⟨h0, hh0, hne, hc⟩ := hp1.1 f hf; ⟨h0, hh0, hne, trivial, hc⟩,
     hp1.2.1, fun z hz _ => hp1.2.2 z hz⟩
    ⟨fun f hf => let ⟨h0, hh0, hne, hc⟩ := hp2.1 f hf; ⟨h0, hh0, hne, trivial, hc⟩,
     hp2.2.1, fun z hz _ => hp2.2.2 z hz⟩
    hfs.1 hfs.2 (fun _ _ _ _ => Iff.rfl)
  exact hbij.1.symm

/-- `ColoringValid` forces `c` to be constant on every `faceStep` orbit. -/
theorem coloringValid_orbit_const (D : Diagram) (hV : D.Valid) (c : HalfEdge → Bool)
    (hc : ColoringValid D c) :
    ∀ x y, x ∈ allHalfEdges D.xs → SameOrbit (faceStep D.xs) x y → c y = c x := by
  intro x y hx ⟨k, hk⟩
  subst hk
  have haux : ∀ m z, z ∈ allHalfEdges D.xs → c (iterOpt (faceStep D.xs) m z) = c z := by
    intro m
    induction m with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z hz
      obtain ⟨w, hwU, hstep⟩ := (valid_faceStep_total_inj D hV).1 z hz
      unfold iterOpt
      rw [hstep, ih w hwU, hc.1 z hz w hstep]
  exact haux k x hx

/-- Filtering pairwise-disjoint lists preserves pairwise disjointness. -/
private theorem filter_disjoint {α : Type} (p : List α → Bool) :
    ∀ fs : List (List α),
      (∀ f1 f2 (i1 i2 : Nat), fs[i1]? = some f1 → fs[i2]? = some f2 → i1 ≠ i2 →
        ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) →
      ∀ f1 f2 (i1 i2 : Nat), (fs.filter p)[i1]? = some f1 → (fs.filter p)[i2]? = some f2 → i1 ≠ i2 →
        ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)
  | [], _, _, _, _, _, hg1, _, _, _, _ => by cases hg1
  | f0 :: rest, hdisj, f1, f2, i1, i2, hg1, hg2, hne, z, ⟨hz1, hz2⟩ => by
    have hdisj_rest : ∀ a b j1 j2, rest[j1]? = some a → rest[j2]? = some b → j1 ≠ j2 →
        ∀ w, ¬ (w ∈ a ∧ w ∈ b) := fun a b j1 j2 ha hb hjne =>
      hdisj a b (j1 + 1) (j2 + 1) ha hb (fun e => hjne (Nat.succ.inj e))
    have hdisj_f0 : ∀ f ∈ rest.filter p, ∀ w, ¬ (w ∈ f0 ∧ w ∈ f) := by
      intro f hf w ⟨hw0, hwf⟩
      have hfr : f ∈ rest := (List.mem_filter.mp hf).1
      have hidx : ∃ k : Nat, rest[k]? = some f := by
        clear hdisj hdisj_rest hf hg1 hg2
        induction rest with
        | nil => cases hfr
        | cons x xs ih =>
          cases hfr with
          | head => exact ⟨0, rfl⟩
          | tail _ hm => obtain ⟨k, hk⟩ := ih hm; exact ⟨k + 1, hk⟩
      obtain ⟨k, hk⟩ := hidx
      exact hdisj f0 f 0 (k + 1) rfl hk (Nat.zero_ne_add_one k) w ⟨hw0, hwf⟩
    simp only [List.filter_cons] at hg1 hg2
    cases hp : p f0
    · rw [hp] at hg1 hg2
      simp only [Bool.false_eq_true, ite_false] at hg1 hg2
      exact filter_disjoint p rest hdisj_rest f1 f2 i1 i2 hg1 hg2 hne z ⟨hz1, hz2⟩
    · rw [hp] at hg1 hg2
      simp only [ite_true] at hg1 hg2
      cases i1 with
      | zero =>
        cases i2 with
        | zero => exact absurd rfl hne
        | succ j2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg1
          simp only [List.getElem?_cons_succ] at hg2
          subst hg1
          have hf2m : f2 ∈ rest.filter p := by
            have hlt : j2 < (rest.filter p).length := by
              cases hc : decide (j2 < (rest.filter p).length)
              · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hg2; cases hg2
              · exact of_decide_eq_true hc
            rw [List.getElem?_eq_getElem hlt] at hg2
            cases hg2; exact List.getElem_mem hlt
          exact hdisj_f0 f2 hf2m z ⟨hz1, hz2⟩
      | succ j1 =>
        cases i2 with
        | zero =>
          simp only [List.getElem?_cons_succ] at hg1
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg2
          subst hg2
          have hf1m : f1 ∈ rest.filter p := by
            have hlt : j1 < (rest.filter p).length := by
              cases hc : decide (j1 < (rest.filter p).length)
              · rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hc))] at hg1; cases hg1
              · exact of_decide_eq_true hc
            rw [List.getElem?_eq_getElem hlt] at hg1
            cases hg1; exact List.getElem_mem hlt
          exact hdisj_f0 f1 hf1m z ⟨hz2, hz1⟩
        | succ j2 =>
          simp only [List.getElem?_cons_succ] at hg1 hg2
          exact filter_disjoint p rest hdisj_rest f1 f2 j1 j2 hg1 hg2
            (fun e => hne (congrArg Nat.succ e)) z ⟨hz1, hz2⟩

/-- Explicit Black-face bijection between `blackFacesOf D c` and `blackFacesOf (crossingChange D i) c`. -/
theorem blackFaces_crossingChange_bijection (D : Diagram) (hV : D.Valid) (i : Nat)
    (c : HalfEdge → Bool) (hc : ColoringValid D c) :
    let bfs := blackFacesOf D c
    let bfs' := blackFacesOf (crossingChange D i) c
    let fMap : Nat → Nat := fun j =>
      match bfs[j]? with | some (h :: _) => blackFaceIdx bfs' h | _ => j
    let gMap : Nat → Nat := fun j' =>
      match bfs'[j']? with | some (h :: _) => blackFaceIdx bfs h | _ => j'
    bfs.length = bfs'.length ∧
    (∀ j, j < bfs.length → fMap j < bfs'.length ∧ gMap (fMap j) = j) ∧
    (∀ j', j' < bfs'.length → gMap j' < bfs.length ∧ fMap (gMap j') = j') ∧
    (∀ h ∈ allHalfEdges D.xs, c h = true →
      blackFaceIdx bfs h < bfs.length ∧ blackFaceIdx bfs' h = fMap (blackFaceIdx bfs h)) := by
  have hfs := valid_faceStep_total_inj D hV
  have hconst := coloringValid_orbit_const D hV c hc
  have hbuild : ∀ (fs : List (List HalfEdge)),
      OrbitPartition (faceStep D.xs) (allHalfEdges D.xs) fs (allHalfEdges D.xs) →
      let bfs := fs.filter (fun cyc => match cyc with | h :: _ => c h | [] => false)
      (∀ f ∈ bfs, ∃ h0 ∈ allHalfEdges D.xs, f ≠ [] ∧ c h0 = true ∧
        (∀ z, z ∈ f ↔ SameOrbit (faceStep D.xs) h0 z)) ∧
      (∀ f1 f2 (i1 i2 : Nat), bfs[i1]? = some f1 → bfs[i2]? = some f2 → i1 ≠ i2 →
        ∀ z, ¬ (z ∈ f1 ∧ z ∈ f2)) ∧
      (∀ z ∈ allHalfEdges D.xs, c z = true → ∃ f ∈ bfs, z ∈ f) := by
    intro fs hpart
    refine ⟨?_, filter_disjoint _ fs hpart.2.1, ?_⟩
    · intro f hf
      rcases List.mem_filter.mp hf with ⟨hfm, hpf⟩
      obtain ⟨h0, hh0U, hne, hchar⟩ := hpart.1 f hfm
      cases hcons : f with
      | nil => exact absurd hcons hne
      | cons hd tl =>
        rw [hcons] at hpf
        have hhd_in : hd ∈ f := by rw [hcons]; exact List.Mem.head _
        have hch0 : c h0 = true := by
          have := hconst h0 hd hh0U ((hchar hd).mp hhd_in)
          rw [← this]; exact hpf
        rw [← hcons]
        exact ⟨h0, hh0U, hne, hch0, hchar⟩
    · intro z hzU hcz
      obtain ⟨f, hfm, hzf⟩ := hpart.2.2 z hzU
      obtain ⟨h0, hh0U, hne, hchar⟩ := hpart.1 f hfm
      cases hcons : f with
      | nil => exact absurd hcons hne
      | cons hd tl =>
        have hhd_in : hd ∈ f := by rw [hcons]; exact List.Mem.head _
        have hch0 : c h0 = true := by
          have := hconst h0 z hh0U ((hchar z).mp hzf)
          rw [← this]; exact hcz
        have hchd : c hd = true := by
          rw [hconst h0 hd hh0U ((hchar hd).mp hhd_in), hch0]
        refine ⟨f, List.mem_filter.mpr ⟨hfm, ?_⟩, hzf⟩
        rw [hcons]; exact hchd
  exact orbitPartition_bijection (faceStep D.xs) (allHalfEdges D.xs)
    (blackFacesOf D c) (blackFacesOf (crossingChange D i) c) (fun h => c h = true)
    (hbuild (facesOf D) (facesOf_orbitPartition D hV))
    (hbuild (facesOf (crossingChange D i)) (facesOf_crossingChange_orbitPartition D hV i))
    hfs.1 hfs.2 (fun x y hx horb => by rw [hconst x y hx horb])

/-! ## Section 5: Unconditional Crossing-Change Bound (`glSig_crossingChange_bound`) -/

/-- Unimodular permutation congruence invariance for `SylvesterSEquiv.matSig`. -/
theorem matSig_perm_congr (m : Nat) (A A' : SylvesterSEquiv.Mat) (f g : Nat → Nat)
    (hA : SylvesterSEquiv.Sym m A)
    (hf : ∀ i, i < m → f i < m ∧ g (f i) = i)
    (hg : ∀ j, j < m → g j < m ∧ f (g j) = j)
    (heq : ∀ i, i < m → ∀ j, j < m → A' i j = A (g i) (g j)) :
    SylvesterSEquiv.matSig m A' = SylvesterSEquiv.matSig m A := by
  let P : SylvesterSEquiv.Mat := fun i k => if k = g i then 1 else 0
  let Q : SylvesterSEquiv.Mat := fun i k => if k = f i then 1 else 0
  have hU : SylvesterSEquiv.Unimodular m P Q := by
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi j hj
      show SylvesterSEquiv.sumTo m (fun k => Q i k * P k j) = if i = j then 1 else 0
      rw [SylvesterSEquiv.sumTo_congr _ (fun k => SylvesterSEquiv.delta (f i) k * P k j) m (fun k _ => by
            dsimp only [Q]; unfold SylvesterSEquiv.delta
            by_cases e : f i = k
            · rw [ite_eq_left e.symm, ite_eq_left e]
            · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]),
        SylvesterSEquiv.sumTo_delta (fun k => P k j) (f i) m (hf i hi).1]
      dsimp only [P]
      rw [(hf i hi).2]
      by_cases e : i = j
      · rw [ite_eq_left e.symm, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
    · intro i hi j hj
      show SylvesterSEquiv.sumTo m (fun k => P i k * Q k j) = if i = j then 1 else 0
      rw [SylvesterSEquiv.sumTo_congr _ (fun k => SylvesterSEquiv.delta (g i) k * Q k j) m (fun k _ => by
            dsimp only [P]; unfold SylvesterSEquiv.delta
            by_cases e : g i = k
            · rw [ite_eq_left e.symm, ite_eq_left e]
            · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]),
        SylvesterSEquiv.sumTo_delta (fun k => Q k j) (g i) m (hg i hi).1]
      dsimp only [Q]
      rw [(hg i hi).2]
      by_cases e : i = j
      · rw [ite_eq_left e.symm, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
  have hcong : ∀ i, i < m → ∀ j, j < m → A' i j = SylvesterSEquiv.cong m P A i j := by
    intro i hi j hj
    rw [SylvesterSEquiv.cong_entry m A P i j hi hj]
    have hrow : ∀ r k, k < m → P r k = SylvesterSEquiv.delta (g r) k := by
      intro r k _
      dsimp only [P]; unfold SylvesterSEquiv.delta
      by_cases e : g r = k
      · rw [ite_eq_left e.symm, ite_eq_left e]
      · rw [ite_eq_right (fun h => e h.symm), ite_eq_right e]
    rw [SylvesterSEquiv.bil_congr_vec m A (P i) (SylvesterSEquiv.delta (g i))
        (P j) (SylvesterSEquiv.delta (g j)) (hrow i) (hrow j),
      SylvesterSEquiv.bil_delta m A (g i) (g j) (hg i hi).1 (hg j hj).1]
    exact heq i hi j hj
  have hA' : SylvesterSEquiv.Sym m A' := fun i hi j hj => by
    rw [heq i hi j hj, heq j hj i hi, hA (g i) (hg i hi).1 (g j) (hg j hj).1]
  rw [SylvesterSEquiv.matSig_congr_mat m A' (SylvesterSEquiv.cong m P A) hA' hcong]
  exact SylvesterSEquiv.sig_cong_unimodular m A P Q hA hU

private theorem crossingMatEntry_perm (m b1 b2 : Nat) (eSign : Int) (f g : Nat → Nat)
    (hb1 : b1 < m) (hb2 : b2 < m)
    (hf : ∀ i, i < m → f i < m ∧ g (f i) = i)
    (hg : ∀ j, j < m → g j < m ∧ f (g j) = j)
    (r s : Nat) (hr : r < m) (hs : s < m) :
    crossingMatEntry (f b1) (f b2) eSign r s = crossingMatEntry b1 b2 eSign (g r) (g s) := by
  unfold crossingMatEntry
  have hiff_eq : f b1 = f b2 ↔ b1 = b2 :=
    ⟨fun e => by have h1 := (hf b1 hb1).2; have h2 := (hf b2 hb2).2; rw [e] at h1; rw [← h1, h2],
     fun e => congrArg f e⟩
  have hiff_r1 : r = f b1 ↔ g r = b1 :=
    ⟨fun e => by rw [e, (hf b1 hb1).2], fun e => by rw [← e, (hg r hr).2]⟩
  have hiff_r2 : r = f b2 ↔ g r = b2 :=
    ⟨fun e => by rw [e, (hf b2 hb2).2], fun e => by rw [← e, (hg r hr).2]⟩
  have hiff_s1 : s = f b1 ↔ g s = b1 :=
    ⟨fun e => by rw [e, (hf b1 hb1).2], fun e => by rw [← e, (hg s hs).2]⟩
  have hiff_s2 : s = f b2 ↔ g s = b2 :=
    ⟨fun e => by rw [e, (hf b2 hb2).2], fun e => by rw [← e, (hg s hs).2]⟩
  by_cases h12 : b1 = b2
  · rw [ite_eq_left (hiff_eq.mpr h12), ite_eq_left h12]
  · rw [ite_eq_right (fun h => h12 (hiff_eq.mp h)), ite_eq_right h12]
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
        (if P then (1 : Int) else 0) = if Q then 1 else 0 := by
      intro P Q _ _ h
      by_cases hp : P
      · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]
    rw [hite _ _ hiff_r1, hite _ _ hiff_r2, hite _ _ hiff_s1, hite _ _ hiff_s2]

theorem crossingMatEntry_swap (b1 b2 : Nat) (eSign : Int) (r s : Nat) :
    crossingMatEntry b2 b1 eSign r s = crossingMatEntry b1 b2 eSign r s := by
  unfold crossingMatEntry
  by_cases h12 : b1 = b2
  · rw [ite_eq_left h12.symm, ite_eq_left h12]
  · rw [ite_eq_right (fun h => h12 h.symm), ite_eq_right h12]
    let dr : Int := (if r = b1 then 1 else 0) - (if r = b2 then 1 else 0)
    let ds : Int := (if s = b1 then 1 else 0) - (if s = b2 then 1 else 0)
    have h1 : ((if r = b2 then (1 : Int) else 0) - (if r = b1 then 1 else 0)) = -dr := by omega
    have h2 : ((if s = b2 then (1 : Int) else 0) - (if s = b1 then 1 else 0)) = -ds := by omega
    dsimp only
    rw [h1, h2, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]

private theorem crossingBlackPair_valid_bounds (D : Diagram) (_hV : D.Valid) (c : HalfEdge → Bool)
    (_hc : ColoringValid D c) (bfs bfs' : List (List HalfEdge)) (fMap : Nat → Nat)
    (hidx : ∀ h ∈ allHalfEdges D.xs, c h = true →
      blackFaceIdx bfs h < bfs.length ∧ blackFaceIdx bfs' h = fMap (blackFaceIdx bfs h))
    (x : Crossing) (hmem_he : ∀ h, (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
      h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) → h ∈ allHalfEdges D.xs)
    (hCB : CheckerboardAt x c) :
    let (b1, b2) := crossingBlackPair bfs c x
    b1 < bfs.length ∧ b2 < bfs.length ∧
    crossingBlackPair bfs' c x = (fMap b1, fMap b2) := by
  unfold crossingBlackPair
  unfold CheckerboardAt at hCB
  rcases hccw : ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
  rw [hccw] at hmem_he hCB
  dsimp only at hmem_he hCB ⊢
  have hm0 : h0 ∈ allHalfEdges D.xs := hmem_he h0 (Or.inl rfl)
  have hm1 : h1 ∈ allHalfEdges D.xs := hmem_he h1 (Or.inr (Or.inl rfl))
  have hm2 : h2 ∈ allHalfEdges D.xs := hmem_he h2 (Or.inr (Or.inr (Or.inl rfl)))
  have hm3 : h3 ∈ allHalfEdges D.xs := hmem_he h3 (Or.inr (Or.inr (Or.inr rfl)))
  cases hc0 : c h0 with
  | true =>
    have hc2 : c h2 = true := by rw [← hCB.2.1, hc0]
    have i0 := hidx h0 hm0 hc0
    have i2 := hidx h2 hm2 hc2
    simp only [ite_true]
    exact ⟨i0.1, i2.1, by rw [i0.2, i2.2]⟩
  | false =>
    have hc1 : c h1 = true := by
      have := hCB.1; rw [hc0] at this
      cases h : c h1
      · rw [h] at this; cases this
      · rfl
    have hc3 : c h3 = true := by rw [← hCB.2.2, hc1]
    have i1 := hidx h1 hm1 hc1
    have i3 := hidx h3 hm3 hc3
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨i1.1, i3.1, by rw [i1.2, i3.2]⟩

private theorem valid_checkerboardAt (D : Diagram) (hV : D.Valid) (c : HalfEdge → Bool)
    (hc : ColoringValid D c) (x : Crossing) (hx : x ∈ D.xs) : CheckerboardAt x c := by
  have hnd := valid_nodup_allHalfEdges D hV
  have hDist := valid_crossingDistinctIO D hV x hx
  have hmem_he : ∀ h, (h = (ccwHalfEdges x).1 ∨ h = (ccwHalfEdges x).2.1 ∨
      h = (ccwHalfEdges x).2.2.1 ∨ h = (ccwHalfEdges x).2.2.2) → h ∈ allHalfEdges D.xs :=
    mem_allHalfEdges_of_crossing_mem D.xs x hx
  have hcw_step : ∀ (u v : HalfEdge), cwNextAtCrossing x u = some v →
      u ∈ allHalfEdges D.xs → c v = !(c u) := by
    intro u v hcw huU
    have huOpp : (u.1, !u.2) ∈ allHalfEdges D.xs := (mem_allHalfEdges_opp_iff D hV u).mpr huU
    have hfs : faceStep D.xs (u.1, !u.2) = some v := by
      unfold faceStep
      have hbb : (!(!u.2)) = u.2 := Bool.not_not u.2
      dsimp only
      rw [hbb]
      exact cwNextInList_at_crossing D.xs hnd x hx u v hcw
    have hc1 : c v = c (u.1, !u.2) := hc.1 (u.1, !u.2) huOpp v hfs
    have hu_in : u.1 ∈ inArcs D.xs := by
      have hm := (mem_allHalfEdges_iff D.xs u).mp huU
      cases hb : u.2
      · rw [hb] at hm; exact hm
      · rw [hb] at hm; exact (valid_inArcs_iff_outArcs D hV u.1).mpr hm
    have hopp : c (u.1, !u.2) = !(c u) := by
      rcases u with ⟨e, b⟩
      have he := hc.2 e hu_in
      cases b
      · exact he
      · exact bool_flip_symm he
    rw [hc1, hopp]
  have h4dist : let (a0, a1, a2, a3) := ccwHalfEdges x
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 := by
    rcases x with ⟨a, b, c0, d, pos⟩
    cases pos
    · have hab : a ≠ b := hDist.1; have hcd : c0 ≠ d := hDist.2
      simp only [ccwHalfEdges, Bool.false_eq_true, ite_false, ne_eq, Prod.mk.injEq,
        and_false, and_true, not_false_eq_true, hab, hcd, and_self]
    · have had : a ≠ d := hDist.1; have hcb : c0 ≠ b := hDist.2
      have hbc : b ≠ c0 := fun e => hcb e.symm
      simp only [ccwHalfEdges, ite_true, ne_eq, Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, not_false_eq_true, had, hbc, and_self]
  unfold CheckerboardAt
  rcases hccw : ccwHalfEdges x with ⟨h0, h1, h2, h3⟩
  rw [hccw] at hmem_he h4dist
  dsimp only at hmem_he h4dist ⊢
  rcases h4dist with ⟨d01, d02, d03, d12, d13, d23⟩
  have hcw10 : cwNextAtCrossing x h1 = some h0 := by
    unfold cwNextAtCrossing; rw [hccw]; dsimp only
    rw [he_beq_false_of_ne (fun e => d01 e.symm), he_beq_refl]; rfl
  have hcw21 : cwNextAtCrossing x h2 = some h1 := by
    unfold cwNextAtCrossing; rw [hccw]; dsimp only
    rw [he_beq_false_of_ne (fun e => d02 e.symm), he_beq_false_of_ne (fun e => d12 e.symm), he_beq_refl]; rfl
  have hcw32 : cwNextAtCrossing x h3 = some h2 := by
    unfold cwNextAtCrossing; rw [hccw]; dsimp only
    rw [he_beq_false_of_ne (fun e => d03 e.symm), he_beq_false_of_ne (fun e => d13 e.symm),
      he_beq_false_of_ne (fun e => d23 e.symm), he_beq_refl]; rfl
  have c01 : c h0 = !(c h1) := hcw_step h1 h0 hcw10 (hmem_he h1 (Or.inr (Or.inl rfl)))
  have c12 : c h1 = !(c h2) := hcw_step h2 h1 hcw21 (hmem_he h2 (Or.inr (Or.inr (Or.inl rfl))))
  have c23 : c h2 = !(c h3) := hcw_step h3 h2 hcw32 (hmem_he h3 (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨c01, ?_, ?_⟩
  · rw [c01, c12, Bool.not_not]
  · rw [c12, c23, Bool.not_not]

private theorem checkerboardAt_flip (x : Crossing) (c : HalfEdge → Bool)
    (hCB : CheckerboardAt x c) : CheckerboardAt x.flip c := by
  unfold CheckerboardAt at hCB ⊢
  rcases x with ⟨a, b, c0, d, pos⟩
  cases pos
  · simp only [Crossing.flip, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hCB ⊢
    rcases hCB with ⟨h01, h02, h13⟩
    exact ⟨by rw [← h02]; exact bool_flip_symm h01, h13, h02.symm⟩
  · simp only [Crossing.flip, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hCB ⊢
    rcases hCB with ⟨h01, h02, h13⟩
    exact ⟨by rw [← h13]; exact bool_flip_symm h01, h13.symm, h02⟩

private theorem crossingMatEntry_flip_neg (bfs : List (List HalfEdge)) (c : HalfEdge → Bool)
    (x : Crossing) (hFlip : c (x.flip.a, false) = !(c (x.a, false))) (r s : Nat) :
    let (b1, b2) := crossingBlackPair bfs c x
    let (b1', b2') := crossingBlackPair bfs c x.flip
    crossingMatEntry b1' b2' (eta x.flip c) r s = -(crossingMatEntry b1 b2 (eta x c) r s) := by
  have heta : eta x.flip c = -(eta x c) := (crossingChange_eta_mu_correlated x c hFlip).1
  have hneg_entry : ∀ a1 a2 e, crossingMatEntry a1 a2 (-e) r s = -(crossingMatEntry a1 a2 e r s) := by
    intro a1 a2 e
    unfold crossingMatEntry
    by_cases h : a1 = a2
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; dsimp only; rw [Int.neg_mul, Int.neg_mul]
  dsimp only
  rw [heta, hneg_entry]
  unfold crossingBlackPair
  rcases x with ⟨a, b, c0, d, pos⟩
  cases pos
  · simp only [Crossing.flip, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hFlip ⊢
    rw [hFlip]
    cases c (a, false)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; rw [crossingMatEntry_swap]
  · simp only [Crossing.flip, ccwHalfEdges, Bool.false_eq_true, ite_false, ite_true] at hFlip ⊢
    rw [hFlip]
    cases c (a, false)
    · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]; rw [crossingMatEntry_swap]
    · rfl

private theorem goeritzMatOf_perm_congr (m : Nat) (bfs bfs' : List (List HalfEdge))
    (c : HalfEdge → Bool) (f g : Nat → Nat)
    (hf : ∀ i, i < m → f i < m ∧ g (f i) = i)
    (hg : ∀ j, j < m → g j < m ∧ f (g j) = j) :
    ∀ (xs : List Crossing),
      (∀ x ∈ xs, (crossingBlackPair bfs c x).1 < m ∧ (crossingBlackPair bfs c x).2 < m ∧
        crossingBlackPair bfs' c x = (f (crossingBlackPair bfs c x).1, f (crossingBlackPair bfs c x).2)) →
      ∀ r s, r < m → s < m →
        goeritzMatOf bfs' c xs r s = goeritzMatOf bfs c xs (g r) (g s)
  | [], _, _, _, _, _ => rfl
  | x :: rest, hbp, r, s, hr, hs => by
    simp only [goeritzMatOf]
    have hx := hbp x (List.Mem.head _)
    rw [hx.2.2]
    dsimp only
    rw [crossingMatEntry_perm m _ _ _ f g hx.1 hx.2.1 hf hg r s hr hs,
      goeritzMatOf_perm_congr m bfs bfs' c f g hf hg rest (fun y hy => hbp y (List.Mem.tail _ hy)) r s hr hs]

private theorem goeritzMatOf_set_flip_rank1 (bfs : List (List HalfEdge)) (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (i : Nat) (x : Crossing),
      xs[i]? = some x →
      c (x.flip.a, false) = !(c (x.a, false)) →
      let (b1, b2) := crossingBlackPair bfs c x
      let u : SylvesterSEquiv.Vec := fun r =>
        if b1 = b2 then 0 else (if r = b1 then 1 else 0) - (if r = b2 then 1 else 0)
      ∀ r s, goeritzMatOf bfs c (xs.set i x.flip) r s =
        goeritzMatOf bfs c xs r s + (-2 * eta x c) * (u r * u s)
  | [], _, _, hg, _ => by cases hg
  | y :: rest, 0, x, hg, hFlip => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    intro r s
    simp only [List.set_cons_zero, goeritzMatOf]
    have hflip := crossingMatEntry_flip_neg bfs c y hFlip r s
    dsimp only at hflip ⊢
    rw [hflip]
    have hrank1 : crossingMatEntry (crossingBlackPair bfs c y).1 (crossingBlackPair bfs c y).2 (eta y c) r s =
        eta y c *
          ((if (crossingBlackPair bfs c y).1 = (crossingBlackPair bfs c y).2 then (0 : Int)
            else (if r = (crossingBlackPair bfs c y).1 then 1 else 0) -
                 (if r = (crossingBlackPair bfs c y).2 then 1 else 0)) *
           (if (crossingBlackPair bfs c y).1 = (crossingBlackPair bfs c y).2 then (0 : Int)
            else (if s = (crossingBlackPair bfs c y).1 then 1 else 0) -
                 (if s = (crossingBlackPair bfs c y).2 then 1 else 0))) := by
      unfold crossingMatEntry
      by_cases h : (crossingBlackPair bfs c y).1 = (crossingBlackPair bfs c y).2
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Int.mul_zero, Int.mul_zero]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; dsimp only; rw [Int.mul_assoc]
    rw [hrank1]
    let p : Int :=
      (if (crossingBlackPair bfs c y).1 = (crossingBlackPair bfs c y).2 then (0 : Int)
       else (if r = (crossingBlackPair bfs c y).1 then 1 else 0) -
            (if r = (crossingBlackPair bfs c y).2 then 1 else 0)) *
      (if (crossingBlackPair bfs c y).1 = (crossingBlackPair bfs c y).2 then (0 : Int)
       else (if s = (crossingBlackPair bfs c y).1 then 1 else 0) -
            (if s = (crossingBlackPair bfs c y).2 then 1 else 0))
    have h2 : (-2 * eta y c) * p = -(eta y c * p) - (eta y c * p) := by
      rw [Int.mul_assoc (-2) (eta y c) p, show (-2 : Int) * (eta y c * p) = -(eta y c * p) - (eta y c * p) by omega]
    change -(eta y c * p) + _ = (eta y c * p + _) + (-2 * eta y c) * p
    rw [h2]
    omega
  | y :: rest, i + 1, x, hg, hFlip => by
    simp only [List.getElem?_cons_succ] at hg
    intro r s
    simp only [List.set_cons_succ, goeritzMatOf]
    have ih := goeritzMatOf_set_flip_rank1 bfs c rest i x hg hFlip r s
    dsimp only at ih ⊢
    rw [ih]
    omega

private theorem foldl_add_shift {α : Type} (f : α → Int) :
    ∀ (xs : List α) (init : Int),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => (Int.add_zero init).symm
  | x :: rest, init => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift f rest (init + f x), foldl_add_shift f rest (f x)]
    omega

private theorem muTotal_set_flip (c : HalfEdge → Bool) :
    ∀ (xs : List Crossing) (i : Nat) (x : Crossing),
      xs[i]? = some x →
      muTotal ⟨xs.set i x.flip⟩ c - muTotal ⟨xs⟩ c = muTerm x.flip c - muTerm x c
  | [], _, _, hg => by cases hg
  | y :: rest, 0, x, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    unfold muTotal
    simp only [List.set_cons_zero, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun z => muTerm z c) rest (muTerm y.flip c),
      foldl_add_shift (fun z => muTerm z c) rest (muTerm y c)]
    omega
  | y :: rest, i + 1, x, hg => by
    simp only [List.getElem?_cons_succ] at hg
    unfold muTotal
    simp only [List.set_cons_succ, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift (fun z => muTerm z c) (rest.set i x.flip) (muTerm y c),
      foldl_add_shift (fun z => muTerm z c) rest (muTerm y c)]
    have ih := muTotal_set_flip c rest i x hg
    unfold muTotal at ih
    dsimp only at ih ⊢
    omega

/-- **UNCONDITIONAL CROSSING-CHANGE BOUND FOR ARBITRARY VALID DIAGRAMS:**
    For EVERY valid oriented planar diagram `D`, every crossing index `i < D.xs.length`, and
    every valid checkerboard 2-coloring `c` of `D`:
    `|glSig (crossingChange D i) c - glSig D c| ≤ 2`. -/
theorem glSig_crossingChange_bound (D : Diagram) (hV : D.Valid)
    (i : Nat) (hi : i < D.xs.length)
    (c : HalfEdge → Bool) (hc : ColoringValid D c) :
    Int.natAbs (glSig (crossingChange D i) c - glSig D c) ≤ 2 := by
  have hget : D.xs[i]? = some D.xs[i] := List.getElem?_eq_getElem hi
  let x : Crossing := D.xs[i]
  have hx_mem : x ∈ D.xs := List.getElem_mem hi
  have hD'_eq : crossingChange D i = ⟨D.xs.set i x.flip⟩ := by
    unfold crossingChange; rw [hget]
  have hFlip : c (x.flip.a, false) = !(c (x.a, false)) := valid_flip_color_opp D hV c hc x hx_mem
  have hcorr := crossingChange_eta_mu_correlated x c hFlip
  have hbij := blackFaces_crossingChange_bijection D hV i c hc
  rcases hbij with ⟨hlen, hgf, hfg, hidx⟩
  let bfs := blackFacesOf D c
  let bfs' := blackFacesOf (crossingChange D i) c
  let fMap : Nat → Nat := fun j =>
    match bfs[j]? with | some (h :: _) => blackFaceIdx bfs' h | _ => j
  let gMap : Nat → Nat := fun j' =>
    match bfs'[j']? with | some (h :: _) => blackFaceIdx bfs h | _ => j'
  have hmem_D' : ∀ y ∈ (crossingChange D i).xs,
      (∀ h, (h = (ccwHalfEdges y).1 ∨ h = (ccwHalfEdges y).2.1 ∨
        h = (ccwHalfEdges y).2.2.1 ∨ h = (ccwHalfEdges y).2.2.2) → h ∈ allHalfEdges D.xs) ∧
      CheckerboardAt y c := by
    intro y hy
    rw [hD'_eq] at hy
    have hy_orig : y = x.flip ∨ y ∈ D.xs := by
      have hset : ∀ (xs : List Crossing) (k : Nat) (z : Crossing),
          y ∈ xs.set k z → y = z ∨ y ∈ xs := by
        intro xs
        induction xs with
        | nil => intro k z h; simp at h
        | cons a t ih =>
          intro k z h
          cases k with
          | zero =>
            simp only [List.set_cons_zero, List.mem_cons] at h
            rcases h with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (List.Mem.tail _ ht)
          | succ k' =>
            simp only [List.set_cons_succ, List.mem_cons] at h
            rcases h with rfl | ht
            · exact Or.inr (List.Mem.head _)
            · rcases ih k' z ht with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr (List.Mem.tail _ h')
      exact hset D.xs i x.flip hy
    have hmem_in_xs : ∀ z ∈ D.xs, ∀ h, (h = (ccwHalfEdges z).1 ∨ h = (ccwHalfEdges z).2.1 ∨
        h = (ccwHalfEdges z).2.2.1 ∨ h = (ccwHalfEdges z).2.2.2) → h ∈ allHalfEdges D.xs :=
      mem_allHalfEdges_of_crossing_mem D.xs
    rcases hy_orig with rfl | hym
    · refine ⟨fun h hh => hmem_in_xs x hx_mem h ((mem_allHalfEdges_flip_iff x h).mp hh),
        checkerboardAt_flip x c (valid_checkerboardAt D hV c hc x hx_mem)⟩
    · exact ⟨hmem_in_xs y hym, valid_checkerboardAt D hV c hc y hym⟩
  have hbp : ∀ y ∈ (crossingChange D i).xs,
      (crossingBlackPair bfs c y).1 < bfs.length ∧
      (crossingBlackPair bfs c y).2 < bfs.length ∧
      crossingBlackPair bfs' c y = (fMap (crossingBlackPair bfs c y).1, fMap (crossingBlackPair bfs c y).2) := by
    intro y hy
    obtain ⟨hmem_y, hCB_y⟩ := hmem_D' y hy
    exact crossingBlackPair_valid_bounds D hV c hc bfs bfs' fMap hidx y hmem_y hCB_y
  have hperm_mat : ∀ r, r < bfs.length → ∀ s, s < bfs.length →
      goeritzMatrix (crossingChange D i) c r s =
        goeritzMatOf bfs c (crossingChange D i).xs (gMap r) (gMap s) := fun r hr s hs =>
    goeritzMatOf_perm_congr bfs.length bfs bfs' c fMap gMap
      (fun j hj => by have := hgf j hj; rw [← hlen] at this; exact this)
      (fun j' hj' => by have := hfg j' (by rw [← hlen]; exact hj'); exact this)
      (crossingChange D i).xs hbp r s hr hs
  have hsym_reidx : SylvesterSEquiv.Sym bfs.length (goeritzMatOf bfs c (crossingChange D i).xs) :=
    fun r _ s _ => goeritzMatOf_symm bfs c (crossingChange D i).xs r s
  have hsig_perm : SylvesterSEquiv.matSig bfs'.length (goeritzMatrix (crossingChange D i) c) =
      SylvesterSEquiv.matSig bfs.length (goeritzMatOf bfs c (crossingChange D i).xs) := by
    rw [← hlen]
    exact matSig_perm_congr bfs.length (goeritzMatOf bfs c (crossingChange D i).xs)
      (goeritzMatrix (crossingChange D i) c) fMap gMap hsym_reidx
      (fun j hj => by have := hgf j hj; rw [← hlen] at this; exact this)
      (fun j' hj' => by have := hfg j' (by rw [← hlen]; exact hj'); exact this)
      hperm_mat
  have hrank1 := goeritzMatOf_set_flip_rank1 bfs c D.xs i x hget hFlip
  have hmu_diff : muTotal (crossingChange D i) c - muTotal D c = muTerm x.flip c - muTerm x c := by
    rw [hD'_eq]; exact muTotal_set_flip c D.xs i x hget
  have hsym_G : SylvesterSEquiv.Sym bfs.length (goeritzMatrix D c) :=
    goeritzMatrix_sylvesterSym D c bfs.length
  unfold glSig
  change Int.natAbs
    ((SylvesterSEquiv.matSig bfs'.length (goeritzMatrix (crossingChange D i) c) - muTotal (crossingChange D i) c) -
     (SylvesterSEquiv.matSig bfs.length (goeritzMatrix D c) - muTotal D c)) ≤ 2
  rw [hsig_perm]
  have hdiff_eq : ∀ r, r < bfs.length → ∀ s, s < bfs.length →
      goeritzMatOf bfs c (crossingChange D i).xs r s =
        goeritzMatrix D c r s + (-2 * eta x c) *
          ((if (crossingBlackPair bfs c x).1 = (crossingBlackPair bfs c x).2 then (0 : Int)
            else (if r = (crossingBlackPair bfs c x).1 then 1 else 0) -
                 (if r = (crossingBlackPair bfs c x).2 then 1 else 0)) *
           (if (crossingBlackPair bfs c x).1 = (crossingBlackPair bfs c x).2 then (0 : Int)
            else (if s = (crossingBlackPair bfs c x).1 then 1 else 0) -
                 (if s = (crossingBlackPair bfs c x).2 then 1 else 0))) := by
    intro r _ s _
    rw [hD'_eq]
    exact hrank1 r s
  unfold eta at hdiff_eq hcorr
  cases hca : c (x.a, false) with
  | true =>
    rw [hca] at hdiff_eq hcorr
    simp only [ite_true] at hdiff_eq hcorr
    have hsig_b := SylvesterSEquiv.sig_rank1_perturb_nonpos bfs.length (goeritzMatrix D c)
      (goeritzMatOf bfs c (crossingChange D i).xs) (-2 * 1) _ hsym_G (by omega) hdiff_eq
    rcases hcorr.2 with hm0 | hm2 <;> omega
  | false =>
    rw [hca] at hdiff_eq hcorr
    simp only [Bool.false_eq_true, ite_false] at hdiff_eq hcorr
    have hsig_b := SylvesterSEquiv.sig_rank1_perturb_nonneg bfs.length (goeritzMatrix D c)
      (goeritzMatOf bfs c (crossingChange D i).xs) (-2 * -1) _ hsym_G (by omega) hdiff_eq
    rcases hcorr.2 with hm0 | hm2 <;> omega

/-! ## Section 6: `crossingChange_preserves_valid` & Master OP-1 Induction Driver -/

private theorem noDup_inArcs_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing),
    xs[i]? = some x → NoDup (inArcs xs) → NoDup (inArcs (xs.set i x.flip))
  | [], _, _, hg, _ => by cases hg
  | y :: rest, 0, x, hg, hnd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    simp only [List.set_cons_zero, inArcs, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd ⊢
    rcases y with ⟨a, b, c0, d, pos⟩
    cases pos <;> simp only [Crossing.flip, Crossing.inUnder, Crossing.inOver] at hnd ⊢
    · exact ⟨⟨fun e => hnd.1.1 e.symm, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
    · exact ⟨⟨fun e => hnd.1.1 e.symm, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
  | y :: rest, i + 1, x, hg, hnd => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [List.set_cons_succ, inArcs, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd ⊢
    have hm := mem_inArcs_set_flip rest i x
    exact ⟨⟨hnd.1.1, fun h => hnd.1.2 ((hm y.inUnder hg).mp h)⟩,
           fun h => hnd.2.1 ((hm y.inOver hg).mp h),
           noDup_inArcs_set_flip rest i x hg hnd.2.2⟩

private theorem mem_outArcs_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing) (e : Nat),
    xs[i]? = some x → (e ∈ outArcs (xs.set i x.flip) ↔ e ∈ outArcs xs)
  | [], _, _, _, hg => by cases hg
  | y :: rest, 0, x, e, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    simp only [List.set_cons_zero, outArcs, List.foldr_cons, List.mem_cons]
    rcases y with ⟨a, b, c0, d, pos⟩
    cases pos <;> simp only [Crossing.flip, Crossing.outUnder, Crossing.outOver]
    · constructor
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
    · constructor
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
      · rintro (h1 | h2 | hr)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr hr)
  | y :: rest, i + 1, x, e, hg => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [List.set_cons_succ, outArcs, List.foldr_cons, List.mem_cons]
    have ih := mem_outArcs_set_flip rest i x e hg
    constructor
    · rintro (h1 | h2 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (ih.mp hr))
    · rintro (h1 | h2 | hr)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (ih.mpr hr))

private theorem noDup_outArcs_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing),
    xs[i]? = some x → NoDup (outArcs xs) → NoDup (outArcs (xs.set i x.flip))
  | [], _, _, hg, _ => by cases hg
  | y :: rest, 0, x, hg, hnd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    simp only [List.set_cons_zero, outArcs, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd ⊢
    rcases y with ⟨a, b, c0, d, pos⟩
    cases pos <;> simp only [Crossing.flip, Crossing.outUnder, Crossing.outOver] at hnd ⊢
    · exact ⟨⟨fun e => hnd.1.1 e.symm, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
    · exact ⟨⟨fun e => hnd.1.1 e.symm, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
  | y :: rest, i + 1, x, hg, hnd => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [List.set_cons_succ, outArcs, List.foldr_cons, NoDup, List.mem_cons, not_or] at hnd ⊢
    have hm := mem_outArcs_set_flip rest i x
    exact ⟨⟨hnd.1.1, fun h => hnd.1.2 ((hm y.outUnder hg).mp h)⟩,
           fun h => hnd.2.1 ((hm y.outOver hg).mp h),
           noDup_outArcs_set_flip rest i x hg hnd.2.2⟩

private theorem nextArc_set_flip : ∀ (xs : List Crossing) (i : Nat) (x : Crossing) (e : Nat),
    xs[i]? = some x → CrossingDistinctIO x →
    nextArc (xs.set i x.flip) e = nextArc xs e
  | [], _, _, _, hg, _ => by cases hg
  | y :: rest, 0, x, e, hg, hDist => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    simp only [List.set_cons_zero, nextArc]
    rcases y with ⟨a, b, c0, d, pos⟩
    cases pos
    · simp only [Crossing.flip, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, Bool.false_eq_true, ite_false, ite_true] at hDist ⊢
      by_cases eb : b = e
      · subst eb
        have hba : (a == b) = false := nat_beq_false_of_ne hDist.1
        rw [nat_beq_refl_pure b, hba]; rfl
      · have hbe : (b == e) = false := nat_beq_false_of_ne eb
        rw [hbe]
        by_cases ea : a = e
        · subst ea; rw [nat_beq_refl_pure a]; rfl
        · rw [nat_beq_false_of_ne ea]; rfl
    · simp only [Crossing.flip, Crossing.inUnder, Crossing.inOver,
        Crossing.outUnder, Crossing.outOver, Bool.false_eq_true, ite_false, ite_true] at hDist ⊢
      by_cases ed : d = e
      · subst ed
        have hda : (a == d) = false := nat_beq_false_of_ne hDist.1
        rw [nat_beq_refl_pure d, hda]; rfl
      · have hde : (d == e) = false := nat_beq_false_of_ne ed
        rw [hde]
        by_cases ea : a = e
        · subst ea; rw [nat_beq_refl_pure a]; rfl
        · rw [nat_beq_false_of_ne ea]; rfl
  | y :: rest, i + 1, x, e, hg, hDist => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [List.set_cons_succ, nextArc]
    by_cases h1 : (y.inUnder == e) = true
    · rw [h1]; rfl
    · have b1 : (y.inUnder == e) = false := by cases hq : (y.inUnder == e); rfl; exact absurd hq h1
      rw [b1]
      by_cases h2 : (y.inOver == e) = true
      · rw [h2]; rfl
      · have b2 : (y.inOver == e) = false := by cases hq : (y.inOver == e); rfl; exact absurd hq h2
        rw [b2]
        exact nextArc_set_flip rest i x e hg hDist

private theorem nextArc_total_inj (D : Diagram) (hV : D.Valid) :
    (∀ e ∈ inArcs D.xs, ∃ e' ∈ inArcs D.xs, nextArc D.xs e = some e') ∧
    (∀ e1 e2 e', nextArc D.xs e1 = some e' → nextArc D.xs e2 = some e' → e1 = e2) := by
  have hmem_of_some : ∀ (xs : List Crossing) (e e' : Nat),
      nextArc xs e = some e' → e ∈ inArcs xs ∧ e' ∈ outArcs xs := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons y rest ih =>
      intro e e' h
      simp only [nextArc] at h
      simp only [inArcs, outArcs, List.foldr_cons, List.mem_cons]
      by_cases h1 : (y.inUnder == e) = true
      · rw [h1] at h; cases h
        exact ⟨Or.inl (of_decide_eq_true h1).symm, Or.inl rfl⟩
      · have b1 : (y.inUnder == e) = false := by cases hq : (y.inUnder == e); rfl; exact absurd hq h1
        rw [b1] at h
        by_cases h2 : (y.inOver == e) = true
        · rw [h2] at h; cases h
          exact ⟨Or.inr (Or.inl (of_decide_eq_true h2).symm), Or.inr (Or.inl rfl)⟩
        · have b2 : (y.inOver == e) = false := by cases hq : (y.inOver == e); rfl; exact absurd hq h2
          rw [b2] at h
          have r := ih e e' h
          exact ⟨Or.inr (Or.inr r.1), Or.inr (Or.inr r.2)⟩
  have htot_out : ∀ (xs : List Crossing) (e : Nat),
      e ∈ inArcs xs → ∃ e' ∈ outArcs xs, nextArc xs e = some e' := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons y rest ih =>
      intro e h
      simp only [inArcs, outArcs, List.foldr_cons, List.mem_cons] at h ⊢
      by_cases h1 : y.inUnder = e
      · subst h1
        refine ⟨y.outUnder, Or.inl rfl, ?_⟩
        unfold nextArc; rw [nat_beq_refl_pure]; rfl
      · have b1 : (y.inUnder == e) = false := nat_beq_false_of_ne h1
        by_cases h2 : y.inOver = e
        · subst h2
          refine ⟨y.outOver, Or.inr (Or.inl rfl), ?_⟩
          unfold nextArc; rw [b1, nat_beq_refl_pure]; rfl
        · have b2 : (y.inOver == e) = false := nat_beq_false_of_ne h2
          have hr : e ∈ inArcs rest := by
            rcases h with rfl | rfl | hr
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact hr
          obtain ⟨e', he', hs⟩ := ih e hr
          refine ⟨e', Or.inr (Or.inr he'), ?_⟩
          unfold nextArc; rw [b1, b2]; exact hs
  have hinj_aux : ∀ (xs : List Crossing),
      NoDup (outArcs xs) →
      ∀ e1 e2 e', nextArc xs e1 = some e' → nextArc xs e2 = some e' → e1 = e2 := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ h; cases h
    | cons y rest ih =>
      intro hno e1 e2 e' hs1 hs2
      simp only [outArcs, List.foldr_cons, NoDup, List.mem_cons, not_or] at hno
      simp only [nextArc] at hs1 hs2
      by_cases a1 : (y.inUnder == e1) = true
      · rw [a1] at hs1; cases hs1
        by_cases a2 : (y.inUnder == e2) = true
        · rw [← beq_iff_eq.mp a1, beq_iff_eq.mp a2]
        · have ba2 : (y.inUnder == e2) = false := by cases hq : (y.inUnder == e2); rfl; exact absurd hq a2
          rw [ba2] at hs2
          by_cases b2 : (y.inOver == e2) = true
          · rw [b2] at hs2; exact absurd (Option.some.inj hs2).symm hno.1.1
          · have bb2 : (y.inOver == e2) = false := by cases hq : (y.inOver == e2); rfl; exact absurd hq b2
            rw [bb2] at hs2
            exact absurd (hmem_of_some rest e2 y.outUnder hs2).2 hno.1.2
      · have ba1 : (y.inUnder == e1) = false := by cases hq : (y.inUnder == e1); rfl; exact absurd hq a1
        rw [ba1] at hs1
        by_cases b1 : (y.inOver == e1) = true
        · rw [b1] at hs1; cases hs1
          by_cases a2 : (y.inUnder == e2) = true
          · rw [a2] at hs2; exact absurd (Option.some.inj hs2) hno.1.1
          · have ba2 : (y.inUnder == e2) = false := by cases hq : (y.inUnder == e2); rfl; exact absurd hq a2
            rw [ba2] at hs2
            by_cases b2 : (y.inOver == e2) = true
            · rw [← beq_iff_eq.mp b1, beq_iff_eq.mp b2]
            · have bb2 : (y.inOver == e2) = false := by cases hq : (y.inOver == e2); rfl; exact absurd hq b2
              rw [bb2] at hs2
              exact absurd (hmem_of_some rest e2 y.outOver hs2).2 hno.2.1
        · have bb1 : (y.inOver == e1) = false := by cases hq : (y.inOver == e1); rfl; exact absurd hq b1
          rw [bb1] at hs1
          by_cases a2 : (y.inUnder == e2) = true
          · rw [a2] at hs2; cases hs2; exact absurd (hmem_of_some rest e1 y.outUnder hs1).2 hno.1.2
          · have ba2 : (y.inUnder == e2) = false := by cases hq : (y.inUnder == e2); rfl; exact absurd hq a2
            rw [ba2] at hs2
            by_cases b2 : (y.inOver == e2) = true
            · rw [b2] at hs2; cases hs2; exact absurd (hmem_of_some rest e1 y.outOver hs1).2 hno.2.1
            · have bb2 : (y.inOver == e2) = false := by cases hq : (y.inOver == e2); rfl; exact absurd hq b2
              rw [bb2] at hs2
              exact ih hno.2.2 e1 e2 e' hs1 hs2
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨e', he'out, hs⟩ := htot_out D.xs e he
    exact ⟨e', (valid_inArcs_iff_outArcs D hV e').mpr he'out, hs⟩
  · cases hxs : D.xs with
    | nil => intro _ _ _ h; cases h
    | cons x0 rest =>
      have hne : D.xs ≠ [] := by rw [hxs]; intro h; cases h
      have hno := (valid_components D hne hV).2.1
      rw [← hxs]
      exact hinj_aux D.xs hno

private theorem traceComponentLen_of_min_period (xs : List Crossing) (U : List Nat)
    (hclosed : ∀ e ∈ U, ∃ e' ∈ U, nextArc xs e = some e')
    (start : Nat) (hstart : start ∈ U)
    (p : Nat) (hp : 1 ≤ p) (hper : iterOpt (nextArc xs) p start = start)
    (hmin : ∀ j, 1 ≤ j → j < p → iterOpt (nextArc xs) j start ≠ start) :
    ∀ (rem d fuel : Nat),
      1 ≤ rem → d + rem = p → rem ≤ fuel →
      traceComponentLen xs start fuel (iterOpt (nextArc xs) d start) d = p
  | 0, _, _, hrem, _, _ => by omega
  | 1, _, 0, _, _, hfuel => by omega
  | 1, d, fuel + 1, _, hsum, _ => by
    have hd : d + 1 = p := by omega
    have hcurU := iterOpt_mem U (nextArc xs) hclosed d start hstart
    obtain ⟨nxt, _, hstep⟩ := hclosed (iterOpt (nextArc xs) d start) hcurU
    have hnxt_eq : nxt = start := by
      have h1 : iterOpt (nextArc xs) (d + 1) start = nxt := by
        rw [iterOpt_add_mem U (nextArc xs) hclosed d 1 start hstart]
        unfold iterOpt
        rw [hstep]
        rfl
      rw [hd, hper] at h1; exact h1.symm
    unfold traceComponentLen
    rw [hstep, hnxt_eq]
    dsimp only
    rw [nat_beq_refl_pure]
    simp only [ite_true]
    exact hd
  | rem + 2, _, 0, _, _, hfuel => by omega
  | rem + 2, d, fuel + 1, _, hsum, hfuel => by
    have hcurU := iterOpt_mem U (nextArc xs) hclosed d start hstart
    obtain ⟨nxt, _, hstep⟩ := hclosed (iterOpt (nextArc xs) d start) hcurU
    have hnxt_eq : nxt = iterOpt (nextArc xs) (d + 1) start := by
      rw [iterOpt_add_mem U (nextArc xs) hclosed d 1 start hstart]
      unfold iterOpt
      rw [hstep]
      rfl
    have hne : nxt ≠ start := by rw [hnxt_eq]; exact hmin (d + 1) (by omega) (by omega)
    unfold traceComponentLen
    rw [hstep]
    dsimp only
    rw [nat_beq_false_of_ne hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [hnxt_eq]
    exact traceComponentLen_of_min_period xs U hclosed start hstart p hp hper hmin
      (rem + 1) (d + 1) fuel (by omega) (by omega) (by omega)

/-- **Validity Preservation under `crossingChange`:**
    For EVERY valid diagram `D` and EVERY `i < D.xs.length`, `(crossingChange D i).Valid`! -/
theorem crossingChange_preserves_valid (D : Diagram) (hV : D.Valid) (i : Nat) (hi : i < D.xs.length) :
    (crossingChange D i).Valid := by
  have hget : D.xs[i]? = some D.xs[i] := List.getElem?_eq_getElem hi
  let x := D.xs[i]
  have hD'_eq : crossingChange D i = ⟨D.xs.set i x.flip⟩ := by unfold crossingChange; rw [hget]
  have hDist : CrossingDistinctIO x := valid_crossingDistinctIO D hV x (List.getElem_mem hi)
  rcases hxs : D.xs with _ | ⟨x0, rest⟩
  · rw [hxs] at hi; exact absurd hi (Nat.not_lt_zero i)
  · have hne : D.xs ≠ [] := by rw [hxs]; intro h; cases h
    rcases valid_components D hne hV with ⟨hni, hno, hsub, htr, hfc⟩
    have hni' : NoDup (inArcs (crossingChange D i).xs) := by
      rw [hD'_eq]; exact noDup_inArcs_set_flip D.xs i x hget hni
    have hno' : NoDup (outArcs (crossingChange D i).xs) := by
      rw [hD'_eq]; exact noDup_outArcs_set_flip D.xs i x hget hno
    have hsub' : ∀ e ∈ inArcs (crossingChange D i).xs, e ∈ outArcs (crossingChange D i).xs := by
      intro e he
      rw [hD'_eq] at he ⊢
      exact (mem_outArcs_set_flip D.xs i x e hget).mpr (hsub e ((mem_inArcs_set_flip D.xs i x e hget).mp he))
    have hfc' : faceCount (crossingChange D i) = (crossingChange D i).xs.length + 2 := by
      rw [faceCount_crossingChange D hV i, hfc, hD'_eq]; simp
    have hnext_eq : nextArc (crossingChange D i).xs = nextArc D.xs := by
      funext e; rw [hD'_eq]; exact nextArc_set_flip D.xs i x e hget hDist
    have hna := nextArc_total_inj D hV
    have hx0_in : x0.a ∈ inArcs D.xs := by
      rw [hxs]; simp [inArcs, Crossing.inUnder]
    obtain ⟨p, hp1, hpU, hper, hmin⟩ := iterOpt_min_period (inArcs D.xs) (nextArc D.xs) hna.1 hna.2 x0.a hx0_in
    have htr_p : traceComponentLen D.xs x0.a (2 * D.xs.length + 1) x0.a 0 = p :=
      traceComponentLen_of_min_period D.xs (inArcs D.xs) hna.1 x0.a hx0_in p hp1 hper hmin p 0
        (2 * D.xs.length + 1) hp1 (Nat.zero_add p) (by rw [inArcs_length] at hpU; omega)
    have hp_eq : p = 2 * D.xs.length := by rw [← htr_p, htr x0 rest hxs]
    have horb_all : ∀ e ∈ inArcs D.xs, SameOrbit (nextArc D.xs) x0.a e := by
      let L := (List.range p).map (fun k => iterOpt (nextArc D.xs) k x0.a)
      have hLnd : NoDup L := by
        have haux : ∀ (a b : Nat),
            (∀ k1 k2, k1 < b → k2 < b → iterOpt (nextArc D.xs) (a + k1) x0.a = iterOpt (nextArc D.xs) (a + k2) x0.a → k1 = k2) →
            NoDup ((List.range b).map (fun k => iterOpt (nextArc D.xs) (a + k) x0.a)) := by
          intro a b
          induction b generalizing a with
          | zero => intro _; trivial
          | succ b ih =>
            intro hinj_b
            have hrange : List.range (b + 1) = 0 :: (List.range b).map (· + 1) := by
              clear hinj_b ih
              induction b with
              | zero => rfl
              | succ b ihb =>
                calc List.range (b + 1 + 1)
                    = List.range (b + 1) ++ [b + 1] := @List.range_succ (b + 1)
                  _ = (0 :: (List.range b).map (· + 1)) ++ [b + 1] := by rw [ihb]
                  _ = 0 :: ((List.range b).map (· + 1) ++ [b + 1]) := rfl
                  _ = 0 :: (List.range b ++ [b]).map (· + 1) := by rw [List.map_append]; rfl
                  _ = 0 :: (List.range (b + 1)).map (· + 1) := by rw [← @List.range_succ b]
            rw [hrange, List.map_cons, List.map_map]
            refine ⟨?_, ?_⟩
            · intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨k, hk, heq⟩
              have hk' : k < b := List.mem_range.mp hk
              have h0 := hinj_b (k + 1) 0 (Nat.succ_lt_succ hk') (Nat.zero_lt_succ b) heq
              omega
            · have hshift : (fun x => iterOpt (nextArc D.xs) (a + x) x0.a) ∘ (· + 1) =
                  fun k => iterOpt (nextArc D.xs) (a + 1 + k) x0.a := by
                funext k; show iterOpt (nextArc D.xs) (a + (k + 1)) x0.a = iterOpt (nextArc D.xs) (a + 1 + k) x0.a
                rw [show a + (k + 1) = a + 1 + k by omega]
              rw [hshift]
              exact ih (a + 1) (fun k1 k2 h1 h2 heq => by
                have h0 := hinj_b (k1 + 1) (k2 + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                  (by rw [show a + (k1 + 1) = a + 1 + k1 by omega, show a + (k2 + 1) = a + 1 + k2 by omega]; exact heq)
                omega)
        have h0 := haux 0 p (fun k1 k2 h1 h2 heq => by
          simp only [Nat.zero_add] at heq
          by_cases e12 : k1 = k2
          · exact e12
          · rcases Nat.lt_or_ge k1 k2 with hlt | hge
            · exfalso
              have hback : iterOpt (nextArc D.xs) (k2 - k1) x0.a = x0.a := by
                have h1' : iterOpt (nextArc D.xs) k1 (iterOpt (nextArc D.xs) (k2 - k1) x0.a) =
                    iterOpt (nextArc D.xs) k1 x0.a := by
                  rw [← iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 (k2 - k1) k1 x0.a hx0_in,
                    Nat.sub_add_cancel (Nat.le_of_lt hlt), heq]
                exact iterOpt_inj (inArcs D.xs) (nextArc D.xs) hna.1 hna.2 k1 _ _
                  (iterOpt_mem (inArcs D.xs) (nextArc D.xs) hna.1 (k2 - k1) x0.a hx0_in) hx0_in h1'
              exact hmin (k2 - k1) (by omega) (by omega) hback
            · exfalso
              have hback : iterOpt (nextArc D.xs) (k1 - k2) x0.a = x0.a := by
                have h1' : iterOpt (nextArc D.xs) k2 (iterOpt (nextArc D.xs) (k1 - k2) x0.a) =
                    iterOpt (nextArc D.xs) k2 x0.a := by
                  rw [← iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 (k1 - k2) k2 x0.a hx0_in,
                    Nat.sub_add_cancel hge, ← heq]
                exact iterOpt_inj (inArcs D.xs) (nextArc D.xs) hna.1 hna.2 k2 _ _
                  (iterOpt_mem (inArcs D.xs) (nextArc D.xs) hna.1 (k1 - k2) x0.a hx0_in) hx0_in h1'
              exact hmin (k1 - k2) (by omega) (by omega) hback)
        simpa [L] using h0
      have hLlen : L.length = (inArcs D.xs).length := by simp [L, hp_eq, inArcs_length]
      have hLsub : ∀ e ∈ L, e ∈ inArcs D.xs := by
        intro e he
        rw [List.mem_map] at he
        rcases he with ⟨k, _, rfl⟩
        exact iterOpt_mem (inArcs D.xs) (nextArc D.xs) hna.1 k x0.a hx0_in
      intro e he
      have heL : e ∈ L := noDup_subset_eq_length_mem L (inArcs D.xs) hLnd hLlen hLsub e he
      rw [List.mem_map] at heL
      rcases heL with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    have htr_any : ∀ e ∈ inArcs D.xs,
        traceComponentLen (crossingChange D i).xs e (2 * (crossingChange D i).xs.length + 1) e 0 =
          2 * (crossingChange D i).xs.length := by
      intro e he
      obtain ⟨k, rfl⟩ := horb_all e he
      have hper_e : iterOpt (nextArc D.xs) p (iterOpt (nextArc D.xs) k x0.a) =
          iterOpt (nextArc D.xs) k x0.a := by
        rw [← iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 k p x0.a hx0_in,
          Nat.add_comm k p, iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 p k x0.a hx0_in, hper]
      have hmin_e : ∀ j, 1 ≤ j → j < p →
          iterOpt (nextArc D.xs) j (iterOpt (nextArc D.xs) k x0.a) ≠ iterOpt (nextArc D.xs) k x0.a := by
        intro j hj1 hj2 heq
        rw [← iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 k j x0.a hx0_in,
          Nat.add_comm k j, iterOpt_add_mem (inArcs D.xs) (nextArc D.xs) hna.1 j k x0.a hx0_in] at heq
        have h0 := iterOpt_inj (inArcs D.xs) (nextArc D.xs) hna.1 hna.2 k _ _
          (iterOpt_mem (inArcs D.xs) (nextArc D.xs) hna.1 j x0.a hx0_in) hx0_in heq
        exact hmin j hj1 hj2 h0
      have hlen' : (crossingChange D i).xs.length = D.xs.length := by rw [hD'_eq]; simp
      rw [hlen']
      have htr_eq : ∀ fuel cur steps,
          traceComponentLen (crossingChange D i).xs (iterOpt (nextArc D.xs) k x0.a) fuel cur steps =
          traceComponentLen D.xs (iterOpt (nextArc D.xs) k x0.a) fuel cur steps := by
        intro fuel
        induction fuel with
        | zero => intro _ _; rfl
        | succ fuel ih =>
          intro cur steps
          unfold traceComponentLen
          rw [hnext_eq]
          cases nextArc D.xs cur with
          | none => rfl
          | some nxt =>
            dsimp only
            cases (nxt == iterOpt (nextArc D.xs) k x0.a)
            · simp only [Bool.false_eq_true, ite_false]; exact ih nxt (steps + 1)
            · simp only [ite_true]
      rw [htr_eq]
      exact (traceComponentLen_of_min_period D.xs (inArcs D.xs) hna.1 _ he p hp1 hper_e hmin_e
        p 0 (2 * D.xs.length + 1) hp1 (Nat.zero_add p) (by rw [hp_eq]; omega)).trans hp_eq
    have hxs'_cons : ∃ y0 rest', (crossingChange D i).xs = y0 :: rest' := by
      cases hc : (crossingChange D i).xs with
      | nil =>
        have hlen' : (crossingChange D i).xs.length = D.xs.length := by rw [hD'_eq]; simp
        rw [hc, hxs] at hlen'; cases hlen'
      | cons y0 rest' => exact ⟨y0, rest', rfl⟩
    obtain ⟨y0, rest', hy0⟩ := hxs'_cons
    unfold Diagram.Valid Diagram.isValid
    rw [hy0]
    dsimp only
    rw [← hy0]
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    have hy0_in : y0.a ∈ inArcs D.xs := by
      have hm : y0.a ∈ inArcs (crossingChange D i).xs := by rw [hy0]; simp [inArcs, Crossing.inUnder]
      rw [hD'_eq] at hm
      exact (mem_inArcs_set_flip D.xs i x y0.a hget).mp hm
    refine ⟨⟨⟨⟨(nodupNat_iff_noDup _).mpr hni', (nodupNat_iff_noDup _).mpr hno'⟩,
      fun e he => (contains_eq_true_iff_mem _ e).mpr (hsub' e he)⟩,
      htr_any y0.a hy0_in⟩, hfc'⟩

/-! ### Master OP-1 Induction Driver (`not_unknotsIn_two_of_rm_invariant`) -/

theorem rmStep_preserves_valid {D D' : Diagram} (h : RMStep D D') : D.Valid ∧ D'.Valid := by
  cases h with
  | iso _ _ _ hV hV' _ _ _ => exact ⟨hV, hV'⟩
  | r1_last _ _ hV _ => exact ⟨hV, trivial_valid⟩
  | r1_cons _ _ _ hV hV' _ _ _ => exact ⟨hV, hV'⟩
  | r2_cons _ _ _ _ _ _ hV hV' _ _ _ _ _ _ => exact ⟨hV, hV'⟩
  | r3_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hV' _ _ _ _ => exact ⟨hV, hV'⟩

theorem rmEquiv_preserves_valid {D D' : Diagram} (h : RMEquiv D D') : D.Valid → D'.Valid := by
  induction h with
  | refl _ => exact id
  | step hs => intro _; exact (rmStep_preserves_valid hs).2
  | symm _ ih =>
    intro hV'
    clear ih
    have hboth : ∀ {A B : Diagram}, RMEquiv A B → (A.Valid ↔ B.Valid) := by
      intro A B hr
      induction hr with
      | refl _ => exact Iff.rfl
      | step hs =>
        rcases rmStep_preserves_valid hs with ⟨hA, hB⟩
        exact ⟨fun _ => hB, fun _ => hA⟩
      | symm _ ih' => exact ih'.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hboth ‹_›).mpr hV'
  | trans _ _ ih1 ih2 => exact fun hV => ih2 (ih1 hV)

/-- Elementary Reidemeister invariance & coloring-transport interface
    (the exact theorem proved by `OP1-Fresh-A` in `GoeritzMoves.lean`). -/
def RMGLInvariant : Prop :=
  (∀ D D' : Diagram, RMStep D D' →
    ∀ c : HalfEdge → Bool, ColoringValid D c →
      ∃ c' : HalfEdge → Bool, ColoringValid D' c' ∧ glSig D' c' = glSig D c) ∧
  (∀ D D' : Diagram, RMStep D D' →
    ∀ c' : HalfEdge → Bool, ColoringValid D' c' →
      ∃ c : HalfEdge → Bool, ColoringValid D c ∧ glSig D c = glSig D' c')

/-- Transport of valid checkerboard 2-colorings and `glSig` across arbitrary `RMEquiv` chains. -/
theorem rmEquiv_glSig_transport (hRM : RMGLInvariant) {D D' : Diagram} (h : RMEquiv D D') :
    (∀ c : HalfEdge → Bool, ColoringValid D c →
      ∃ c' : HalfEdge → Bool, ColoringValid D' c' ∧ glSig D' c' = glSig D c) ∧
    (∀ c' : HalfEdge → Bool, ColoringValid D' c' →
      ∃ c : HalfEdge → Bool, ColoringValid D c ∧ glSig D c = glSig D' c') := by
  induction h with
  | refl _ =>
    exact ⟨fun c hc => ⟨c, hc, rfl⟩, fun c hc => ⟨c, hc, rfl⟩⟩
  | step hs =>
    exact ⟨hRM.1 _ _ hs, hRM.2 _ _ hs⟩
  | symm _ ih =>
    exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun c hc => ?_, fun c'' hc'' => ?_⟩
    · obtain ⟨c', hc', heq1⟩ := ih1.1 c hc
      obtain ⟨c'', hc'', heq2⟩ := ih2.1 c' hc'
      exact ⟨c'', hc'', heq2.trans heq1⟩
    · obtain ⟨c', hc', heq2⟩ := ih2.2 c'' hc''
      obtain ⟨c, hc, heq1⟩ := ih1.2 c' hc'
      exact ⟨c, hc, heq1.trans heq2⟩

/-- **Master `Reach k D` Signature Lower Bound:**
    Under `RMGLInvariant`, any valid diagram `D` with valid coloring `c` that unknots in `k`
    crossing changes satisfies `|glSig D c| ≤ 2 * k`. -/
theorem reach_glSig_bound (hRM : RMGLInvariant) :
    ∀ {k : Nat} {D : Diagram}, D.Valid → Reach k D →
      ∀ c : HalfEdge → Bool, ColoringValid D c → Int.natAbs (glSig D c) ≤ 2 * k
  | 0, D, _, Reach.done hEq, c, hc => by
    obtain ⟨c', _, heq⟩ := (rmEquiv_glSig_transport hRM hEq).1 c hc
    rw [glSig_trivial c'] at heq
    rw [← heq]
    exact Nat.le_refl 0
  | k + 1, D, hV, Reach.step i hEq hi hNext, c, hc => by
    have hV' : _ := rmEquiv_preserves_valid hEq hV
    obtain ⟨c', hc', heq⟩ := (rmEquiv_glSig_transport hRM hEq).1 c hc
    have hDist : ∀ x, _[i]? = some x → CrossingDistinctIO x := fun x hget => by
      rw [List.getElem?_eq_getElem hi] at hget
      cases hget
      exact valid_crossingDistinctIO _ hV' _ (List.getElem_mem hi)
    have hcc_col : ColoringValid (crossingChange _ i) c' :=
      crossingChange_preserves_coloringValid _ i c' hc' hDist
    have hcc_val : (crossingChange _ i).Valid :=
      crossingChange_preserves_valid _ hV' i hi
    have hstep_b := glSig_crossingChange_bound _ hV' i hi c' hc'
    have hih := reach_glSig_bound hRM hcc_val hNext c' hcc_col
    rw [← heq]
    omega

/-- **MASTER OP-1 LOWER-BOUND THEOREM (CONDITIONAL ONLY ON `RMGLInvariant` FROM `GoeritzMoves.lean`):**
    `¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`! -/
theorem not_unknotsIn_two_of_rm_invariant (hRM : RMGLInvariant) :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, hreach⟩
    have hb := reach_glSig_bound hRM D71_valid hreach c71_B D71_cB_valid
    rw [glSig_D71_B] at hb
    omega
  · rintro ⟨j, hj, hreach⟩
    have hb := reach_glSig_bound hRM D71bar_valid hreach c71bar_W D71bar_cW_valid
    rw [glSig_D71bar_W] at hb
    omega

end OP1GoeritzBridge

