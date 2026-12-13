-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
/-
  UniversalRamsey.HalesJewett
  Pillar 4: Choice-free Init-only proof of Shelah's 1988 Primitive-Recursive
  Hales-Jewett Theorem for ALL alphabet sizes k >= 1 and ALL color counts c >= 1:
    - Exact combinatorial lines and non-degeneracy
    - Block combinatorial subspace embeddings (`CubeEmb`)
    - Shelah's Primitive-Recursive Cube Lemma (`shelah_cube_lemma`)
    - Hybrid coordinate-flip invariance (`zero_to_last_invariant`)
    - Universal Shelah Hales-Jewett Theorem (`hales_jewett_shelah_all_kc`)
-/
import UniversalRamsey.Combinatorics

namespace UniversalRamsey

/-- A word of length `n` over alphabet `Fin k`. -/
abbrev Word (k n : Nat) := Fin n → Fin k

/-- A combinatorial line pattern in `[k]^n`: `none` = wildcard `*`, `some a` = fixed letter `a`. -/
abbrev Pattern (k n : Nat) := Fin n → Option (Fin k)

/-- Evaluate a combinatorial line pattern at letter `x : Fin k`. -/
def evalLine {k n : Nat} (pat : Pattern k n) (x : Fin k) : Word k n :=
  fun i => match pat i with
    | none => x
    | some a => a

/-- A pattern is non-degenerate if it has at least one wildcard coordinate. -/
def IsNonDegenerate {k n : Nat} (pat : Pattern k n) : Prop :=
  ∃ i : Fin n, pat i = none

/-- A combinatorial line is monochromatic of color `j` under `col`. -/
def IsMonoLine {k n c : Nat} (col : Word k n → Fin c) (pat : Pattern k n) (j : Fin c) : Prop :=
  IsNonDegenerate pat ∧ ∀ x : Fin k, col (evalLine pat x) = j

/-! ## Word and Pattern Concatenation / Coordinate Operations -/

def wordConcat {k m n : Nat} (u : Word k m) (v : Word k n) : Word k (m + n) :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by omega⟩

def wordLeft {k m n : Nat} (w : Word k (m + n)) : Word k m :=
  fun i => w ⟨i.val, by omega⟩

def wordRight {k m n : Nat} (w : Word k (m + n)) : Word k n :=
  fun i => w ⟨m + i.val, by omega⟩

def patConcat {k m n : Nat} (p1 : Pattern k m) (p2 : Pattern k n) : Pattern k (m + n) :=
  fun i => if h : i.val < m then p1 ⟨i.val, h⟩ else p2 ⟨i.val - m, by omega⟩

def wordCons {k n : Nat} (x : Fin k) (w : Word k n) : Word k (n + 1) :=
  Fin.cases x w

def setCoord {k n : Nat} (w : Word k n) (j : Fin n) (x : Fin k) : Word k n :=
  fun i => if i = j then x else w i

theorem wordLeft_concat {k m n : Nat} (u : Word k m) (v : Word k n) :
    wordLeft (wordConcat u v) = u := by
  funext i
  simp only [wordLeft, wordConcat, i.isLt, dite_true]

theorem wordRight_concat {k m n : Nat} (u : Word k m) (v : Word k n) :
    wordRight (wordConcat u v) = v := by
  funext i
  have hnot : ¬(m + i.val < m) := by omega
  simp only [wordRight, wordConcat, hnot, dite_false]
  have hsub : m + i.val - m = i.val := by omega
  exact congrArg v (Fin.ext hsub)

theorem evalLine_patConcat {k m n : Nat} (p1 : Pattern k m) (p2 : Pattern k n) (x : Fin k) :
    evalLine (patConcat p1 p2) x = wordConcat (evalLine p1 x) (evalLine p2 x) := by
  funext i
  by_cases h : i.val < m
  · simp only [evalLine, patConcat, wordConcat, h, dite_true]
  · simp only [evalLine, patConcat, wordConcat, h, dite_false]

/-! ## Shelah Step Words and Shelah Patterns in `[k + 1]^n` -/

def zeroFin (k : Nat) : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
def lastFin (k : Nat) : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩

/-- Step word with `a` leading copies of `lastFin k` followed by `n - a` copies of `zeroFin k`. -/
def stepWord (k n : Nat) (a : Fin (n + 1)) : Word (k + 1) n :=
  fun i => if i.val < a.val then lastFin k else zeroFin k

/-- Shelah line pattern: `lastFin k` on `[0, a)`, wildcard `*` on `[a, b)`, `zeroFin k` on `[b, n)`. -/
def shelahPat (k n : Nat) (a b : Fin (n + 1)) : Pattern (k + 1) n :=
  fun i =>
    if i.val < a.val then some (lastFin k)
    else if i.val < b.val then none
    else some (zeroFin k)

theorem shelahPat_nondeg {k n : Nat} {a b : Fin (n + 1)} (hab : a.val < b.val) :
    IsNonDegenerate (shelahPat k n a b) := by
  refine ⟨⟨a.val, by omega⟩, ?_⟩
  simp only [shelahPat]
  have h1 : ¬(a.val < a.val) := Nat.lt_irrefl a.val
  simp only [h1, hab, ite_false, ite_true]

theorem evalLine_shelahPat_zero {k n : Nat} {a b : Fin (n + 1)} :
    evalLine (shelahPat k n a b) (zeroFin k) = stepWord k n a := by
  funext i
  simp only [evalLine, shelahPat, stepWord]
  by_cases h1 : i.val < a.val
  · simp [h1]
  · by_cases h2 : i.val < b.val
    · simp [h1, h2]
    · simp [h1, h2]

theorem evalLine_shelahPat_last {k n : Nat} {a b : Fin (n + 1)} (hab : a.val < b.val) :
    evalLine (shelahPat k n a b) (lastFin k) = stepWord k n b := by
  funext i
  simp only [evalLine, shelahPat, stepWord]
  by_cases h1 : i.val < a.val
  · have h2 : i.val < b.val := Nat.lt_trans h1 hab
    simp [h1, h2]
  · by_cases h2 : i.val < b.val
    · simp [h1, h2]
    · simp [h1, h2]

/-! ## Block Combinatorial Subspace Embeddings (`CubeEmb`) -/

/-- A sequence of `r` disjoint non-degenerate combinatorial line patterns concatenating
    to a combinatorial subspace of dimension `r` inside `[k]^D`. -/
inductive CubeEmb (k : Nat) : Nat → Nat → Type where
  | nil : CubeEmb k 0 0
  | cons {n r D : Nat} (pat : Pattern k n) (hnd : IsNonDegenerate pat)
      (tail : CubeEmb k r D) : CubeEmb k (r + 1) (n + D)

/-- Map a coordinate word `w : Word k r` into the ambient cube `Word k D`. -/
def evalCube {k : Nat} : ∀ {r D : Nat}, CubeEmb k r D → Word k r → Word k D
  | 0, 0, .nil, _ => fun i => Fin.elim0 i
  | _ + 1, _, .cons pat _ tail, w =>
      wordConcat (evalLine pat (w ⟨0, Nat.zero_lt_succ _⟩))
        (evalCube tail (fun i => w i.succ))

/-- Lift a pattern `p : Pattern k r` along a `CubeEmb k r D` to an ambient `Pattern k D`. -/
def composePat {k : Nat} : ∀ {r D : Nat}, CubeEmb k r D → Pattern k r → Pattern k D
  | 0, 0, .nil, _ => fun i => Fin.elim0 i
  | _ + 1, _, .cons pat _ tail, p =>
      let headPat : Pattern k _ := match p ⟨0, Nat.zero_lt_succ _⟩ with
        | none => pat
        | some a => fun i => some (evalLine pat a i)
      patConcat headPat (composePat tail (fun i => p i.succ))

theorem evalLine_composePat {k : Nat} :
    ∀ {r D : Nat} (E : CubeEmb k r D) (p : Pattern k r) (x : Fin k),
      evalLine (composePat E p) x = evalCube E (evalLine p x)
  | 0, 0, .nil, _, _ => by funext i; exact Fin.elim0 i
  | r + 1, _, .cons pat hnd tail, p, x => by
      simp only [composePat, evalCube, evalLine_patConcat]
      have htail := evalLine_composePat tail (fun i => p i.succ) x
      have hhead : evalLine (match p ⟨0, Nat.zero_lt_succ r⟩ with
          | none => pat
          | some a => fun i => some (evalLine pat a i)) x =
          evalLine pat (evalLine p x ⟨0, Nat.zero_lt_succ r⟩) := by
        simp only [evalLine]
        cases hp0 : p ⟨0, Nat.zero_lt_succ r⟩ with
        | none => rfl
        | some a => rfl
      have htailEq : (fun i : Fin r => evalLine p x i.succ) = evalLine (fun i : Fin r => p i.succ) x := by
        funext i; rfl
      rw [hhead, htail, htailEq]

theorem composePat_nondeg {k : Nat} :
    ∀ {r D : Nat} (E : CubeEmb k r D) (p : Pattern k r),
      IsNonDegenerate p → IsNonDegenerate (composePat E p)
  | 0, 0, .nil, _, ⟨i, _⟩ => Fin.elim0 i
  | r + 1, _, .cons (n := n) pat hnd tail, p, ⟨j, hj⟩ => by
      cases j using Fin.cases with
      | zero =>
          rcases hnd with ⟨i0, hi0⟩
          refine ⟨⟨i0.val, by omega⟩, ?_⟩
          change (if h : i0.val < n then
            (match p ⟨0, Nat.zero_lt_succ r⟩ with | none => pat | some a => fun i => some (evalLine pat a i)) ⟨i0.val, h⟩
            else composePat tail (fun i => p i.succ) ⟨i0.val - n, by omega⟩) = none
          rw [dite_eq_left i0.isLt]
          change (match p 0 with | none => pat | some a => fun i => some (evalLine pat a i)) i0 = none
          rw [hj]
          exact hi0
      | succ j' =>
          have ih := composePat_nondeg tail (fun i => p i.succ) ⟨j', hj⟩
          rcases ih with ⟨i1, hi1⟩
          refine ⟨⟨n + i1.val, by omega⟩, ?_⟩
          have hnot : ¬(n + i1.val < n) := by omega
          change (if h : n + i1.val < n then
            (match p ⟨0, Nat.zero_lt_succ r⟩ with | none => pat | some a => fun i => some (evalLine pat a i)) ⟨n + i1.val, h⟩
            else composePat tail (fun i => p i.succ) ⟨n + i1.val - n, by omega⟩) = none
          rw [dite_eq_right hnot]
          have hsub : (⟨n + i1.val - n, by omega⟩ : Fin _) = i1 := Fin.ext (Nat.add_sub_cancel_left n i1.val)
          rw [hsub]
          exact hi1

/-! ## Shelah's Primitive-Recursive Cube Lemma (1988) -/

/-- Primitive-recursive Shelah dimension `shelahDim k c r ctx` for `r` blocks over alphabet
    `k + 1`, `c` colors, and `ctx` auxiliary reduced coordinates. -/
def shelahDim (k c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, ctx =>
      let dTail := shelahDim k c r (ctx + 1)
      c ^ ((k + 1) ^ (dTail + ctx)) + dTail

/-- Inductive core of Shelah's Cube Lemma with auxiliary context `ctx`. -/
theorem shelah_cube_aux (k c : Nat) :
    ∀ (r ctx : Nat)
      (col : Word (k + 1) (shelahDim k c r ctx) → Word (k + 1) ctx → Fin c),
      ∃ E : CubeEmb (k + 1) r (shelahDim k c r ctx),
        ∀ (j : Fin r) (w : Word (k + 1) r) (u : Word (k + 1) ctx),
          col (evalCube E (setCoord w j (zeroFin k))) u =
          col (evalCube E (setCoord w j (lastFin k))) u
  | 0, _, _ => ⟨CubeEmb.nil, fun j => Fin.elim0 j⟩
  | r + 1, ctx, col => by
      let dTail := shelahDim k c r (ctx + 1)
      let n := c ^ ((k + 1) ^ (dTail + ctx))
      -- Step 1: Pigeonhole over profiles of the head block of length `n`.
      let prof : Fin (n + 1) → Word (k + 1) (dTail + ctx) → Fin c :=
        fun a uv => col (wordConcat (stepWord k n a) (wordLeft uv)) (wordRight uv)
      rcases fin_pigeonhole_word_colorings (Nat.zero_lt_succ k) prof with ⟨a, b, hab, hprof⟩
      let patHead := shelahPat k n a b
      have hndHead : IsNonDegenerate patHead := shelahPat_nondeg hab
      have hHeadInv : ∀ (wTail : Word (k + 1) dTail) (u : Word (k + 1) ctx),
          col (wordConcat (evalLine patHead (zeroFin k)) wTail) u =
          col (wordConcat (evalLine patHead (lastFin k)) wTail) u := by
        intro wTail u
        rw [evalLine_shelahPat_zero, evalLine_shelahPat_last hab]
        have heq := hprof (wordConcat wTail u)
        dsimp only [prof] at heq
        rwa [wordLeft_concat, wordRight_concat] at heq
      -- Step 2: Recurse on the remaining `r` blocks with context `ctx + 1`.
      let colTail : Word (k + 1) dTail → Word (k + 1) (ctx + 1) → Fin c :=
        fun wTail xu => col (wordConcat (evalLine patHead (xu ⟨0, Nat.zero_lt_succ ctx⟩)) wTail)
          (fun i => xu i.succ)
      rcases shelah_cube_aux k c r (ctx + 1) colTail with ⟨E_tail, hTailInv⟩
      refine ⟨CubeEmb.cons patHead hndHead E_tail, ?_⟩
      intro j w u
      cases j using Fin.cases with
      | zero =>
          change col (wordConcat (evalLine patHead (setCoord w 0 (zeroFin k) ⟨0, Nat.zero_lt_succ r⟩))
                (evalCube E_tail (fun i => setCoord w 0 (zeroFin k) i.succ))) u =
              col (wordConcat (evalLine patHead (setCoord w 0 (lastFin k) ⟨0, Nat.zero_lt_succ r⟩))
                (evalCube E_tail (fun i => setCoord w 0 (lastFin k) i.succ))) u
          have hz0 : setCoord w 0 (zeroFin k) ⟨0, Nat.zero_lt_succ r⟩ = zeroFin k := by
            simp [setCoord]
          have hl0 : setCoord w 0 (lastFin k) ⟨0, Nat.zero_lt_succ r⟩ = lastFin k := by
            simp [setCoord]
          have htailEq1 : (fun i : Fin r => setCoord w 0 (zeroFin k) i.succ) = (fun i : Fin r => w i.succ) := by
            funext i
            simp only [setCoord]
            have hne : i.succ ≠ (0 : Fin (r + 1)) := Fin.succ_ne_zero i
            simp [hne]
          have htailEq2 : (fun i : Fin r => setCoord w 0 (lastFin k) i.succ) = (fun i : Fin r => w i.succ) := by
            funext i
            simp only [setCoord]
            have hne : i.succ ≠ (0 : Fin (r + 1)) := Fin.succ_ne_zero i
            simp [hne]
          rw [hz0, hl0, htailEq1, htailEq2]
          exact hHeadInv (evalCube E_tail (fun i => w i.succ)) u
      | succ j' =>
          change col (wordConcat (evalLine patHead (setCoord w j'.succ (zeroFin k) ⟨0, Nat.zero_lt_succ r⟩))
                (evalCube E_tail (fun i => setCoord w j'.succ (zeroFin k) i.succ))) u =
              col (wordConcat (evalLine patHead (setCoord w j'.succ (lastFin k) ⟨0, Nat.zero_lt_succ r⟩))
                (evalCube E_tail (fun i => setCoord w j'.succ (lastFin k) i.succ))) u
          have hne0 : (0 : Fin (r + 1)) ≠ j'.succ :=
            (Fin.succ_ne_zero j').symm
          have hz0 : setCoord w j'.succ (zeroFin k) ⟨0, Nat.zero_lt_succ r⟩ = w ⟨0, Nat.zero_lt_succ r⟩ := by
            simp [setCoord, hne0]
          have hl0 : setCoord w j'.succ (lastFin k) ⟨0, Nat.zero_lt_succ r⟩ = w ⟨0, Nat.zero_lt_succ r⟩ := by
            simp [setCoord, hne0]
          have htailZ : (fun i : Fin r => setCoord w j'.succ (zeroFin k) i.succ) =
              setCoord (fun i : Fin r => w i.succ) j' (zeroFin k) := by
            funext i
            simp only [setCoord]
            by_cases h : i = j'
            · subst h; simp
            · have hne : i.succ ≠ j'.succ := fun heq => h (Fin.succ_inj.mp heq)
              simp [h, hne]
          have htailL : (fun i : Fin r => setCoord w j'.succ (lastFin k) i.succ) =
              setCoord (fun i : Fin r => w i.succ) j' (lastFin k) := by
            funext i
            simp only [setCoord]
            by_cases h : i = j'
            · subst h; simp
            · have hne : i.succ ≠ j'.succ := fun heq => h (Fin.succ_inj.mp heq)
              simp [h, hne]
          rw [hz0, hl0, htailZ, htailL]
          have hres := hTailInv j' (fun i => w i.succ) (wordCons (w ⟨0, Nat.zero_lt_succ r⟩) u)
          dsimp only [colTail, wordCons] at hres
          have h0 : Fin.cases (w ⟨0, Nat.zero_lt_succ r⟩) u ⟨0, Nat.zero_lt_succ ctx⟩ =
              w ⟨0, Nat.zero_lt_succ r⟩ := rfl
          have hs : (fun i : Fin ctx => Fin.cases (w ⟨0, Nat.zero_lt_succ r⟩) u i.succ) = u := by
            funext i; rfl
          rwa [h0, hs] at hres

/-- **Shelah's Cube Lemma (`shelah_cube_lemma`):**
    For all `k, c, m`, any `c`-coloring of `[k + 1]^(shelahDim k c m 0)` admits an `m`-dimensional
    combinatorial cube embedding `E` whose color is invariant under flipping any single coordinate
    between `zeroFin k` and `lastFin k`. -/
theorem shelah_cube_lemma (k c m : Nat) (col : Word (k + 1) (shelahDim k c m 0) → Fin c) :
    ∃ E : CubeEmb (k + 1) m (shelahDim k c m 0),
      ∀ (j : Fin m) (w : Word (k + 1) m),
        col (evalCube E (setCoord w j (zeroFin k))) =
        col (evalCube E (setCoord w j (lastFin k))) := by
  rcases shelah_cube_aux k c m 0 (fun w _ => col w) with ⟨E, hE⟩
  exact ⟨E, fun j w => hE j w (fun i => Fin.elim0 i)⟩

/-! ## Hybrid Coordinate-Flip Invariance (`0 -> last`) -/

/-- Lift a pattern from alphabet `Fin k` into alphabet `Fin (k + 1)` via `Fin.castSucc`. -/
def liftPattern {k m : Nat} (pat : Pattern k m) : Pattern (k + 1) m :=
  fun i => Option.map Fin.castSucc (pat i)

theorem liftPattern_nondeg {k m : Nat} {pat : Pattern k m} (hnd : IsNonDegenerate pat) :
    IsNonDegenerate (liftPattern pat) := by
  rcases hnd with ⟨i, hi⟩
  exact ⟨i, by simp [liftPattern, hi]⟩

/-- Hybrid word agreeing with `evalLine (liftPattern pat) (lastFin k)` on `< t`
    and with `evalLine (liftPattern pat) (zeroFin k)` on `>= t`. -/
def hybridWord {k m : Nat} (pat : Pattern k m) (t : Nat) : Word (k + 1) m :=
  fun i => match pat i with
    | some a => a.castSucc
    | none => if i.val < t then lastFin k else zeroFin k

theorem hybridWord_zero {k m : Nat} (pat : Pattern k m) :
    hybridWord pat 0 = evalLine (liftPattern pat) (zeroFin k) := by
  funext i
  simp only [hybridWord, evalLine, liftPattern]
  cases pat i <;> simp

theorem hybridWord_full {k m : Nat} (pat : Pattern k m) :
    hybridWord pat m = evalLine (liftPattern pat) (lastFin k) := by
  funext i
  simp only [hybridWord, evalLine, liftPattern, i.isLt, ite_true]
  cases pat i <;> rfl

/-- If `f` is invariant under flipping any single coordinate between `zeroFin k` and `lastFin k`,
    then `f` assigns the same color to `evalLine (liftPattern pat) (zeroFin k)` and
    `evalLine (liftPattern pat) (lastFin k)`. -/
theorem zero_to_last_invariant {k m c : Nat} (f : Word (k + 1) m → Fin c)
    (hInv : ∀ (j : Fin m) (w : Word (k + 1) m),
      f (setCoord w j (zeroFin k)) = f (setCoord w j (lastFin k)))
    (pat : Pattern k m) :
    f (evalLine (liftPattern pat) (zeroFin k)) = f (evalLine (liftPattern pat) (lastFin k)) := by
  have hstep : ∀ t : Nat, t ≤ m → f (hybridWord pat 0) = f (hybridWord pat t) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        rw [ih (Nat.le_of_succ_le ht)]
        let j : Fin m := ⟨t, ht⟩
        cases hpatj : pat j with
        | some a =>
            have heq : hybridWord pat t = hybridWord pat (t + 1) := by
              funext i
              simp only [hybridWord]
              by_cases hij : i = j
              · subst hij; rw [hpatj]
              · have hne : i.val ≠ t := fun h => hij (Fin.ext h)
                cases pat i with
                | some b => rfl
                | none =>
                    by_cases hlt : i.val < t
                    · have hlt2 : i.val < t + 1 := Nat.lt_succ_of_lt hlt
                      simp [hlt, hlt2]
                    · have hlt2 : ¬(i.val < t + 1) := by omega
                      simp [hlt, hlt2]
            rw [heq]
        | none =>
            have hleft : hybridWord pat t = setCoord (hybridWord pat t) j (zeroFin k) := by
              funext i
              simp only [setCoord]
              by_cases hij : i = j
              · subst hij
                simp only [hybridWord, hpatj, ite_true]
                have hnotlt : ¬(j.val < t) := Nat.lt_irrefl t
                simp only [hnotlt, ite_false]
              · simp [hij]
            have hright : hybridWord pat (t + 1) = setCoord (hybridWord pat t) j (lastFin k) := by
              funext i
              simp only [setCoord, hybridWord]
              by_cases hij : i = j
              · subst hij
                simp only [hpatj, ite_true]
                have hlt : j.val < t + 1 := Nat.lt_succ_self t
                simp only [hlt, ite_true]
              · have hne : i.val ≠ t := fun h => hij (Fin.ext h)
                simp only [hij, ite_false]
                cases pat i with
                | some b => rfl
                | none =>
                    by_cases hlt : i.val < t
                    · have hlt2 : i.val < t + 1 := Nat.lt_succ_of_lt hlt
                      simp [hlt, hlt2]
                    · have hlt2 : ¬(i.val < t + 1) := by omega
                      simp [hlt, hlt2]
            rw [hleft, hright]
            exact hInv j (hybridWord pat t)
  rw [← hybridWord_zero pat, ← hybridWord_full pat]
  exact hstep m (Nat.le_refl m)

/-! ## Universal Shelah Primitive-Recursive Hales-Jewett Theorem -/

/-- Primitive-recursive Shelah Hales-Jewett number `HJ k c`. -/
def HJ : Nat → Nat → Nat
  | 0, _ => 1
  | 1, _ => 1
  | k + 2, c => shelahDim (k + 1) c (HJ (k + 1) c) 0

/-- **THEOREM 4 — Universal Shelah Primitive-Recursive Hales-Jewett Theorem
    (`hales_jewett_shelah_all_kc`):**
    For EVERY alphabet size `k >= 1` and EVERY color count `c >= 1`, every `c`-coloring
    of the combinatorial cube `[k]^(HJ k c)` contains a monochromatic non-degenerate
    combinatorial line. -/
theorem hales_jewett_shelah_all_kc :
    ∀ (k c : Nat), 1 ≤ k → 1 ≤ c →
      ∀ (col : Word k (HJ k c) → Fin c),
        ∃ pat : Pattern k (HJ k c), ∃ j : Fin c, IsMonoLine col pat j
  | 0, _, hk, _, _ => absurd hk (by omega)
  | 1, c, _, _, col => by
      let pat : Pattern 1 1 := fun _ => none
      let j : Fin c := col (evalLine pat ⟨0, Nat.zero_lt_one⟩)
      refine ⟨pat, j, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, ?_⟩
      intro x
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hx]
  | k + 2, c, _, hc, col => by
      -- Let `m = HJ (k + 1) c`; ambient dimension is `shelahDim (k + 1) c m 0`.
      let m := HJ (k + 1) c
      change ∃ pat : Pattern (k + 2) (shelahDim (k + 1) c m 0), ∃ j : Fin c,
        IsMonoLine col pat j
      rcases shelah_cube_lemma (k + 1) c m col with ⟨E, hEinv⟩
      let f : Word (k + 2) m → Fin c := fun w => col (evalCube E w)
      let colSub : Word (k + 1) m → Fin c := fun w => f (fun i => (w i).castSucc)
      rcases hales_jewett_shelah_all_kc (k + 1) c (by omega) hc colSub with
        ⟨patSub, j, hndSub, hmonoSub⟩
      let patLift : Pattern (k + 2) m := liftPattern patSub
      have hLiftMono : ∀ x : Fin (k + 2), f (evalLine patLift x) = j := by
        intro x
        by_cases hlt : x.val < k + 1
        · let x' : Fin (k + 1) := ⟨x.val, hlt⟩
          have hxEq : x = x'.castSucc := Fin.ext rfl
          rw [hxEq]
          have hword : evalLine patLift x'.castSucc = (fun i => (evalLine patSub x' i).castSucc) := by
            funext i
            simp only [evalLine, patLift, liftPattern]
            cases patSub i <;> rfl
          rw [hword]
          exact hmonoSub x'
        · have hxLast : x = lastFin (k + 1) := Fin.ext (by change x.val = k + 1; omega)
          rw [hxLast, ← zero_to_last_invariant f hEinv patSub]
          have h0Eq : zeroFin (k + 1) = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc :=
            Fin.ext rfl
          rw [h0Eq]
          have hword : evalLine patLift (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc =
              (fun i => (evalLine patSub ⟨0, Nat.zero_lt_succ k⟩ i).castSucc) := by
            funext i
            simp only [evalLine, patLift, liftPattern]
            cases patSub i <;> rfl
          rw [hword]
          exact hmonoSub ⟨0, Nat.zero_lt_succ k⟩
      let patFinal : Pattern (k + 2) (shelahDim (k + 1) c m 0) := composePat E patLift
      refine ⟨patFinal, j, composePat_nondeg E patLift (liftPattern_nondeg hndSub), ?_⟩
      intro x
      have hcomp : evalLine patFinal x = evalCube E (evalLine patLift x) :=
        evalLine_composePat E patLift x
      exact (congrArg col hcomp).trans (hLiftMono x)

/-- `Nat`-valued coloring convenience wrapper for `hales_jewett_shelah_all_kc`. -/
theorem hales_jewett_shelah_nat (k c : Nat) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (col : Word k (HJ k c) → Nat) (hcol : ∀ w, col w < c) :
    ∃ pat : Pattern k (HJ k c), ∃ j : Nat, j < c ∧
      IsNonDegenerate pat ∧ ∀ x : Fin k, col (evalLine pat x) = j := by
  let colFin : Word k (HJ k c) → Fin c := fun w => ⟨col w, hcol w⟩
  rcases hales_jewett_shelah_all_kc k c hk hc colFin with ⟨pat, j, hnd, hmono⟩
  refine ⟨pat, j.val, j.isLt, hnd, ?_⟩
  intro x
  exact congrArg Fin.val (hmono x)

end UniversalRamsey
