-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák

/-!
# OP-1 Shared Topological Definitions: Oriented Planar Diagrams, Reidemeister Equivalence, and Unknotting Number

Self-contained, zero-Mathlib (`Init`-only), choice-free Lean 4 (`v4.34.1`) interface used by
the upper-bound proof (`UpperBound.lean`) and designed for a future signature-based lower-bound
argument.

## Conventions
1. **Oriented Planar Diagram (`Diagram`, KnotAtlas PD convention with explicit sign):**
   Each crossing `⟨a, b, c, d, pos⟩` lists its four incident arc labels in counter-clockwise
   (CCW) cyclic order around the crossing:
   - `a` is the incoming under-strand, `c` is the outgoing under-strand;
   - if `pos = true`  (`+1`, right-hand rule), `d` is the incoming over-strand and `b` is the outgoing over-strand;
   - if `pos = false` (`-1`), `b` is the incoming over-strand and `d` is the outgoing over-strand.
2. **Planarity and 1-Component Validity (`Diagram.Valid`):**
   A diagram `D` is valid iff either `D.xs = []` (`trivial`) or:
   - every arc label occurs exactly once as an incoming arc and once as an outgoing arc (hence `E = 2 * V`),
   - walking `in ↦ out` across crossings visits all `2 * V` arcs in a single closed cycle (1 component),
   - the combinatorial face count on the rotation system satisfies Euler's formula `V - E + F = 2`,
     i.e. `faceCount D = D.xs.length + 2` (planar embedding on `S²`).
3. **Reidemeister Equivalence (`RMEquiv`):**
   Reflexive, symmetric, transitive closure of four elementary validity-preserving moves:
   - `iso`: crossing-list permutation and bijective arc relabelling,
   - `r1`: oriented Reidemeister I curl removal (including 1-crossing unknot to `trivial`),
   - `r2`: oriented Reidemeister II bigon cancellation (parallel and antiparallel),
   - `r3`: oriented Reidemeister III triangle slide.
   Each move is sound (preserves knot type, with `D.Valid` and `D'.Valid` on both endpoints
   ensuring planarity on `S²`); completeness with respect to Polyak's generating set is argued
   informally (noting the disjoint-label side condition `u2 ≠ o1` in `r2_cons`) and is not
   formalized in Lean.
4. **Unknotting Number (`Reach`, `UnknotsIn`):**
   Exact definition quantifying over all `RMEquiv`-equivalent diagrams:
   `UnknotsIn k D := ∃ j, j ≤ k ∧ Reach j D`.
-/

namespace OP1Unknotting

/-! ## Section 1: Crossings, Diagrams, Crossing Change, Mirror, and Connected Sum -/

/-- An oriented crossing in CCW cyclic order `(a, b, c, d)` with explicit crossing sign `pos`.
    `a` = incoming under, `c` = outgoing under;
    `pos = true`  ⇒ `d` = incoming over, `b` = outgoing over (`+1`);
    `pos = false` ⇒ `b` = incoming over, `d` = outgoing over (`-1`). -/
structure Crossing where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  pos : Bool
  deriving DecidableEq, Repr

instance : BEq Crossing := ⟨fun x y => decide (x = y)⟩

instance : LawfulBEq Crossing where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace Crossing

def inUnder (x : Crossing) : Nat := x.a
def outUnder (x : Crossing) : Nat := x.c
def inOver (x : Crossing) : Nat := if x.pos then x.d else x.b
def outOver (x : Crossing) : Nat := if x.pos then x.b else x.d

/-- Flip over/under at a crossing while preserving both strand orientations and CCW cyclic order. -/
def flip (x : Crossing) : Crossing :=
  if x.pos then ⟨x.d, x.a, x.b, x.c, false⟩
  else ⟨x.b, x.c, x.d, x.a, true⟩

theorem flip_involutive (x : Crossing) : x.flip.flip = x := by
  cases x with
  | mk a b c d pos =>
    cases pos <;> rfl

/-- Apply a label function `f` to all four incident arcs of a crossing. -/
def mapLabels (f : Nat → Nat) (x : Crossing) : Crossing :=
  ⟨f x.a, f x.b, f x.c, f x.d, x.pos⟩

/-- Replace label `old` by `new` in a crossing. -/
def substLabel (old new : Nat) (x : Crossing) : Crossing :=
  x.mapLabels (fun e => if e == old then new else e)

/-- Does label `e` appear among the four incident arcs of `x`? -/
def hasLabel (e : Nat) (x : Crossing) : Bool :=
  x.a == e || x.b == e || x.c == e || x.d == e

/-- Maximum arc label occurring in a crossing. -/
def maxLabel (x : Crossing) : Nat :=
  Nat.max (Nat.max x.a x.b) (Nat.max x.c x.d)

/-- Construct a crossing directly from `(uIn, uOut, oIn, oOut, pos)`. -/
def mkIO (uIn uOut oIn oOut : Nat) (pos : Bool) : Crossing :=
  if pos then ⟨uIn, oOut, uOut, oIn, true⟩
  else ⟨uIn, oIn, uOut, oOut, false⟩

end Crossing

/-- An oriented planar diagram represented as a list of crossings. -/
structure Diagram where
  xs : List Crossing
  deriving DecidableEq, Repr

instance : BEq Diagram := ⟨fun x y => decide (x = y)⟩

instance : LawfulBEq Diagram where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- The 0-crossing trivial unknot diagram. -/
def trivial : Diagram := ⟨[]⟩

/-- Flip crossing `i` in diagram `D` (no-op if `i ≥ D.xs.length`). -/
def crossingChange (D : Diagram) (i : Nat) : Diagram :=
  match D.xs[i]? with
  | some x => ⟨D.xs.set i x.flip⟩
  | none => D

/-- Mirror image of diagram `D` across the projection plane (flips every crossing). -/
def mirrorDiagram (D : Diagram) : Diagram :=
  ⟨D.xs.map Crossing.flip⟩

theorem mirrorDiagram_involutive (D : Diagram) : mirrorDiagram (mirrorDiagram D) = D := by
  cases D with
  | mk xs =>
    simp only [mirrorDiagram, Diagram.mk.injEq]
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map, Crossing.flip_involutive, ih]

/-- Map all edge labels of a diagram through `f`. -/
def mapDiagramLabels (f : Nat → Nat) (D : Diagram) : Diagram :=
  ⟨D.xs.map (Crossing.mapLabels f)⟩

/-- Substitute arc label `old` with `new` throughout a list of crossings. -/
def substCrossingList (old new : Nat) (xs : List Crossing) : List Crossing :=
  xs.map (Crossing.substLabel old new)

/-- Check whether arc label `e` is absent from every crossing in `xs`. -/
def freshIn (e : Nat) (xs : List Crossing) : Bool :=
  xs.all (fun x => !x.hasLabel e)

/-- Maximum arc label occurring in a diagram (0 if empty). -/
def maxLabel (D : Diagram) : Nat :=
  D.xs.foldl (fun acc x => Nat.max acc x.maxLabel) 0

/-- Canonical connected sum `D1 # D2` of two diagrams:
    shifts all labels of `D2` above `maxLabel D1`, cuts the incoming under-arc of crossing 0
    in each summand, and splices them preserving orientation and planarity. -/
def connSum (D1 D2 : Diagram) : Diagram :=
  match D1.xs, D2.xs with
  | [], _ => D2
  | _, [] => D1
  | x1 :: r1, x2 :: r2 =>
    let shift := maxLabel D1 + 1
    let x2s := x2.mapLabels (· + shift)
    let r2s := r2.map (Crossing.mapLabels (· + shift))
    let x1' : Crossing := ⟨x2s.a, x1.b, x1.c, x1.d, x1.pos⟩
    let x2' : Crossing := ⟨x1.a, x2s.b, x2s.c, x2s.d, x2s.pos⟩
    ⟨(x1' :: r1) ++ (x2' :: r2s)⟩

/-- Standard 7-crossing positive `(2, 7)`-torus knot `7_1` (closure of positive 2-braid `σ₁⁷`). -/
def D71 : Diagram :=
  ⟨[ ⟨0, 8, 1, 7, true⟩,
     ⟨2, 10, 3, 9, true⟩,
     ⟨4, 12, 5, 11, true⟩,
     ⟨6, 0, 7, 13, true⟩,
     ⟨8, 2, 9, 1, true⟩,
     ⟨10, 4, 11, 3, true⟩,
     ⟨12, 6, 13, 5, true⟩ ]⟩

/-- Standard 7-crossing mirror image `\overline{7_1}` (closure of negative 2-braid `σ₁⁻⁷`). -/
def D71bar : Diagram := mirrorDiagram D71

/-! ## Section 2: Decidable Orientation, 1-Component, and Planarity (`V - E + F = 2`) Check -/

/-- Half-edge identifier: `(edgeLabel, isOut)` where `true` = tail/outgoing, `false` = head/incoming. -/
abbrev HalfEdge := Nat × Bool

/-- The four CCW half-edges at crossing `x`. -/
def ccwHalfEdges (x : Crossing) : HalfEdge × HalfEdge × HalfEdge × HalfEdge :=
  if x.pos then
    ((x.a, false), (x.b, true), (x.c, true), (x.d, false))
  else
    ((x.a, false), (x.b, false), (x.c, true), (x.d, true))

/-- CW-next half-edge from `h` at crossing `x` (keeps the face on the left when walking). -/
def cwNextAtCrossing (x : Crossing) (h : HalfEdge) : Option HalfEdge :=
  let (h0, h1, h2, h3) := ccwHalfEdges x
  if h == h0 then some h3
  else if h == h1 then some h0
  else if h == h2 then some h1
  else if h == h3 then some h2
  else none

/-- Find the CW-next half-edge after arriving at `arr` in `xs`. -/
def cwNextInList : List Crossing → HalfEdge → Option HalfEdge
  | [], _ => none
  | x :: rest, h =>
    match cwNextAtCrossing x h with
    | some nxt => some nxt
    | none => cwNextInList rest h

/-- One face-boundary step: leave along `(e, isOut)`, traverse edge `e` to `(e, !isOut)`, turn CW. -/
def faceStep (xs : List Crossing) (h : HalfEdge) : Option HalfEdge :=
  cwNextInList xs (h.1, !h.2)

/-- Trace a face cycle starting from `start` with fuel, returning visited half-edges. -/
def traceFaceAux (xs : List Crossing) (start : HalfEdge) :
    Nat → HalfEdge → List HalfEdge → List HalfEdge
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    match faceStep xs cur with
    | none => acc
    | some nxt =>
      if nxt == start then acc
      else traceFaceAux xs start fuel nxt (nxt :: acc)

/-- Collect all `4 * V` half-edges of `xs`. -/
def allHalfEdges (xs : List Crossing) : List HalfEdge :=
  xs.foldr (fun x acc =>
    let (h0, h1, h2, h3) := ccwHalfEdges x
    h0 :: h1 :: h2 :: h3 :: acc) []

/-- Count distinct face cycles in the combinatorial rotation system of `xs`. -/
def countFacesAux (xs : List Crossing) (fuel : Nat) :
    List HalfEdge → List HalfEdge → Nat → Nat
  | [], _, cnt => cnt
  | h :: rest, vis, cnt =>
    if vis.contains h then
      countFacesAux xs fuel rest vis cnt
    else
      let cyc := traceFaceAux xs h fuel h [h]
      countFacesAux xs fuel rest (cyc ++ vis) (cnt + 1)

def faceCount (D : Diagram) : Nat :=
  let hes := allHalfEdges D.xs
  countFacesAux D.xs (hes.length + 1) hes [] 0

/-- List of all incoming arc labels in `xs` (length `2 * V`). -/
def inArcs (xs : List Crossing) : List Nat :=
  xs.foldr (fun x acc => x.inUnder :: x.inOver :: acc) []

/-- List of all outgoing arc labels in `xs` (length `2 * V`). -/
def outArcs (xs : List Crossing) : List Nat :=
  xs.foldr (fun x acc => x.outUnder :: x.outOver :: acc) []

/-- Boolean check that a list of `Nat` has no duplicates. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: rest => !rest.contains x && nodupNat rest

/-- Successor arc of `e` along the knot orientation in `xs`. -/
def nextArc : List Crossing → Nat → Option Nat
  | [], _ => none
  | x :: rest, e =>
    if x.inUnder == e then some x.outUnder
    else if x.inOver == e then some x.outOver
    else nextArc rest e

/-- Count length of the oriented component starting at `start`. -/
def traceComponentLen (xs : List Crossing) (start : Nat) : Nat → Nat → Nat → Nat
  | 0, _, steps => steps
  | fuel + 1, cur, steps =>
    match nextArc xs cur with
    | none => 0
    | some nxt =>
      if nxt == start then steps + 1
      else traceComponentLen xs start fuel nxt (steps + 1)

/-- Decidable validity of a 1-component oriented planar knot diagram on `S²`:
    - `trivial` (`[]`) is valid;
    - otherwise: `inArcs` has no duplicates, `outArcs` has no duplicates, every `inArc` is an `outArc`
      (so `E = 2 * V`), all `2 * V` arcs lie on a single oriented cycle (1 component), and
      `faceCount D = V + 2` (Euler characteristic `V - E + F = 2`). -/
def Diagram.isValid (D : Diagram) : Bool :=
  match D.xs with
  | [] => true
  | x0 :: _ =>
    let ins := inArcs D.xs
    let outs := outArcs D.xs
    let numArcs := 2 * D.xs.length
    nodupNat ins &&
    nodupNat outs &&
    ins.all (fun e => outs.contains e) &&
    (traceComponentLen D.xs x0.a (numArcs + 1) x0.a 0 == numArcs) &&
    (faceCount D == D.xs.length + 2)

/-- Propositional validity predicate for `Diagram`. -/
abbrev Diagram.Valid (D : Diagram) : Prop := D.isValid = true

theorem trivial_valid : trivial.Valid := rfl
theorem D71_valid : D71.Valid := rfl
theorem D71bar_valid : D71bar.Valid := rfl
theorem connSum_D71_D71bar_valid : (connSum D71 D71bar).Valid := rfl

/-! ## Section 3: Exact Elementary Reidemeister Moves (`RMStep`) and `RMEquiv` -/

/-- List permutation predicate (inductive, zero-Mathlib, zero-Choice). -/
inductive ListPerm {α : Type} : List α → List α → Prop
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem ListPerm.refl {α : Type} : ∀ l : List α, ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (ListPerm.refl xs)

theorem ListPerm.symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- Exact R1 curl pattern on a single crossing `x` with loop label `l` and external arcs `eIn`, `eOut`. -/
def IsR1Curl (x : Crossing) (l eIn eOut : Nat) : Prop :=
  l ≠ eIn ∧ l ≠ eOut ∧
  (   (x = ⟨l, l, eOut, eIn, true⟩)
   ∨  (x = ⟨eIn, eOut, l, l, true⟩)
   ∨  (x = ⟨l, eIn, eOut, l, false⟩)
   ∨  (x = ⟨eIn, l, l, eOut, false⟩))

/-- R2 bigon pattern on two opposite-sign crossings `x1, x2` sharing internal under-edge `eu`
    and internal over-edge `eo` (`eu ≠ eo`), with external under-arcs `(u1, u2)` and over-arcs `(o1, o2)`.
    Note: opposite crossing signs (`x1.pos = !x2.pos`) together with validity (`V - E + F = 2`)
    of both endpoints force `(eu, eo)` to bound a 2-gon face on `S²`; the trailing adjacency
    conjuncts are retained for symmetry with the explicit checker. -/
def IsR2Bigon (x1 x2 : Crossing) (eu eo u1 u2 o1 o2 : Nat) : Prop :=
  eu ≠ eo ∧ x1.pos = !x2.pos ∧
  ((x1.inUnder = u1 ∧ x1.outUnder = eu ∧ x2.inUnder = eu ∧ x2.outUnder = u2) ∨
   (x2.inUnder = u1 ∧ x2.outUnder = eu ∧ x1.inUnder = eu ∧ x1.outUnder = u2)) ∧
  ((x1.inOver = o1 ∧ x1.outOver = eo ∧ x2.inOver = eo ∧ x2.outOver = o2) ∨
   (x2.inOver = o1 ∧ x2.outOver = eo ∧ x1.inOver = eo ∧ x1.outOver = o2)) ∧
  ((x1.a = eu ∧ x1.b = eo) ∨ (x1.b = eu ∧ x1.c = eo) ∨ (x1.c = eu ∧ x1.d = eo) ∨ (x1.d = eu ∧ x1.a = eo) ∨
   (x1.a = eo ∧ x1.b = eu) ∨ (x1.b = eo ∧ x1.c = eu) ∨ (x1.c = eo ∧ x1.d = eu) ∨ (x1.d = eo ∧ x1.a = eu)) ∧
  ((x2.a = eu ∧ x2.b = eo) ∨ (x2.b = eu ∧ x2.c = eo) ∨ (x2.c = eu ∧ x2.d = eo) ∨ (x2.d = eu ∧ x2.a = eo) ∨
   (x2.a = eo ∧ x2.b = eu) ∨ (x2.b = eo ∧ x2.c = eu) ∨ (x2.c = eo ∧ x2.d = eu) ∨ (x2.d = eo ∧ x2.a = eu))

/-- Exact R3 triangle slide between `(xTM, xTB, xMB)` and `(yTM, yTB, yMB)` with internal edges
    `(topE, midE, botE)` and 6 boundary arcs `(tIn, tOut, mIn, mOut, bIn, bOut)`. -/
def IsR3Triangle
    (xTM xTB xMB yTM yTB yMB : Crossing)
    (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
    (tOrd mOrd bOrd pTM pTB pMB : Bool) : Prop :=
  topE ≠ midE ∧ topE ≠ botE ∧ midE ≠ botE ∧
  let (tTM_in, tTM_out, tTB_in, tTB_out) :=
    if tOrd then (tIn, topE, topE, tOut) else (topE, tOut, tIn, topE)
  let (mTM_in, mTM_out, mMB_in, mMB_out) :=
    if mOrd then (mIn, midE, midE, mOut) else (midE, mOut, mIn, midE)
  let (bTB_in, bTB_out, bMB_in, bMB_out) :=
    if bOrd then (bIn, botE, botE, bOut) else (botE, bOut, bIn, botE)
  xTM = Crossing.mkIO mTM_in mTM_out tTM_in tTM_out pTM ∧
  xTB = Crossing.mkIO bTB_in bTB_out tTB_in tTB_out pTB ∧
  xMB = Crossing.mkIO bMB_in bMB_out mMB_in mMB_out pMB ∧
  yTM = Crossing.mkIO mMB_in mMB_out tTB_in tTB_out pTM ∧
  yTB = Crossing.mkIO bMB_in bMB_out tTM_in tTM_out pTB ∧
  yMB = Crossing.mkIO bTB_in bTB_out mTM_in mTM_out pMB

/-- Sound elementary oriented Reidemeister move (plus diagram isomorphism: permutation +
    bijective relabelling) between valid planar diagrams on `S²`. Completeness with respect to
    Polyak's generating set is argued informally (noting `u2 ≠ o1` in `r2_cons`). -/
inductive RMStep : Diagram → Diagram → Prop
  /-- Diagram isomorphism: crossing-list permutation and bijective arc relabelling. -/
  | iso {D D' : Diagram} (f g : Nat → Nat) (xs' : List Crossing) :
      D.Valid → D'.Valid →
      ListPerm D.xs xs' →
      D' = mapDiagramLabels f ⟨xs'⟩ →
      (∀ x ∈ xs', g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d) →
      RMStep D D'
  /-- R1 reduction of a 1-crossing unknot curl to the 0-crossing `trivial` diagram. -/
  | r1_last {x : Crossing} (l e : Nat) :
      (⟨[x]⟩ : Diagram).Valid →
      IsR1Curl x l e e →
      RMStep ⟨[x]⟩ trivial
  /-- R1 curl removal on a diagram with remaining crossings `rest`. -/
  | r1_cons {x : Crossing} {rest : List Crossing} (l eIn eOut : Nat) :
      (⟨x :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList eOut eIn rest⟩ : Diagram).Valid →
      IsR1Curl x l eIn eOut →
      eIn ≠ eOut →
      freshIn l rest = true →
      RMStep ⟨x :: rest⟩ ⟨substCrossingList eOut eIn rest⟩
  /-- R2 bigon cancellation on `x1 :: x2 :: rest` (both parallel and antiparallel).
      The reverse direction (`RMEquiv.symm`) requires both sides `Valid`, which enforces
      co-faciality on `S²` automatically via Euler's formula `V - E + F = 2`. -/
  | r2_cons {x1 x2 : Crossing} {rest : List Crossing} (eu eo u1 u2 o1 o2 : Nat) :
      (⟨x1 :: x2 :: rest⟩ : Diagram).Valid →
      (⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩ : Diagram).Valid →
      IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 →
      u1 ≠ u2 → o1 ≠ o2 → u2 ≠ o1 →
      freshIn eu rest = true → freshIn eo rest = true →
      RMStep ⟨x1 :: x2 :: rest⟩ ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩
  /-- R3 triangle slide on `xTM :: xTB :: xMB :: rest`. -/
  | r3_cons {xTM xTB xMB yTM yTB yMB : Crossing} {rest : List Crossing}
      (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
      (tOrd mOrd bOrd pTM pTB pMB : Bool) :
      (⟨xTM :: xTB :: xMB :: rest⟩ : Diagram).Valid →
      (⟨yTM :: yTB :: yMB :: rest⟩ : Diagram).Valid →
      IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB →
      freshIn topE rest = true → freshIn midE rest = true → freshIn botE rest = true →
      RMStep ⟨xTM :: xTB :: xMB :: rest⟩ ⟨yTM :: yTB :: yMB :: rest⟩

/-- Oriented Reidemeister equivalence: reflexive, symmetric, transitive closure of `RMStep`. -/
inductive RMEquiv : Diagram → Diagram → Prop
  | refl (D : Diagram) : RMEquiv D D
  | step {D D' : Diagram} : RMStep D D' → RMEquiv D D'
  | symm {D D' : Diagram} : RMEquiv D D' → RMEquiv D' D
  | trans {D₁ D₂ D₃ : Diagram} : RMEquiv D₁ D₂ → RMEquiv D₂ D₃ → RMEquiv D₁ D₃

/-! ## Section 4: Unknotting Number (`Reach` and `UnknotsIn`) — Exact Shared Interface -/

/-- `Reach k D` holds iff diagram `D` can be transformed to `trivial` using exactly `k`
    crossing changes interspersed with arbitrary oriented Reidemeister equivalences. -/
inductive Reach : Nat → Diagram → Prop
  | done {D : Diagram} : RMEquiv D trivial → Reach 0 D
  | step {k : Nat} {D D' : Diagram} (i : Nat) :
      RMEquiv D D' → i < D'.xs.length → Reach k (crossingChange D' i) → Reach (k + 1) D

/-- `UnknotsIn k D` holds iff the unknotting number of `D` is at most `k` (`u(D) ≤ k`). -/
def UnknotsIn (k : Nat) (D : Diagram) : Prop :=
  ∃ j, j ≤ k ∧ Reach j D

/-! ## Section 5: Kernel-Verified Certificate Replay for `RMEquiv` (Zero `native_decide`, Zero Choice) -/

/-- Move `xs[idx]` to the head of a list (preserving multiset / `ListPerm`). -/
def pullToFront {α : Type} : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, x :: rest => some (x, rest)
  | n + 1, x :: rest =>
    match pullToFront n rest with
    | some (y, r') => some (y, x :: r')
    | none => none

theorem pullToFront_perm {α : Type} :
    ∀ (n : Nat) (xs : List α) (y : α) (rest : List α),
      pullToFront n xs = some (y, rest) → ListPerm xs (y :: rest)
  | _, [], _, _, h => by simp only [pullToFront] at h; cases h
  | 0, x :: xs, y, rest, h => by
    simp only [pullToFront, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ListPerm.refl _
  | n + 1, x :: xs, y, rest, h => by
    simp only [pullToFront] at h
    cases hp : pullToFront n xs with
    | none => rw [hp] at h; cases h
    | some yr =>
      rcases yr with ⟨y', r'⟩
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hih := pullToFront_perm n xs y' r' hp
      exact ListPerm.trans (.cons x hih) (.swap y' x r')

/-- Apply a list of `pullToFront` selections to permute `xs` into a target order. -/
def applyPullOrder {α : Type} : List Nat → List α → Option (List α)
  | [], [] => some []
  | [], _ :: _ => none
  | i :: is, xs =>
    match pullToFront i xs with
    | some (y, rest) =>
      match applyPullOrder is rest with
      | some ys => some (y :: ys)
      | none => none
    | none => none

theorem applyPullOrder_perm {α : Type} :
    ∀ (ord : List Nat) (xs ys : List α),
      applyPullOrder ord xs = some ys → ListPerm xs ys
  | [], [], ys, h => by
    simp only [applyPullOrder, Option.some.injEq] at h
    subst h; exact .nil
  | [], _ :: _, _, h => by simp only [applyPullOrder] at h; cases h
  | i :: is, xs, ys, h => by
    simp only [applyPullOrder] at h
    cases hp : pullToFront i xs with
    | none => rw [hp] at h; cases h
    | some yr =>
      rcases yr with ⟨y, rest⟩
      rw [hp] at h
      dsimp only at h
      cases ho : applyPullOrder is rest with
      | none => rw [ho] at h; cases h
      | some zs =>
        rw [ho] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ListPerm.trans (pullToFront_perm i xs y rest hp) (.cons y (applyPullOrder_perm is rest zs ho))

/-- Association-list lookup function (identity default). -/
def lookupMap : List (Nat × Nat) → Nat → Nat
  | [], k => k
  | (a, b) :: rest, k => if k == a then b else lookupMap rest k

/-- Check that `f` and `g` invert each other on all four arc labels of every crossing in `xs`. -/
def checkInvOnList (f g : Nat → Nat) : List Crossing → Bool
  | [] => true
  | x :: rest =>
    (g (f x.a) == x.a) && (g (f x.b) == x.b) && (g (f x.c) == x.c) && (g (f x.d) == x.d) &&
    checkInvOnList f g rest

theorem checkInvOnList_sound (f g : Nat → Nat) :
    ∀ (xs : List Crossing), checkInvOnList f g xs = true →
      ∀ x ∈ xs, g (f x.a) = x.a ∧ g (f x.b) = x.b ∧ g (f x.c) = x.c ∧ g (f x.d) = x.d
  | [], _, _, hmem => by cases hmem
  | x :: rest, hchk, y, hmem => by
    simp only [checkInvOnList, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hrest⟩
    cases hmem with
    | head => exact ⟨ha, hb, hc, hd⟩
    | tail _ hm => exact checkInvOnList_sound f g rest hrest y hm

/-- Boolean checker for `IsR1Curl`. -/
def checkR1Curl (x : Crossing) (l eIn eOut : Nat) : Bool :=
  (l != eIn) && (l != eOut) &&
  (   (x == ⟨l, l, eOut, eIn, true⟩)
   || (x == ⟨eIn, eOut, l, l, true⟩)
   || (x == ⟨l, eIn, eOut, l, false⟩)
   || (x == ⟨eIn, l, l, eOut, false⟩))

theorem checkR1Curl_sound (x : Crossing) (l eIn eOut : Nat) :
    checkR1Curl x l eIn eOut = true → IsR1Curl x l eIn eOut := by
  intro h
  simp only [checkR1Curl, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ((h3a | h3b) | h3c) | h3d
  · exact Or.inl h3a
  · exact Or.inr (Or.inl h3b)
  · exact Or.inr (Or.inr (Or.inl h3c))
  · exact Or.inr (Or.inr (Or.inr h3d))

/-- Boolean checker for `IsR2Bigon`. -/
def checkR2Bigon (x1 x2 : Crossing) (eu eo u1 u2 o1 o2 : Nat) : Bool :=
  (eu != eo) && (x1.pos == !x2.pos) &&
  ((x1.inUnder == u1 && x1.outUnder == eu && x2.inUnder == eu && x2.outUnder == u2) ||
   (x2.inUnder == u1 && x2.outUnder == eu && x1.inUnder == eu && x1.outUnder == u2)) &&
  ((x1.inOver == o1 && x1.outOver == eo && x2.inOver == eo && x2.outOver == o2) ||
   (x2.inOver == o1 && x2.outOver == eo && x1.inOver == eo && x1.outOver == o2)) &&
  ((x1.a == eu && x1.b == eo) || (x1.b == eu && x1.c == eo) || (x1.c == eu && x1.d == eo) || (x1.d == eu && x1.a == eo) ||
   (x1.a == eo && x1.b == eu) || (x1.b == eo && x1.c == eu) || (x1.c == eo && x1.d == eu) || (x1.d == eo && x1.a == eu)) &&
  ((x2.a == eu && x2.b == eo) || (x2.b == eu && x2.c == eo) || (x2.c == eu && x2.d == eo) || (x2.d == eu && x2.a == eo) ||
   (x2.a == eo && x2.b == eu) || (x2.b == eo && x2.c == eu) || (x2.c == eo && x2.d == eu) || (x2.d == eo && x2.a == eu))

theorem checkR2Bigon_sound (x1 x2 : Crossing) (eu eo u1 u2 o1 o2 : Nat) :
    checkR2Bigon x1 x2 eu eo u1 u2 o1 o2 = true → IsR2Bigon x1 x2 eu eo u1 u2 o1 o2 := by
  intro h
  simp only [checkR2Bigon, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rcases h3 with ⟨⟨⟨a, b⟩, c⟩, d⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, d⟩
  · rcases h4 with ⟨⟨⟨a, b⟩, c⟩, d⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · exact Or.inl ⟨a, b, c, d⟩
    · exact Or.inr ⟨a, b, c, d⟩
  · rcases h5 with ((((((a | b) | c) | d) | e) | f) | g) | k
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))))
  · rcases h6 with ((((((a | b) | c) | d) | e) | f) | g) | k
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k))))))

/-- Boolean checker for `IsR3Triangle`. -/
def checkR3Triangle
    (xTM xTB xMB yTM yTB yMB : Crossing)
    (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
    (tOrd mOrd bOrd pTM pTB pMB : Bool) : Bool :=
  (topE != midE) && (topE != botE) && (midE != botE) &&
  let (tTM_in, tTM_out, tTB_in, tTB_out) :=
    if tOrd then (tIn, topE, topE, tOut) else (topE, tOut, tIn, topE)
  let (mTM_in, mTM_out, mMB_in, mMB_out) :=
    if mOrd then (mIn, midE, midE, mOut) else (midE, mOut, mIn, midE)
  let (bTB_in, bTB_out, bMB_in, bMB_out) :=
    if bOrd then (bIn, botE, botE, bOut) else (botE, bOut, bIn, botE)
  (xTM == Crossing.mkIO mTM_in mTM_out tTM_in tTM_out pTM) &&
  (xTB == Crossing.mkIO bTB_in bTB_out tTB_in tTB_out pTB) &&
  (xMB == Crossing.mkIO bMB_in bMB_out mMB_in mMB_out pMB) &&
  (yTM == Crossing.mkIO mMB_in mMB_out tTB_in tTB_out pTM) &&
  (yTB == Crossing.mkIO bMB_in bMB_out tTM_in tTM_out pTB) &&
  (yMB == Crossing.mkIO bTB_in bTB_out mTM_in mTM_out pMB)

theorem checkR3Triangle_sound
    (xTM xTB xMB yTM yTB yMB : Crossing)
    (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
    (tOrd mOrd bOrd pTM pTB pMB : Bool) :
    checkR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB = true →
    IsR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
      tOrd mOrd bOrd pTM pTB pMB := by
  intro h
  unfold checkR3Triangle at h
  unfold IsR3Triangle
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Certificate for one elementary `RMEquiv` step (forward or reverse). -/
inductive RMCert where
  | iso (ord : List Nat) (fwd inv : List (Nat × Nat))
  | r1_last (l e : Nat)
  | r1_cons (l eIn eOut : Nat)
  | r2_cons (eu eo u1 u2 o1 o2 : Nat)
  | r3_cons (topE midE botE tIn tOut mIn mOut bIn bOut : Nat)
      (tOrd mOrd bOrd pTM pTB pMB : Bool)
  | symm (c : RMCert)
  deriving Repr

/-- Deterministic, kernel-reducible checker for a single `RMCert` step from `D` to `D'`. -/
def checkRMCert : RMCert → Diagram → Diagram → Bool
  | .iso ord fwd inv, D, D' =>
    D.isValid && D'.isValid &&
    match applyPullOrder ord D.xs with
    | none => false
    | some xs' =>
      let f := lookupMap fwd
      let g := lookupMap inv
      (D' == mapDiagramLabels f ⟨xs'⟩) && checkInvOnList f g xs'
  | .r1_last l e, D, D' =>
    match D.xs with
    | [x] => D.isValid && (D' == trivial) && checkR1Curl x l e e
    | _ => false
  | .r1_cons l eIn eOut, D, D' =>
    match D.xs with
    | x :: rest =>
      D.isValid && D'.isValid &&
      (eIn != eOut) && freshIn l rest &&
      checkR1Curl x l eIn eOut &&
      (D' == ⟨substCrossingList eOut eIn rest⟩)
    | _ => false
  | .r2_cons eu eo u1 u2 o1 o2, D, D' =>
    match D.xs with
    | x1 :: x2 :: rest =>
      D.isValid && D'.isValid &&
      (u1 != u2) && (o1 != o2) && (u2 != o1) &&
      freshIn eu rest && freshIn eo rest &&
      checkR2Bigon x1 x2 eu eo u1 u2 o1 o2 &&
      (D' == ⟨substCrossingList o2 o1 (substCrossingList u2 u1 rest)⟩)
    | _ => false
  | .r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB, D, D' =>
    match D.xs, D'.xs with
    | xTM :: xTB :: xMB :: rest, yTM :: yTB :: yMB :: rest' =>
      D.isValid && D'.isValid &&
      (rest == rest') &&
      freshIn topE rest && freshIn midE rest && freshIn botE rest &&
      checkR3Triangle xTM xTB xMB yTM yTB yMB topE midE botE tIn tOut mIn mOut bIn bOut
        tOrd mOrd bOrd pTM pTB pMB
    | _, _ => false
  | .symm c, D, D' => checkRMCert c D' D

/-- Zero-axiom soundness of single-step certificate replay. -/
theorem checkRMCert_sound : ∀ (c : RMCert) (D D' : Diagram),
    checkRMCert c D D' = true → RMEquiv D D'
  | .iso ord fwd inv, D, D', h => by
    simp only [checkRMCert, Bool.and_eq_true] at h
    rcases h with ⟨⟨hV, hV'⟩, hm⟩
    cases ho : applyPullOrder ord D.xs with
    | none => rw [ho] at hm; cases hm
    | some xs' =>
      rw [ho] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨hEq, hInv⟩
      exact .step (.iso (lookupMap fwd) (lookupMap inv) xs' hV hV'
        (applyPullOrder_perm ord D.xs xs' ho) hEq
        (checkInvOnList_sound _ _ xs' hInv))
  | .r1_last l e, ⟨xs⟩, D', h => by
    cases xs with
    | nil => cases h
    | cons x rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        simp only [checkRMCert, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨hV, rfl⟩, hcurl⟩
        exact .step (.r1_last l e hV (checkR1Curl_sound x l e e hcurl))
  | .r1_cons l eIn eOut, ⟨xs⟩, D', h => by
    cases xs with
    | nil => cases h
    | cons x rest =>
      simp only [checkRMCert, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hV, hV'⟩, hne⟩, hfr⟩, hcurl⟩, rfl⟩
      exact .step (.r1_cons l eIn eOut hV hV' (checkR1Curl_sound x l eIn eOut hcurl) hne hfr)
  | .r2_cons eu eo u1 u2 o1 o2, ⟨xs⟩, D', h => by
    cases xs with
    | nil => cases h
    | cons x1 r1 =>
      cases r1 with
      | nil => cases h
      | cons x2 rest =>
        simp only [checkRMCert, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hV, hV'⟩, hu⟩, ho⟩, huo⟩, hfe⟩, hfo⟩, hbig⟩, rfl⟩
        exact .step (.r2_cons eu eo u1 u2 o1 o2 hV hV'
          (checkR2Bigon_sound x1 x2 eu eo u1 u2 o1 o2 hbig) hu ho huo hfe hfo)
  | .r3_cons topE midE botE tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB, ⟨xs⟩, ⟨ys⟩, h => by
    cases xs with
    | nil => cases h
    | cons xTM r1 =>
      cases r1 with
      | nil => cases h
      | cons xTB r2 =>
        cases r2 with
        | nil => cases h
        | cons xMB rest =>
          cases ys with
          | nil => cases h
          | cons yTM s1 =>
            cases s1 with
            | nil => cases h
            | cons yTB s2 =>
              cases s2 with
              | nil => cases h
              | cons yMB rest' =>
                simp only [checkRMCert, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨⟨⟨⟨⟨⟨hV, hV'⟩, rfl⟩, hft⟩, hfm⟩, hfb⟩, htri⟩
                exact .step (.r3_cons topE midE botE tIn tOut mIn mOut bIn bOut
                  tOrd mOrd bOrd pTM pTB pMB hV hV'
                  (checkR3Triangle_sound xTM xTB xMB yTM yTB yMB topE midE botE
                    tIn tOut mIn mOut bIn bOut tOrd mOrd bOrd pTM pTB pMB htri)
                  hft hfm hfb)
  | .symm c, D, D', h =>
    .symm (checkRMCert_sound c D' D h)

/-- Replay a full chain of `(cert, nextDiagram)` steps from `start` to `target`. -/
def checkRMChain (start target : Diagram) : List (RMCert × Diagram) → Bool
  | [] => start == target
  | (c, mid) :: rest => checkRMCert c start mid && checkRMChain mid target rest

theorem checkRMChain_sound :
    ∀ (steps : List (RMCert × Diagram)) (start target : Diagram),
      checkRMChain start target steps = true → RMEquiv start target
  | [], start, target, h => by
    simp only [checkRMChain, beq_iff_eq] at h
    subst h
    exact .refl start
  | (c, mid) :: rest, start, target, h => by
    simp only [checkRMChain, Bool.and_eq_true] at h
    exact .trans (checkRMCert_sound c start mid h.1) (checkRMChain_sound rest mid target h.2)

end OP1Unknotting
