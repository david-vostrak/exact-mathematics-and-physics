<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# A Choice-Free, Zero-Mathlib Lean 4 Verification of Both Sides of the Brittenham–Hermiller Unknotting Non-Additivity Example in an Explicit Planar-Diagram Model

**Author:** David Vostřák (2026)  
**License:** Apache-2.0 (`Copyright (c) 2026 David Vostřák`)  
**MSC 2020:** Primary 57K10, 68V20; Secondary 57K14, 05C10, 11E04, 03F65  
**Keywords:** unknotting number, Brittenham–Hermiller non-additivity example, connected sum of knots, oriented planar diagram, Reidemeister move certificate, Goeritz matrix, Gordon–Litherland signature, Sylvester law of inertia, choice-free Lean 4, zero Mathlib

---

## Abstract

In June 2025, Mark Brittenham and Susan Hermiller [1] (`arXiv:2506.24088`) settled in the negative the long-standing conjecture that unknotting number is additive under connected sum—dating back to Wendt [3] and listed as Problem 1.69(B) in Kirby's problem list [4]—by exhibiting a 5-crossing-change unknotting sequence for the connected sum $7_1 \# \overline{7_1}$ of the $(2, 7)$-torus knot and its mirror image. Combined with the classical Murasugi signature lower bound [6] (and its Gordon–Litherland checkerboard formulation [8]) giving $u(7_1) = u(\overline{7_1}) = 3$, this establishes $u(7_1 \# \overline{7_1}) \le 5 < 6 = u(7_1) + u(\overline{7_1})$. Chao Wang and Yimu Zhang [2] (`arXiv:2507.14265`) subsequently clarified a chirality subtlety on the intermediate 15-crossing knot `K15n81556` and confirmed the 5-crossing-change path via Jones-polynomial and diagrammatic analysis.

This paper presents a formal verification (to our knowledge the first complete machine-checked one) of both sides of the Brittenham–Hermiller non-additivity example inside an explicit diagram model, compiled under Lean 4 `v4.34.1` with zero `Mathlib` imports (`Init`-only), zero `Classical.choice`, zero `sorry`, and zero `native_decide` (`Lean.ofReduceBool`-free). Across `10` self-contained modules (`26,430` lines of Lean 4 source (including docstrings), `651` source-level public theorems), the package proves both:

1. **Diagram-model upper bounds (`Defs.lean`, `UpperBound.lean`):** `UnknotsIn 5 (connSum D71 D71bar)`, `UnknotsIn 3 D71`, and `UnknotsIn 3 D71bar`, replacing all external-software diagram equivalences (SnapPy, Sage) with `33` explicit finite chains of oriented planar Reidemeister moves (`302` `RMCert` steps, `104` elementary moves; `290` steps and `96` elementary moves for `connSum D71 D71bar`) replayed directly inside Lean 4's kernel via `checkRMChain_sound` and definitional equality (`rfl`).
2. **Diagram-model lower bounds (`SylvesterSEquiv.lean`, `GoeritzCore.lean`, `GoeritzCrossingChangeBridge.lean`, `GoeritzMoves.lean`, `GoeritzFinalWeld.lean`, `GoeritzR2Transport.lean`, `GoeritzR3Planar.lean`, `GoeritzUnconditional.lean`):** `¬ UnknotsIn 2 D71` and `¬ UnknotsIn 2 D71bar` against the exact same frozen definitions in `Defs.lean`. The lower bound formalizes a choice-free pure-integer Sylvester inertia engine (`matSig`), the unreduced Gordon–Litherland checkerboard Goeritz signature $\sigma_{\mathrm{GL}}(D, c) = \sigma(\widetilde{G}(D, c)) - \mu(D, c)$, crossing-change validity preservation and the 2-Lipschitz bound $|\Delta \sigma_{\mathrm{GL}}| \le 2$, bidirectional invariance across all five constructors of `RMStep` (`iso`, `r1_last`, `r1_cons`, `r2_cons`, `r3_cons`) including a formal proof of `r3_valid_implies_planar` via the ribbon-graph Euler inequality, and exact evaluations $\sigma_{\mathrm{GL}}(\mathrm{trivial}) = 0$, $\sigma_{\mathrm{GL}}(\mathrm{D71}) = -6$, $\sigma_{\mathrm{GL}}(\mathrm{D71bar}) = +6$. Together with `UpperBound.lean`, this establishes `u_model(D71) = 3`, `u_model(D71bar) = 3`, and `u_model(connSum D71 D71bar) ≤ 5` inside the diagram model, where $u_{\mathrm{model}}(D) := \min\{k : \texttt{UnknotsIn}\;k\;D\}$ (`unknotting_number_nonadditivity_unconditional` and `exists_unknotting_nonadditive_pair`).

All formal statements proved in this bundle are theorems about the explicit oriented planar-diagram model of Section 2. Reading the diagram-model lower bounds `¬ UnknotsIn 2 D71` and `¬ UnknotsIn 2 D71bar` as the topological inequalities $u(7_1) \ge 3$ and $u(\overline{7_1}) \ge 3$ for knots in $S^3$ requires completeness of `RMStep` (argued informally, including the `u2 ≠ o1` side condition in `r2_cons`) together with Reidemeister's theorem equating ambient isotopy in $S^3$ with diagrammatic `RMEquiv`. Likewise, reading the diagram-model upper bounds as topological bounds on $u(K)$ relies on faithfulness of `RMStep` and the diagram encodings `D71`, `D71bar`, and `connSum`. Neither Reidemeister's theorem nor `RMStep` completeness is formalized inside Lean. A clean cold lock build (`12` build jobs, `6m06s`, peak `4,587 MB`, `rc = 0`, `0` warnings, measured on the author's machine (cold lock build, Ryzen 9 9950X3D)) confirms that all `3` headline theorems and all `355` embedded `#print axioms` lines (`77` distinct `#print axioms` commands) depend only on axioms within $\{\text{propext}, \text{Quot.sound}\}$.

---

## 1. Introduction, Credits, and Scope Boundaries

### 1.1 Mathematical Background and Attribution

The unknotting number $u(K)$ of a knot $K \subset S^3$ is the minimum number of crossing changes, taken over all planar diagrams representing $K$, needed to transform $K$ into the unknot. Since Wendt's study of *gordische Auflösung* [3], a classical open question in low-dimensional topology—codified as Problem 1.69(B) in Kirby's problem list [4]—asked whether unknotting number is additive under connected sum, i.e., whether $u(K_1 \# K_2) = u(K_1) + u(K_2)$ holds for all knots $K_1, K_2$.

The non-additivity example formalized in this bundle rests on two mathematical results, both due to prior literature:

1. **Lower bound for the summands (classical):** By Murasugi's signature inequality $|\sigma(K)| \le 2 u(K)$ [6]—equivalently computed from a checkerboard shading of any knot diagram via the Goeritz matrix [9] and the Gordon–Litherland correction term $\mu$ [8]—the positive $(2, 7)$-torus knot $7_1 = T(2, 7)$ has signature $\sigma(7_1) = -6$ and its mirror image $\overline{7_1}$ has signature $\sigma(\overline{7_1}) = +6$. Hence $u(7_1) \ge 3$ and $u(\overline{7_1}) \ge 3$; since changing three of the seven crossings in the standard 2-strand braid diagram $\sigma_1^7$ unknots $7_1$, one has $u(7_1) = u(\overline{7_1}) = 3$ and $u(7_1) + u(\overline{7_1}) = 6$.
2. **Upper bound for the connected sum (Brittenham–Hermiller 2025):** Brittenham and Hermiller [1] constructed a 5-crossing-change sequence taking a 20-crossing 5-strand closed braid diagram of $7_1 \# \overline{7_1}$ through the intermediate 14- and 15-crossing knots `K14a18636` and `K15n81556` to the unknot, proving $u(7_1 \# \overline{7_1}) \le 5 < 6 = u(7_1) + u(\overline{7_1})$. In [1], diagram isotopies between waypoints were certified computationally using SnapPy and Sage. Wang and Zhang [2] subsequently noted that two diagrams of the chiral knot `K15n81556` appearing in the initial preprint were mirror images of each other, and confirmed the 5-crossing-change unknotting sequence via Jones-polynomial and diagrammatic analysis.

### 1.2 Contribution: Complete Two-Sided Formalization in the Diagram Model

An earlier version of this bundle (`OP1_unknotting`, v2) verified only the upper-bound side (`UnknotsIn 5 (connSum D71 D71bar)`, `UnknotsIn 3 D71`, `UnknotsIn 3 D71bar`) and left the lower-bound half (`¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar`) as open future work. Version 3 (`export_op1_two_sided_v3`) closes the lower-bound half completely inside the same frozen diagram model of `Defs.lean` without altering a single definition or theorem of `Defs.lean` or `UpperBound.lean`.

This work provides a formal verification (to our knowledge the first complete machine-checked one) of both sides of the Brittenham–Hermiller non-additivity example inside an explicit diagram model. The self-contained Lean 4 package (`leanprover/lean4:v4.34.1`, Apache-2.0, zero `Mathlib` imports) consists of `10` library modules built from a single `lakefile.lean`:

| Module | Lines | Bytes | Source Public Thms | Role in Bundle |
| :--- | ---: | ---: | ---: | :--- |
| `Defs.lean` | 757 | 33,962 | 16 | Oriented planar diagrams on $S^2$ (`Diagram.Valid`), `RMStep`/`RMEquiv`, `Reach`/`UnknotsIn`, and reflective certificate replayer `checkRMChain_sound` |
| `UpperBound.lean` | 628 | 191,701 | 13 | Explicit Reidemeister move chains (`302` steps) proving `unknotting_7_1_le_3`, `unknotting_7_1_mirror_le_3`, `unknotting_7_1_connSum_mirror_le_5`, `op1_upper_bound_package` |
| `SylvesterSEquiv.lean` | 3,516 | 175,305 | 181 | Pure-integer Lagrange diagonalization (`lagrangeDiag`), computable `matSig`, Sylvester inertia, congruence, direct sum, hyperbolic stabilization, and rank-1/rank-2 bounds |
| `GoeritzCore.lean` | 1,456 | 64,715 | 62 | Checkerboard 2-coloring (`ColoringValid`), unreduced Goeritz matrix, exact $Y$–$\Delta$ / R2 / R1 / crossing-change polynomial identities, concrete signatures on `trivial`, `D71`, `D71bar` |
| `GoeritzCrossingChangeBridge.lean` | 2,646 | 131,464 | 66 | Crossing-change validity preservation (`crossingChange_preserves_valid`), canonical `glSig`, and `glSig_crossingChange_bound` (`|ΔglSig| ≤ 2`) for arbitrary valid diagrams |
| `GoeritzMoves.lean` | 6,233 | 353,517 | 123 | `SigLaws` interface, unimodular master congruence lemmas, `BlackChart`/`chartGLSig`, bidirectional transport for `iso`, `r1_last`, `r1_cons`, local algebraic moves for R2/R3, and master driver `reach_chartGLSig_bound` |
| `GoeritzFinalWeld.lean` | 3,473 | 213,400 | 81 | `sylvesterSigLaws` instantiation, finite-permutation cycle/transposition engine, complete bidirectional planar `r3_cons` transport (all 16 planar tuples, Black & White 3-gons) |
| `GoeritzR2Transport.lean` | 4,075 | 259,873 | 39 | Complete bidirectional `r2_cons` transport (`r2_cons_forward_glSig`, `r2_cons_backward_glSig`) across all 8 `IsR2Bigon` orientations and all 3 topological regimes |
| `GoeritzR3Planar.lean` | 3,523 | 196,569 | 65 | Ribbon-graph Euler inequality ($V + F \le E + 2C$), canonical 3-crossing tangle analysis (`48 × 15` cases), and complete proof of `r3_valid_implies_planar` |
| `GoeritzUnconditional.lean` | 123 | 7,365 | 5 | Final two-sided assembly (`not_unknotsIn_2_D71_and_D71bar_unconditional`, `unknotting_number_nonadditivity_unconditional`, `exists_unknotting_nonadditive_pair`) |
| **Total (10 modules)** | **26,430** | **1,627,871** | **651** | **Full 10-module closure (`12` build jobs, `6m06s`, peak `4,587 MB`, `0` warnings, `rc = 0`, measured on the author's machine (cold lock build, Ryzen 9 9950X3D))** |

*Table 1.1. Module inventory of the self-contained `export_op1_two_sided_v3` Lean 4 bundle.*

### 1.3 Honest Scope Boundaries and Transfer Caveat

We state explicitly what is proved by the Lean 4 kernel and what lies outside the formal boundary:

1. **All Lean theorems are diagram-model statements.** Every theorem in `export_op1_two_sided_v3` concerns the combinatorial predicates `Diagram.Valid`, `RMStep`, `RMEquiv`, `Reach`, and `UnknotsIn` defined in `Defs.lean`. Specifically, Lean proves `UnknotsIn 5 (connSum D71 D71bar)`, `UnknotsIn 3 D71 ∧ ¬ UnknotsIn 2 D71` (model statement $u_{\mathrm{model}}(\mathrm{D71}) = 3$), and `UnknotsIn 3 D71bar ∧ ¬ UnknotsIn 2 D71bar` (model statement $u_{\mathrm{model}}(\mathrm{D71bar}) = 3$).
2. **Transfer of the lower bound to topological knots in $S^3$.** Reading `¬ UnknotsIn 2 D71` and `¬ UnknotsIn 2 D71bar` as the topological inequalities $u(7_1) \ge 3$ and $u(\overline{7_1}) \ge 3$ for knots in $S^3$ requires two classical bridge facts that are **not** formalized in Lean:
   - **Completeness of `RMStep`:** every oriented planar Reidemeister equivalence between valid 1-component knot diagrams on $S^2$ is generated by the five constructors of `RMStep` (argued informally via Polyak's generating set [5], including the side condition `u2 ≠ o1` in `RMStep.r2_cons`, which, as we argue informally, excludes only a degenerate self-spliced configuration where an external under-arc directly equals an external over-arc that can be factored through standard planar moves); and
   - **Reidemeister's theorem:** ambient isotopy of tame oriented knots in $S^3$ coincides with diagrammatic Reidemeister equivalence `RMEquiv`.
3. **Transfer of the upper bound to topological knots in $S^3$.** Reading `UnknotsIn 5 (connSum D71 D71bar)`, `UnknotsIn 3 D71`, and `UnknotsIn 3 D71bar` as upper bounds on the topological unknotting number $u(K)$ relies on the faithfulness/soundness of each `RMStep` constructor and the knot encodings `D71`, `D71bar`, and `connSum`. This faithfulness is argued informally and checked independently against the Jones polynomial (Section 2.2), not formalized inside Lean.
4. **Zero extra hypotheses inside the model.** Within the diagram model of `Defs.lean`, no unproved axioms, side hypotheses, or `sorry` placeholders remain: the lower-bound theorems and the combined two-sided theorems take zero additional parameters and use the exact frozen constants of `Defs.lean` and `UpperBound.lean` (verified by a Lean MetaM constant-origin check).

---

## 2. Oriented Planar Diagram Model (`Defs.lean`)

### 2.1 Oriented Crossings, Planarity on $S^2$, and Canonical Diagrams

To ensure that lower bounds (`¬ UnknotsIn 2 D71`) quantify over all planar diagrams equivalent to a knot—not merely closed braids—`Defs.lean` represents an oriented knot diagram as a finite list of oriented planar-diagram (PD) crossings (`structure Crossing`, `structure Diagram`):

- Each `Crossing := ⟨a, b, c, d, pos⟩` records its four incident arc labels `(a, b, c, d)` in counter-clockwise (CCW) KnotAtlas cyclic order together with a local crossing sign `pos : Bool`:
  - `inUnder := x.a`, `outUnder := x.c`;
  - when `pos = true` ($+1$ crossing), `inOver := x.d` and `outOver := x.b`;
  - when `pos = false` ($-1$ crossing), `inOver := x.b` and `outOver := x.d`.
- Storing `pos : Bool` locally permits fresh natural-number arc labels during Reidemeister moves without global renumbering, and makes crossing-change `Crossing.flip` a local CCW-order-preserving involution (`Crossing.flip_involutive`).

A diagram `D : Diagram` satisfies `Diagram.Valid D` (`D.isValid = true`) if either `D.xs = []` (`trivial`, the 0-crossing unknot) or all three combinatorial conditions hold simultaneously:

1. **Duplicate-free incoming and outgoing arcs (`E = 2V`):** `nodupNat (inArcs xs)` and `nodupNat (outArcs xs)` hold, and every incoming arc appears as an outgoing arc and vice versa.
2. **Single-component connectivity:** following `nextArc xs` from the head of `inArcs xs` visits all `2 * xs.length` distinct arcs before returning (`traceComponentLen`).
3. **Combinatorial planarity on $S^2$:** tracing face cycles of the CCW half-edge rotation system (`ccwHalfEdges`, `cwNextAtCrossing`, `faceStep`, `traceFaceAux`, `countFacesAux`) yields `faceCount xs = xs.length + 2`, deciding genus $g = 0$ via Euler's formula $V - E + F = 2 - 2g$ with $E = 2V$.

Over this representation, `Defs.lean` defines `crossingChange D i`, `mirrorDiagram D`, the positive 7-crossing $(2, 7)$-torus knot `D71` (`D71_valid`), its mirror `D71bar := mirrorDiagram D71` (`D71bar_valid`), and the connected sum `connSum D1 D2` (`connSum_D71_D71bar_valid`).

### 2.2 Elementary Moves (`RMStep`, `RMEquiv`) and `UnknotsIn`

Oriented Reidemeister equivalence `RMEquiv` is the reflexive, symmetric, and transitive closure (`refl`, `step`, `symm`, `trans`) of `RMStep : Diagram → Diagram → Prop`, which has five constructors:

1. **`RMStep.iso`:** permutes the crossing list via a choice-free permutation predicate `ListPerm` and relabels arcs via a function `f` with explicit pointwise left inverse `g` on all occurring labels, requiring `D.Valid` and `D'.Valid`.
2. **`RMStep.r1_last` and `RMStep.r1_cons`:** eliminates a 1-crossing curl `IsR1Curl x l eIn eOut` (all four oriented/handed curl configurations) with loop label `l` fresh in `rest`, reducing either a 1-crossing unknot to `trivial` or splicing `eOut ↦ eIn` in `rest` with `Valid` endpoints.
3. **`RMStep.r2_cons`:** cancels an opposite-sign bigon `IsR2Bigon x1 x2 eu eo u1 u2 o1 o2` (all 8 parallel/antiparallel oriented configurations) with `u1 ≠ u2`, `o1 ≠ o2`, `u2 ≠ o1`, `eu` and `eo` fresh in `rest`, and both endpoints `Valid`.
4. **`RMStep.r3_cons`:** slides a top strand across a crossing between middle and bottom strands (`IsR3Triangle`), parameterized by six Booleans `(tOrd, mOrd, bOrd, pTM, pTB, pMB)` (all 64 raw combinations, of which 16 are planar and 48 are non-planar), with internal edges `(topE, midE, botE)` fresh in `rest` and both endpoints `Valid`.

Unknotting in at most $k$ crossing changes inside the diagram model is defined directly by:
```lean
inductive Reach : Nat → Diagram → Prop
  | done {D : Diagram} : RMEquiv D trivial → Reach 0 D
  | step {k : Nat} {D D' : Diagram} (i : Nat) :
      RMEquiv D D' → i < D'.xs.length → Reach k (crossingChange D' i) → Reach (k + 1) D

def UnknotsIn (k : Nat) (D : Diagram) : Prop :=
  ∃ j, j ≤ k ∧ Reach j D
```

**Informal faithfulness check; completeness status.** Independently of Lean, `RMStep` was tested against the Jones polynomial across all `62,004` valid oriented diagrams with $V \le 5$ crossings (`250,824` legal moves), sampled $V = 6..8$ diagrams, and all `302` certificate diagrams in `UpperBound.lean`, with `0` mismatches. Completeness of `RMStep` relative to Polyak's generating set [5] (including the `u2 ≠ o1` side condition in `r2_cons`) is argued informally and is not formalized in Lean.

### 2.3 Kernel-Checked Certificate Replay (`RMCert`, `checkRMChain_sound`)

Section 5 of `Defs.lean` defines a finite certificate datatype `RMCert` (`.iso`, `.r1_last`, `.r1_cons`, `.r2_cons`, `.r3_cons`, `.symm`) paired with total, structurally recursive Boolean checkers `checkRMCert` and `checkRMChain`, proved sound in `checkRMChain_sound : checkRMChain steps D1 D2 = true → RMEquiv D1 D2`. Every concrete isotopy in `UpperBound.lean` is proved by `checkRMChain_sound steps D1 D2 rfl`, reducing inside Lean 4's kernel without `native_decide`.

---

## 3. Upper-Bound Certificates (`UpperBound.lean`)

`UpperBound.lean` is unchanged byte-for-byte from the frozen v2 audit (`SHA-256 ff278fa5...`). It proves:

- **Summand upper bounds (`u_model ≤ 3`):** Flipping crossings `0, 1, 2` of `D71` (resp. `D71bar`) reduces $\sigma_1^7$ to $\sigma_1^4 \sigma_1^{-3}$, which unknots via `6` `RMCert` steps (`3` R2, `1` R1, `2` `iso`), yielding `unknotting_7_1_le_3 : UnknotsIn 3 D71` and `unknotting_7_1_mirror_le_3 : UnknotsIn 3 D71bar`.
- **Connected-sum upper bound (`u_model ≤ 5`):** Following Brittenham–Hermiller [1] and the chirality alignment of Wang–Zhang [2], `UpperBound.lean` connects `connSum D71 D71bar` through six explicit waypoint diagrams (`D_BH_brd`, `D_BH_brd2`, `D_BH_KA`, `D_BH_KB`, `D_BH_KC`, `D_BH_KE`) using five crossing changes and `31` Reidemeister certificate sub-chains totaling `290` `RMCert` steps (`96` elementary moves: `14` R1, `30` R2, `52` R3; plus `194` `iso` steps).

| Stage / Theorem | Start → End | Crossing Changes | Sub-chains | Elem. RM (`R1` / `R2` / `R3`) | `iso` Steps | Total `RMCert` |
| :--- | :--- | :---: | ---: | :---: | ---: | ---: |
| `rm_D71_cc3_to_trivial` | `D71` (3 flips) → `trivial` | 3 (`0, 1, 2`) | 1 | `4` (`1` / `3` / `0`) | 2 | 6 |
| `rm_D71bar_cc3_to_trivial` | `D71bar` (3 flips) → `trivial` | 3 (`0, 1, 2`) | 1 | `4` (`1` / `3` / `0`) | 2 | 6 |
| `rm_seg1_connSum_to_brd` | `connSum D71 D71bar` → `D_BH_brd` | — | 2 | `7` (`2` / `2` / `3`) | 13 | 20 |
| `Reach.step` (CC #1–#2) | `D_BH_brd` → `D_BH_brd2` | 2 (`4, 8`) | — | — | — | — |
| `rm_seg2_brd2_to_KA` | `D_BH_brd2` → `D_BH_KA` | — | 13 | `35` (`3` / `18` / `14`) | 86 | 121 |
| `Reach.step` (CC #3) | `D_BH_KA` → `D_BH_KB` | 1 (`0`) | — | — | — | — |
| `rm_seg3_KB_to_KC` | `D_BH_KB` → `D_BH_KC` | — | 11 | `38` (`6` / `4` / `28`) | 68 | 106 |
| `Reach.step` (CC #4–#5) | `D_BH_KC` → `D_BH_KE` | 2 (`6, 13`) | — | — | — | — |
| `rm_seg4_KE_to_trivial` | `D_BH_KE` → `trivial` | — | 5 | `16` (`3` / `6` / `7`) | 27 | 43 |
| **`reach_5_connSum_D71_D71bar`** | **`connSum D71 D71bar` → `trivial`** | **5 total** | **31** | **`96` (`14` / `30` / `52`)** | **194** | **290** |

*Table 3.1. Summary of all `33` Reidemeister certificate chains (`302` `RMCert` steps, `104` elementary moves) verified by kernel `rfl` in `UpperBound.lean`.*

---

## 4. Lower-Bound Architecture: Gordon–Litherland Signature in Lean 4

Rather than formalizing Seifert surfaces [7] and $S$-equivalence of nested Seifert circles across arbitrary planar Reidemeister moves (which requires tracking global Seifert-circle nesting trees), our lower-bound proof uses the **Gordon–Litherland checkerboard Goeritz signature** [8, 9]. This approach keeps every local Reidemeister move purely algebraic and combinatorial on the planar face rotation system already present in `Defs.lean`.

### 4.1 Choice-Free Sylvester Inertia Engine (`SylvesterSEquiv.lean`)

`SylvesterSEquiv.lean` (`3,516` lines, zero imports) implements a complete pure-integer theory of symmetric quadratic forms of arbitrary dimension $n$ without real numbers, eigenvalues, or `Classical.choice`:

- **Constructive pure-integer Lagrange diagonalization (`lagrangeDiag`):** Given any symmetric $n \times n$ integer matrix $A$, `lagrangeDiag` produces an explicit diagonalization over $\mathbb{Z}$ (avoiding fractions by scaling rows by pivot entries), defining computable positive/negative inertia indices `matPosIndex`, `matNegIndex`, and signature `matSig n A := matPosIndex n A - matNegIndex n A`.
- **Sylvester's law of inertia:** Proved constructively via pure-integer Gaussian elimination (`integer_dependency_exists` and `inertia_exchange_bound`), establishing that `matPosIndex`, `matNegIndex`, and `matSig` depend only on the congruence class of $A$ and not on the chosen diagonalization.
- **Structural signature laws:**
  1. **Quasi-invertible congruence (`sig_cong_quasiInv`):** if $P, Q$ satisfy $P Q = c I_n$ with $c \neq 0$ (covering all unimodular $c = 1$ and integer-scaled rational congruences), then $\sigma(P A P^\top) = \sigma(A)$.
  2. **Direct-sum additivity (`sig_blockDiag`):** $\sigma(A \oplus B) = \sigma(A) + \sigma(B)$.
  3. **Hyperbolic stabilization (`sig_stabHyperbolic`):** for any symmetric $M$, vector $v$, integer $a$, and nonzero $s \neq 0$, the bordered form
     $$\begin{pmatrix} M & v & 0 \\ v^\top & a & s \\ 0 & s & 0 \end{pmatrix}$$
     has the same signature as $M$.
  4. **Sharp rank-1 perturbation bounds (`sig_rank1_perturb_nonneg`, `sig_rank1_perturb_nonpos`):** adding $\alpha\, u u^\top$ with $\alpha \ge 0$ shifts $\sigma$ in $\{0, +1, +2\}$, and with $\alpha \le 0$ shifts $\sigma$ in $\{-2, -1, 0\}$.

### 4.2 Unreduced Goeritz Form and Coloring Transport (`GoeritzCore.lean`, `GoeritzMoves.lean`)

Two architectural choices make the Gordon–Litherland invariant well-suited to `OP1Unknotting.Diagram`:

1. **Unreduced Goeritz matrix $\widetilde{G}(D, c)$:** Classically, one deletes an arbitrary outer Black face to obtain the reduced Goeritz matrix $G$. Because `OP1Unknotting.Diagram` lives on $S^2$ with no distinguished outer face, we index $\widetilde{G}(D, c)$ by **all** Black faces (`goeritzMatOf`, `goeritzMatrix`, `chartGoeritz`). Its row sums vanish (`goeritzMatOf_row_sum_zero`), so the all-ones vector lies in its radical, which adds a single $0$-eigenvalue and leaves the signature $\sigma(\widetilde{G}(D, c)) = \sigma(G(D, c))$ invariant without choosing a root face.
2. **Explicit checkerboard 2-coloring transport (`ColoringValid`, `BlackChart`):** A valid checkerboard 2-coloring is a map `c : HalfEdge → Bool` that is constant along every face cycle and flips across every arc (`ColoringValid D c`). Rather than proving dual-graph bipartiteness from scratch at every step and proving color-swap invariance via 4-manifold signature theorems, the induction transports a valid chart `(c, chart)` forward or backward across each `RMStep`, preserving the Gordon–Litherland signature
   $$\sigma_{\mathrm{GL}}(D, c) = \sigma\bigl(\widetilde{G}(D, c)\bigr) - \mu(D, c),$$
   where $\mu(D, c)$ sums the Gordon–Litherland correction signs over Type II crossings (`muTotal`).

In `GoeritzCore.lean` and `GoeritzMoves.lean`, exact diagonalization certificates verify the base-case signatures inside Lean's kernel:
- `trivial_glSig` / `trivial_chartGLSig_all`: $\sigma_{\mathrm{GL}}(\mathrm{trivial}) = 0$;
- `D71_glSig_B` / `D71_chartGLSig_B`: $\sigma(\widetilde{G}_B(\mathrm{D71})) - \mu_B = 1 - 7 = -6$ ($2 \times 2$ chart, unimodular $c = 1$), and `D71_glSig_W`: $-6 - 0 = -6$ ($7 \times 7$ chart, $c = 60$);
- `D71bar_glSig_B`: $6 - 0 = +6$ ($7 \times 7$ chart, $c = 60$), and `D71bar_glSig_W` / `D71bar_chartGLSig_W`: $-1 - (-7) = +6$ ($2 \times 2$ chart, $c = 1$).

### 4.3 Crossing-Change Validity and 2-Lipschitz Bound (`GoeritzCrossingChangeBridge.lean`)

`GoeritzCrossingChangeBridge.lean` (`2,646` lines) establishes two foundational results for arbitrary valid diagrams:

1. **Validity preservation (`crossingChange_preserves_valid`):** If `D.Valid` and `i < D.xs.length`, then `(crossingChange D i).Valid`. Because `Crossing.flip` swaps over/under status while preserving the CCW cyclic order of half-edges (`flip_preserves_cwNext`), the face cycles, Euler characteristic, single-component trace, and every valid checkerboard 2-coloring (`crossingChange_preserves_coloringValid`) remain unchanged.
2. **Correlated rank-1 + $\Delta\mu$ bound (`glSig_crossingChange_bound`, `crossingChange_glSig_bound`):** Flipping crossing $i$ of Goeritz incidence sign $\eta \in \{\pm 1\}$ changes the Goeritz matrix by a rank-1 update $-2\eta\,v v^\top$ (`sig_crossing_change_bound`) while simultaneously shifting $\mu$ by $\Delta\mu \in \{0, -2\eta\}$ (`crossingChange_eta_mu_correlated`). Because the shift of $\sigma(\widetilde{G})$ lies in $[-2, 0]$ when $\eta = +1$ (resp. $[0, +2]$ when $\eta = -1$) and $\Delta\mu$ has the same sign when nonzero, the net change $\Delta(\sigma(\widetilde{G}) - \mu)$ always satisfies
   $$|\sigma_{\mathrm{GL}}(\mathrm{crossingChange}\;D\;i, c) - \sigma_{\mathrm{GL}}(D, c)| \le 2.$$

### 4.4 Bidirectional Invariance Across All Five `RMStep` Constructors

To descend through `RMEquiv` (which includes `RMEquiv.symm`), `chartGLSig` must be transported in **both directions** across every constructor of `RMStep`:

1. **`iso` (`GoeritzMoves.lean`):** `iso_forward_glSig_transport` and `iso_backward_glSig_transport` transport the coloring and Black-face chart along any crossing permutation (`ListPerm`) and arc bijection `(f, g)`, yielding an entry-for-entry permutation congruence of $\widetilde{G}$ and identical $\mu$.
2. **`r1_last` and `r1_cons` (`GoeritzCore.lean`, `GoeritzMoves.lean`):** Across all four `IsR1Curl` orientations and both curl colorings, `r1_last_forward_glSig` / `r1_last_backward_glSig` and `r1_cons_forward_glSig` / `r1_cons_backward_glSig` match the leaf contribution in $\widetilde{G}$ against $\Delta\mu$: either the curl encloses a White 1-gon (leaving $\widetilde{G}$ and $\mu$ unchanged or shifting both by $\pm 1$) or a Black 1-gon leaf eliminated by unimodular column shift (`sig_r1_leaf_elimination`, shifting $`\sigma(\widetilde{G})`$ by $`\mathrm{sign}(\eta) = \Delta\mu`$).
3. **`r2_cons` (`GoeritzMoves.lean`, `GoeritzR2Transport.lean`):** `GoeritzR2Transport.lean` (`4,075` lines) proves both `r2_cons_forward_glSig` and `r2_cons_backward_glSig` across all `8` `IsR2Bigon` strand/sign patterns and all three topological boundary regimes (`o2 ≠ u1`, `o2 = u1` parallel, and `o2 = u1` antiparallel, respecting the `u2 ≠ o1` side condition of `RMStep.r2_cons`). Using the choice-free finite-permutation return-map and `swapOut` orbit engine, every case reduces either to a White 2-gon cancellation (where the two opposite-sign crossings cancel in $\widetilde{G}$ and $\mu$) or to a Black 2-gon merge eliminated by unimodular hyperbolic stabilization (`sig_r2_black_bigon_elimination` via `sig_stabHyperbolic`).
4. **`r3_cons` (`GoeritzFinalWeld.lean`, `GoeritzR3Planar.lean`):**
   - **Planar star-triangle ($Y$–$\Delta$) transport (`GoeritzFinalWeld.lean`, `3,473` lines):** Instantiates `SigLaws` from `SylvesterSEquiv` (`sylvesterSigLaws`) and proves bidirectional `chartGLSig` invariance for all `16` planar R3 parameter tuples `(tOrd, mOrd, bOrd, pTM, pTB, pMB)`, covering both White 3-gons (direct algebraic cancellation) and Black 3-gons (unimodular $Y$–$\Delta$ elimination `sig_r3_y_delta_elimination` shifting $`\sigma(\widetilde{G})`$ by $`\mathrm{sign}(\eta_1 + \eta_2 + \eta_3) = \Delta\mu`$, valid even when exterior faces coincide).
   - **Planarity of valid R3 moves (`GoeritzR3Planar.lean`, `3,523` lines):** A subtle feature of `RMStep.r3_cons` in `Defs.lean` is that `IsR3Triangle` syntactically allows all `64` Boolean 6-tuples `(tOrd, mOrd, bOrd, pTM, pTB, pMB)`, relying on `D_X.Valid ∧ D_Y.Valid` to enforce planarity. `GoeritzR3Planar.lean` proves `r3_valid_implies_planar` directly from the frozen premises of `Defs.lean`:
     1. Develops a pure-permutation ribbon-graph Euler inequality $V + F \le E + 2C$ (`euler_foldSwap`) using `cycCount_swapOut_diff` and `cycCount_swapOut_same`, with zero external graph library.
     2. Decomposes the face counts of $D_X$ and $D_Y$ into an interior contribution plus the cycle count of the port return permutation $P_{\mathrm{rest}}$ on the 6 boundary ports composed with the local 3-crossing tangle permutations $p_X, p_Y$ (`faceCount D_X = F_int + cyc(pX ∘ P_rest)`, `faceCount D_Y = F_int + cyc(pY ∘ P_rest)`).
     3. Certifies via a kernel-decided check over all `48` non-planar tuples and all `15` transpositions on `Fin 6` that simultaneous $S^2$-validity of $D_X$ and $D_Y$ forces the exterior tangle to have $C_{\mathrm{ext}} = 3 = \mathrm{cyc}(P_{\mathrm{rest}})$ components, isolating a self-paired 2-cycle among $\{t_{\mathrm{In}}, t_{\mathrm{Out}}\}$, $\{m_{\mathrm{In}}, m_{\mathrm{Out}}\}$, or $\{b_{\mathrm{In}}, b_{\mathrm{Out}}\}$—contradicting 1-component connectivity (`traceComponentLen`).

### 4.5 Master Induction and Two-Sided Assembly (`GoeritzUnconditional.lean`)

Combining all five `RMStep` transports with `crossingChange_preserves_valid` and `crossingChange_glSig_bound`, `OP1GoeritzMoves.reach_chartGLSig_bound` proceeds by direct structural induction on `OP1Unknotting.Reach k D` to prove:
$$D.\mathrm{Valid} \;\to\; \mathrm{Reach}\;k\;D \;\to\; \text{valid chart }(c, \mathrm{chart}) \;\to\; |\sigma_{\mathrm{GL}}(D, c)| \le 2k.$$
Since $|\sigma_{\mathrm{GL}}(\mathrm{D71}, c_B)| = |-6| = 6 > 4 = 2 \cdot 2$ and $|\sigma_{\mathrm{GL}}(\mathrm{D71bar}, c_W)| = |+6| = 6 > 4 = 2 \cdot 2$, `GoeritzUnconditional.lean` plugs `r2_cons_forward_glSig`, `r2_cons_backward_glSig`, and `r3_valid_implies_planar` into `not_unknotsIn_2_D71_and_D71bar_of_R2_and_planarR3` and combines the result with `UpperBound.lean` to prove the headline diagram-model theorems:

```lean
theorem not_unknotsIn_2_D71_and_D71bar_unconditional :
    ¬ UnknotsIn 2 D71 ∧ ¬ UnknotsIn 2 D71bar

theorem unknotting_number_nonadditivity_unconditional :
    UnknotsIn 5 (connSum D71 D71bar) ∧
    UnknotsIn 3 D71 ∧ ¬ UnknotsIn 2 D71 ∧
    UnknotsIn 3 D71bar ∧ ¬ UnknotsIn 2 D71bar

theorem exists_unknotting_nonadditive_pair :
    ∃ (D₁ D₂ : Diagram) (k₁ k₂ : Nat),
      D₁.Valid ∧ D₂.Valid ∧ (connSum D₁ D₂).Valid ∧
      UnknotsIn k₁ D₁ ∧ ¬ UnknotsIn (k₁ - 1) D₁ ∧
      UnknotsIn k₂ D₂ ∧ ¬ UnknotsIn (k₂ - 1) D₂ ∧
      UnknotsIn (k₁ + k₂ - 1) (connSum D₁ D₂)
```

*(Note on identifiers: the Lean declaration names retain their frozen `_unconditional` suffix to maintain zero code diff against the audited source tree; as documented in their docstrings and Section 1.3, all theorems are diagram-model statements inside `OP1Unknotting`.)*

---

## 5. Independent Verification, Axiom Audit, and Reproducibility

### 5.1 Cold Build Ledger (`leanprover/lean4:v4.34.1`)

Compiling the entire 10-module closure from a clean directory via `lake build` under `leanprover/lean4:v4.34.1` (with `autoImplicit := false` in `lakefile.lean`) completes in `12` build jobs (`6m06s` wall time, peak process memory `4,587 MB`, exit code `0`, `0` warnings, `0` errors), measured on the author's machine (cold lock build, Ryzen 9 9950X3D). Non-default Lean options: `maxHeartbeats 600000` (twice, `GoeritzFinalWeld.lean`) and `linter.unusedSectionVars false` (five times, in `GoeritzFinalWeld.lean`, `GoeritzR2Transport.lean` and `GoeritzR3Planar.lean`); the latter only silences an unused-section-variable lint and does not affect kernel checking.

| Metric | Measured Value |
| :--- | :--- |
| Lean toolchain | `leanprover/lean4:v4.34.1` (`Init`-only, zero `Mathlib`) |
| Build command | `lake build` (`autoImplicit := false`) |
| Build jobs | `12` |
| Cold-build wall time | `6m06s` |
| Peak process memory | `4,587 MB` |
| Warnings / Errors / Exit Code | `0` / `0` / `0` |

*Table 5.1. Cold-build telemetry for the 10-module closure under `leanprover/lean4:v4.34.1`, measured on the author's machine (cold lock build, Ryzen 9 9950X3D).*

### 5.2 Kernel Axiom Audit and Constant-Origin Check

The shipped cold lock build (`lake build`, measured on the author's machine (cold lock build, Ryzen 9 9950X3D)) confirms:

- **Headline theorems (`3/3`):** `not_unknotsIn_2_D71_and_D71bar_unconditional`, `unknotting_number_nonadditivity_unconditional`, and `exists_unknotting_nonadditive_pair` all report `[propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, and `0` custom axioms).
- **Embedded `#print axioms` audit:** all `355` axiom lines emitted across the 10-module cold build (`77` distinct embedded `#print axioms` commands across `GoeritzCore`, `GoeritzMoves`, `GoeritzFinalWeld`, `GoeritzR2Transport`, `GoeritzR3Planar`, and `GoeritzUnconditional`) lie within $\{\text{propext}, \text{Quot.sound}\}$.
- **Banned-token source scan:** `0` occurrences in non-comment Lean code of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `Classical.choice`, `Lean.ofReduceBool`, or `unsafeCast`.
- **Constant-origin integrity:** all `13` core `OP1Unknotting.*` constants (`UnknotsIn`, `Reach`, `RMEquiv`, `RMStep`, `D71`, `D71bar`, `connSum`, `Diagram.Valid`, `trivial`, `crossingChange`, `Diagram`, `unknotting_7_1_le_3`, `unknotting_7_1_connSum_mirror_le_5`) resolve exclusively to `Defs` and `UpperBound`, with no shadowing in any downstream module.

### 5.3 Independent Python Cross-Checks (Informal Sanity Checks)

Independently of the Lean proof, a standalone Python implementation of the Goeritz/Gordon–Litherland signature on `OP1Unknotting.Diagram` confirmed that:
- exactly one sign convention (up to a global sign, fixed by the standard sign $\sigma(T(2,7)) = -6$) is internally consistent and reproduces every Lean evaluation ($\sigma(\mathrm{trivial}) = 0$, $\sigma(\mathrm{D71}) = -6$, $\sigma(\mathrm{D71bar}) = +6$, $\sigma(\mathrm{connSum}) = 0$);
- $\sigma_{\mathrm{GL}}$ is constant across all `33` Reidemeister certificate step lists in `UpperBound.lean`; and
- across `4,881` tested crossing changes, $|\Delta \sigma_{\mathrm{GL}}| \le 2$ holds with `0` violations.

### 5.4 Pure-Source Bundle Manifest (`MANIFEST_SHA256.txt`, LF-Only, No BOM)

Every file shipped in `export_op1_two_sided_v3/` is pure source (no `.olean` or `.lake` build artifacts), UTF-8 without BOM, and LF-terminated, with standardized Apache-2.0 headers (`Copyright (c) 2026 David Vostřák`):

| File | Lines | Bytes | Line Endings / BOM | SHA-256 |
| :--- | ---: | ---: | :---: | :--- |
| `Defs.lean` | 757 | 33,962 | LF / no BOM | `401c62a56c96ec8304c57c755e543162e524608cfb58e5b1dce4e3d57170aaa2` |
| `UpperBound.lean` | 628 | 191,701 | LF / no BOM | `ff278fa5b488ad6d28fedbb31c7218ba648897899bf7516e71298e505e30f476` |
| `SylvesterSEquiv.lean` | 3,516 | 175,305 | LF / no BOM | `a8314b7733684f0183f6604bdd0e90db6d2c34f2b5f42960133d316d6d12f199` |
| `GoeritzCore.lean` | 1,456 | 64,715 | LF / no BOM | `dfea7c6d4ec5fdf1844ffa94e8626efd1eb64360d2d729f86f98fc0d62c9faf1` |
| `GoeritzCrossingChangeBridge.lean` | 2,646 | 131,464 | LF / no BOM | `d219c534ca6ff6e84d0b957df9e9fd7670d99bb58ed464c6b6f80603aaa7d515` |
| `GoeritzMoves.lean` | 6,233 | 353,517 | LF / no BOM | `9c9685a52fecaaabaf5c1a70eb2a19c1534210d2a9a52a0f52ea4d0d9c2509c9` |
| `GoeritzFinalWeld.lean` | 3,473 | 213,400 | LF / no BOM | `e35f9d0237f9a6960a12687ea10a016f806fcc8c50c0b8d8d5c530b700cfd68f` |
| `GoeritzR2Transport.lean` | 4,075 | 259,873 | LF / no BOM | `6e7143ff1daa144e1d39445124271d873bbdf5bab82638bd70444426e30d7fc3` |
| `GoeritzR3Planar.lean` | 3,523 | 196,569 | LF / no BOM | `9745fb5c3025fbae203268503d3bbe0cd98657894d8b0afacca78eab9b1f0112` |
| `GoeritzUnconditional.lean` | 123 | 7,365 | LF / no BOM | `821e24cf630b8603da5aebc8b7ac0c21464f3df9ff17411954940bc875919ba3` |
| `lakefile.lean` | 32 | 823 | LF / no BOM | `c4a8f57c4e518040c7bef536964984030175a0884593230c48198bd7b5f36ef5` |
| `lean-toolchain` | 1 | 25 | LF / no BOM | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `LICENSE` | 203 | 11,380 | LF / no BOM | `c77dde179dc200d4e931abf3ac3ff580abbc357f6e5182c482a57c4442b85f0b` |

*Table 5.2. Cryptographic SHA-256 digests of all `13` source and build files in `export_op1_two_sided_v3/` (the digest of this manuscript is recorded alongside them in `MANIFEST_SHA256.txt`).*

---

*Verification note.* This paper and its accompanying Lean 4 formalization were developed with computational certificate search and Lean 4 formal verification. The Lean 4 kernel independently checked every theorem cited in this paper (`12` build jobs, `6m06s`, peak `4,587 MB`, `0` warnings, `rc = 0`, zero disallowed axioms, measured on the author's machine (cold lock build, Ryzen 9 9950X3D)).

---

## References

[1] M. Brittenham and S. Hermiller, *Unknotting number is not additive under connected sum*, `arXiv:2506.24088` (2025).  
[2] C. Wang and Y. Zhang, *A remark on the counterexample to the unknotting number conjecture*, `arXiv:2507.14265` (2025).  
[3] H. Wendt, *Die gordische Auflösung von Knoten*, Math. Z. **42** (1937), 680–696.  
[4] R. Kirby (ed.), *Problems in low-dimensional topology*, AMS/IP Stud. Adv. Math. **2** (1997), Problem 1.69(B).  
[5] M. Polyak, *Minimal generating sets of Reidemeister moves*, Quantum Topology **1** (2010), 399–411.  
[6] K. Murasugi, *On a certain numerical invariant of link types*, Trans. Amer. Math. Soc. **117** (1965), 387–422.  
[7] H. Seifert, *Über das Geschlecht von Knoten*, Math. Ann. **110** (1935), 571–592.  
[8] C. McA. Gordon and R. A. Litherland, *On the signature of a link*, Invent. Math. **47** (1978), 53–69.  
[9] L. Goeritz, *Knoten und quadratische Formen*, Math. Z. **36** (1933), 647–654.
