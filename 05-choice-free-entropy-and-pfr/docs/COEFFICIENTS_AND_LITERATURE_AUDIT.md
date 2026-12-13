<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Coefficients and Literature Attribution Audit

**Scope.** This document records the exact coefficient audit, variable-relabeling dictionary, primary-literature attribution, and independent rational cross-verification for the four domains formalized and proved in this release:
1. Single-copy and two-copy non-Shannon information inequalities (`ZhangYeungW11`, `DFZTwoCopyW11`, `DFZ2ConcreteW11`, `DFZ3ConcreteW11`, `DFZ5ConcreteW11`, `NonShannonDemoW11`, `MutualIndependenceW11`).
2. Infinite families of non-Shannon inequalities, irredundancy/cross-independence witnesses, and discrete 4-atom non-polyhedrality certificates (`MatusFamilyW11`, `SecondFamilyW11`, `FamilyCompilerW11`, `FamilyIdentitiesW11`, `MatusWitnessW11`, `MatusRelabelW11`, `MatusIrredundantW11`, `SecondRelabelW11`, `SecondIrredundantW11`, `CrossIndependenceW11`, `MatusTangentCurveW7`, `MatusActiveWitnessW7`).
3. Choice-free pair-decrement entropy LP certificates and covering exponents over $\mathbb{F}_2^n$ (`PairDecrementCoreW11`, `BandsW11`, and exact rational LP certificates at $\eta \in \{1/9,\, 4033/32768,\, 63/512\}$).
4. Non-abelian class-2 and Heisenberg 2-group PFR constants and additive-combinatorics PFR literature benchmarks (`GGMT 2023/2024`, `Liao 2024`, `Raghavan 2025`, `Song & Yue 2026`, `Lovett & Regev 2017`).

**Verification standard.** Every bitmask row, Farkas/LP certificate, $S_4$ permutation, polymatroid witness, and rational covering exponent below was independently cross-checked directly from the Lean 4 sources, JSON certificates, and unpacked primary arXiv `.tex` sources using exact `Fraction` and integer arithmetic in Python. Where a conference/journal PDF is paywalled (`Zhang–Yeung 1998`, `DFZ ISIT 2006`, `Matúš ISIT 2007`), primary formulas are verified verbatim via `Dougherty–Freiling–Zeger (arXiv:1104.3602v1)` and standard bibliographic citations, and explicitly marked as such.

---

## 1. Bitmask & Coordinate Conventions

Throughout the 4-variable Lean 4 formalization, an entropy row $\sum_{S} c_S H(S) \le 0$ is encoded on nonempty subsets $S \subseteq \{0,1,2,3\}$ indexed by bitmask $\sum_{i \in S} 2^i \in \{1,\dots,15\}$. **Two coordinate orderings appear in the Lean modules and must be tracked carefully when comparing against literature:**

| Module group | Bit `1` ($2^0$) | Bit `2` ($2^1$) | Bit `4` ($2^2$) | Bit `8` ($2^3$) | Auxiliary copies |
|---|---:|---:|---:|---:|---|
| Standard 4-var (`ZhangYeungConcreteW11`, `DFZ*W11`, `MutualIndependenceW11`, `NonShannonDemoW11`) | $A$ | $B$ | $C$ | $D$ | $R_1=16,\; R_2=32$ |
| Infinite-family basis (`MatusFamilyW11`, `SecondFamilyW11`, `FamilyIdentitiesW11`, `*Witness/Relabel/Irredundant/CrossIndependenceW11`) | $B$ | $C$ | $A$ | $D$ | $R_1=16$ (`Yv B C A D`) |

Mapping internal infinite-family masks to standard $(A,B,C,D)$ coordinates applies the cyclic bit permutation $\sigma_{\text{std}}: (B,C,A,D) \mapsto (A,B,C,D)$, i.e. bit $0 \mapsto 1$, $1 \mapsto 2$, $2 \mapsto 0$, $3 \mapsto 3$. Note that `MatusFamilyW11.matus_family_named` and `FamilyIdentitiesW11` apply `Yv B C A D` internally so external named theorems over $(A,B,C,D)$ evaluate in standard coordinates.

For conditional mutual information, we use the standard DFZ normal form on $(A,B,C,D)$:
$$\mathrm{LHS} \cdot I(A;B) \;\le\; a\,I(A;B|C) + b\,I(A;C|B) + c\,I(B;C|A) + d\,I(A;B|D) + e\,I(A;D|B) + f\,I(B;D|A) + g\,I(C;D).$$

---

## 2. Single-Copy & Two-Copy Non-Shannon Inequalities (Zhang–Yeung 1998 & DFZ 2006/2011)

### 2.1 Primary Sources Checked

- **Zhang–Yeung (1998):** Z. Zhang and R. W. Yeung, *"On characterization of entropy function via information inequalities"*, *IEEE Trans. Inf. Theory*, **44**(4):1440–1452, July 1998 (`DOI: 10.1109/18.681320`). Canonical 4-variable inequality:
  $$2\,I(C;D) \le I(A;B) + I(A;C,D) + 3\,I(C;D|A) + I(C;D|B).$$
  *(Note: IEEE Xplore full text is paywalled; verified verbatim via DFZ `arXiv:1104.3602v1` and multiple open citations.)*
- **Dougherty–Freiling–Zeger (2006 / 2011):**
  - R. Dougherty, C. Freiling, and K. Zeger, *"Six new non-Shannon information inequalities"*, *Proc. IEEE ISIT 2006*, Seattle, WA, pp. 233–236, July 2006.
  - R. Dougherty, C. Freiling, and K. Zeger, *"Non-Shannon Information Inequalities in Four Random Variables"*, `arXiv:1104.3602v1` [cs.IT], 2011 (`nonShannon.tex`, Section 3–4, lines 881–991). Section 4 explicitly states that Eqs. (19)–(24) are the six two-copy inequalities from their 2006 ISIT paper rewritten in standard $(a,b,c,d,e,f,g)$ form with $\mathrm{LHS} = 2$.
  *(Note: The 2006 ISIT conference ordering 1–6 was not checked against the paywalled IEEE PDF; all comparisons below reference the verbatim DFZ 2011 Eqs. (19)–(24) tuples.)*

### 2.2 Complete Reconciliation of W11 Lean Targets & Candidate List vs. DFZ (2011)

| Identifier | Normal form `(a,b,c,d,e,f,g)` (`LHS=2` unless noted) | Exact nonzero bitmask vector (`<= 0`, std `A=1,B=2,C=4,D=8`) | Primary literature match & exact $S_4$ relabeling | Verified 2-copy derivation (exact `Fraction` LP over `SH6`) | Lean 4 zero-defect status |
|---|---|---|---|---|---|
| `zyTarget` (`ZhangYeungW11`) | `LHS=1`: `(2,1,1,1,0,0,1)` | `{1:2, 2:2, 3:-3, 4:1, 5:-3, 6:-3, 7:4, 9:-1, 10:-1, 11:1, 12:1}` | **Exact ZY (1998)** under `(A->C, B->D, C->A, D->B)` (and `A<->B` / `C<->D` sym.) | 1-copy: $R_1 = \mathrm{copy}(C \mid AB)$ | **Proved** (`ZhangYeungConcreteW11`) |
| `dfz5Target` (`DFZ5ConcreteW11`, `DFZ5`) | `(5, 3, 1, 2, 0, 0, 2)` | `{1:3, 2:5, 3:-6, 4:3, 5:-6, 6:-8, 7:9, 9:-2, 10:-2, 11:2, 12:2}` | **Exact DFZ (2011) Eq. (19)** (`\ref{Matus2}`, identity perm); = Matúš $s=2$ | $R_1=(C|AB)$, $R_2=(R_1|AC)$ (27 LP cols); also DFZ spec `12654` via $B \leftrightarrow C$ | **Proved** (`DFZ5ConcreteW11`) |
| `dfz3Target` (`DFZ3ConcreteW11`, `DFZ3`) | `(4, 2, 1, 3, 1, 0, 2)` | `{1:3, 2:5, 3:-6, 4:2, 5:-5, 6:-6, 7:7, 8:1, 9:-3, 10:-4, 11:4, 12:2}` | **Exact DFZ (2011) Eq. (20)** (`\ref{survivor}`, identity perm); = Matúš 2nd list $s=2$ via $C \leftrightarrow D$ | $R_1=(C|AB)$, $R_2=(R_1|AD)$ (27 LP cols, DFZ spec `11358`) | **Proved** (`DFZ3ConcreteW11`) |
| `DFZ6` (2-copy search candidate) | `(4, 4, 1, 2, 1, 1, 2)` | `{1:4, 2:4, 3:-6, 4:1, 5:-5, 6:-5, 7:7, 8:2, 9:-4, 10:-4, 11:4, 12:2}` | **Exact DFZ (2011) Eq. (21)** (identity perm) | $R_1=(A|BC)$, $R_2=(B|ADR_1)$ (27 LP cols; relabeled DFZ spec `4636`) | Exact LP certified; standalone Lean file pending |
| `dfz2Target` (`DFZTwoCopyW11`, `DFZ2`) | `(3, 3, 3, 2, 0, 0, 2)` | `{1:5, 2:5, 3:-8, 4:1, 5:-6, 6:-6, 7:9, 9:-2, 10:-2, 11:2, 12:2}` | **Exact DFZ (2011) Eq. (22)** (identity perm & `A<->B`); = DFZ Rule [2] $s=2$ | W11: $R_1=(C|AB)$, $R_2=(A|BCR_1)$; also DFZ `6156` $R_2=(C|ABR_1)$ & `12717` $R_2=(CR_1|AB)$ | **Proved** (`DFZ2ConcreteW11`) |
| `DFZ4` (2-copy search candidate) | `(3, 4, 2, 3, 1, 0, 2)` | `{1:5, 2:5, 3:-8, 4:2, 5:-7, 6:-6, 7:8, 8:1, 9:-3, 10:-4, 11:4, 12:2}` | **Exact DFZ (2011) Eq. (23)** (identity perm) | $R_1=(A|BC)$, $R_2=(A|BDR_1)$ (29 LP cols; relabeled DFZ spec `4716`) | Exact LP certified; standalone Lean file pending |
| `DFZ11 Eq. (24)` (not in earlier `DFZ2..DFZ6` search) | `(3, 2, 2, 2, 1, 1, 2)` | `{1:4, 2:4, 3:-6, 4:2, 5:-6, 6:-6, 7:8, 8:2, 9:-4, 10:-4, 11:4, 12:2}` | **Exact DFZ (2011) Eq. (24)** (identity perm) | $R_1=(C|AB)$, $R_2=(B|ADR_1)$ (27 LP cols; DFZ spec `4788` copy rule, identity perm) | Exact LP certified; standalone Lean file pending |

**Key Audit Resolution (`DFZ4`, `DFZ6`, and `Eq. (24)`):**
1. All five `DFZ2..DFZ6` candidates earlier recalled in pre-formalization Python searches match **DFZ (2011) Eqs. (19)–(23) verbatim** (no coefficients were misremembered); only **Eq. (24)** `=(3,2,2,2,1,1,2)` was absent from that candidate set.
2. Why the restricted Python search initially found only `DFZ2`, `DFZ3`, and `DFZ5` is now completely explained: that search fixed the first copy step to $R_1 = \mathrm{copy}(C \mid AB)$ without permuting $(A,B,C,D)$. Under exact `Fraction` LP:
   - `DFZ6` (= Eq. (21)) and `DFZ4` (= Eq. (23)) follow from DFZ (2011) copy specs `4636` and `4716` once cyclic variable relabeling puts the first copy at $R_1 = \mathrm{copy}(A \mid BC)$!
   - `DFZ11 Eq. (24)` follows from DFZ (2011) copy spec `4788` ($R_1 = \mathrm{copy}(C \mid AB)$, $R_2 = \mathrm{copy}(B \mid ADR_1)$) even with $R_1 = (C \mid AB)$ fixed; it was missed solely because Eq. (24) was not in the search list. *(Note: the printed ray-inequality text in `arXiv:1104.3602v1` block `4788` contains a minor sign/digit typo `+3 +4` on masks 10–11, whereas the 2-copy specification `4, 3, 2, 25` itself proves Eq. (24) cleanly over `SH6`.)*
3. **Prior-art note on Zhang–Yeung Lean formalizations:** A Mathlib-based Lean 4 formalization of Zhang–Yeung using `Real` and `Classical.choice` exists in Gökhan Mergen's *Agentic Information Theory* repository (`gokhanmergen.com`). Our `ZhangYeungConcreteW11` formalization differs in using **`Init`-only Lean 4** (zero Mathlib, zero `Real`, zero `Classical.choice`, zero axioms, decidable counting limits), alongside the zero-defect formalizations of `DFZ2`, `DFZ3`, `DFZ5`, and the infinite families below.

### 2.3 Exact Polymatroid Independence Table Across All 7 Inequalities

Every polymatroid below was verified to satisfy $H(\emptyset)=0$, monotonicity, and all 24 elementary conditional mutual informations $\ge 0$. Table entries give $\max_{\sigma \in S_4} \mathrm{eval}(\sigma \cdot r, H)$ (where `> 0` means violation under some permutation and `<= 0` means all 24 permutations satisfy the inequality):

| Polymatroid (W11 / DFZ) | `ZY98` | `Eq.(19)` (`DFZ5`) | `Eq.(20)` (`DFZ3`) | `Eq.(21)` (`DFZ6`) | `Eq.(22)` (`DFZ2`) | `Eq.(23)` (`DFZ4`) | `Eq.(24)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `hPoly` (`ZYNonShannonW11`) | **1** | **2** | **2** | **2** | **2** | **2** | **2** |
| `hP2` / `ptDFZ2` (`DFZ2Indep`, `MutualIndep`) | 0 | -1 | -1 | 0 | **1** | 0 | **1** |
| `hP3` (`DFZ3Indep`) | 0 | **1** | **1** | 0 | -1 | 0 | -1 |
| `hP5` (`DFZ5Indep`) | 0 | **1** | 0 | **1** | **1** | **1** | 0 |
| `ptDFZ3` (`MutualIndep`) | 0 | 0 | **1** | -1 | 0 | **1** | -3 |
| `ptDFZ5` (`MutualIndep`) | 0 | **2** | 0 | **1** | 0 | -1 | -1 |
| `hG2` (mapped to std coords) | 0 | -1 | -1 | 0 | **1** | 0 | **1** |
| `hE2` (mapped to std coords) | 0 | **1** | **1** | 0 | -1 | 0 | -1 |
| DFZ (2011) `ray_4798` `[0,2,4,5,3,4,5,6,3,4,5,6,6,6,6,6]` | 0 | **1** | **1** | 0 | -1 | 0 | -1 |

*(Note: `NonShannonDemoW11.ingLaw` on the 4 binary tuples `(0,0,0,1), (0,1,0,0), (0,1,1,1), (1,1,1,0)` evaluates in bits to `Ingleton = +0.122556 > 0` and `zyTarget = -0.254888 <= 0`, independently verified.)*

---

## 3. Infinite Families of Non-Shannon Inequalities & Non-Polyhedrality Witnesses

### 3.1 Primary Sources & Attribution Resolution (`Matúš 2007` vs. `DFZ 2011 Rule [2]`)

- **Primary source:** F. Matúš, *"Infinitely many information inequalities"*, *Proc. IEEE ISIT 2007*, Nice, France, pp. 2101–2105 [also indexed pp. 41–44], June 2007 (`DOI: 10.1109/ISIT.2007.4557201`). Quoted verbatim in `arXiv:1104.3602v1` (`nonShannon.tex`, Section 5, lines 2190–2248).
- **W11 First Infinite Family (`MatusFamilyW11.famV`, $E_s$):**
  Defined on internal `(B,C,A,D)` basis rows `nING`, `nIBC`, `nX` as $\mathrm{famV}(s) = s \cdot \mathrm{nING} + \mathrm{nIBC} + \binom{s+1}{2}\mathrm{nX}$. When transformed to standard `(A,B,C,D)` coordinates via `Yv B C A D` (exact identity permutation on `(A,B,C,D)`), $2\,\mathrm{famV}(s) \le 0$ equals **verbatim** Matúš (2007) Corollary 3, formula (4) (= DFZ 2011 Eq. (16), DFZ Rule [1] iterated from $0 \le I(B;C|A)$):
  $$s\,I(A;B) \;\le\; \frac{s(s+3)}{2}\,I(A;B|C) + \frac{s(s+1)}{2}\,I(A;C|B) + I(B;C|A) + s\,I(A;B|D) + s\,I(C;D).$$
  - $s=0$: Shannon $0 \le I(B;C|A)$.
  - $s=1$: Zhang–Yeung (`zyW` $\leftrightarrow$ `zyTarget`).
  - $s=2$: `DFZ5` / DFZ (2011) Eq. (19) (`dfz5W` $\leftrightarrow$ `dfz5Target`).
  - **Verified algebraically for $s = 0,\dots,10$** (hence for all $s \ge 0$ by degree-2 polynomiality in $s$).

- **CORRECTION — W11 Second Infinite Family (`SecondFamilyW11`, `FamilyCompilerW11.famG nING2 nIBC nX`, $G_s$):**
  Prior informal notes compared $G_s$ against Matúš (2007) while explicitly flagging the exact literature identity as open. Auditing directly against `arXiv:1104.3602v1` establishes:
  1. **$G_s$ is NOT Matúš's second infinite list (`Matúš 2007`).** For every $s \ge 2$, no $S_4$ permutation transforms $G_s$ into Matúš's second infinite list!
  2. **$G_s$ IS verbatim Dougherty–Freiling–Zeger (`arXiv:1104.3602v1`, Section 6, `nonShannon.tex:2930–2937`)**, obtained by iterating **DFZ Extension Rule [2]** ($R = \mathrm{copy}(C \mid AB)$, substitution $AR, BR, CR, D$) starting from Shannon $0 \le I(A;B|C)$:
     $$s\,I(A;B) \;\le\; (s+1)\,I(A;B|C) + \frac{s(s+1)}{2}\,I(A;C|B) + \frac{s(s+1)}{2}\,I(B;C|A) + s\,I(A;B|D) + s\,I(C;D),$$
     which matches $2\,\mathrm{famG}(s)$ under the cyclic relabeling $\{A \mapsto C,\; B \mapsto A,\; C \mapsto B,\; D \mapsto D\}$ (and $A \leftrightarrow B$ symmetry) for **all $s \ge 0$** (verified for $s = 0,\dots,10$):
     - $s=0$: Shannon $0 \le I(B;C|A)$ / $0 \le I(A;B|C)$.
     - $s=1$: Zhang–Yeung (`zy2W` = `zyTarget`).
     - $s=2$: `DFZ2` / DFZ (2011) Eq. (22) (`dfz2W` = `dfz2Target`).
  3. **Matúš's actual second infinite list (`Matúš 2007`, quoted verbatim in DFZ `nonShannon.tex:2244–2248`)** is:
     $$s\,I(A;B) \;\le\; \frac{s(s+1)}{2}\,I(A;B|C) + \frac{s(s-1)}{2}\,I(A;C|B) + 2s\,I(A;B|D) + s\,I(A;D|B) + I(B;D|A) + s\,I(C;D).$$
     - At $s=1$, this equals Zhang–Yeung under $\{A \mapsto C,\; B \mapsto D,\; C \mapsto B,\; D \mapsto A\}$.
     - At **$s=2$**, this equals **`DFZ3` = DFZ (2011) Eq. (20) (`\ref{survivor}`)** under **$C \leftrightarrow D$**!
     - As DFZ note (`nonShannon.tex:2243`), none of DFZ's 43 single-step extension rules (and thus not `FamilyCompilerW11`'s single-copy 3-row recursion `famG`) generate Matúš's second infinite list; formalizing Matúš's actual second infinite family through `DFZ3` remains a natural next extension in Lean 4.

### 3.2 Farkas Certificates, Irredundancy, Cross-Independence & Tangent Curve

- **Farkas certificates verified:** `q0Row`, `q1Row`, `q2Row` (`MatusFamilyW11`) and `gq0`, `gq1`, `gq2` (`SecondFamilyW11`) sum identically from `cpRowList` copy equalities and submodularity rows in `W11`.
- **Irredundancy & cross-independence witnesses verified:** On polymatroids `vP, vQ, vG, vK, vV5` and `wP, wQ, wG, vB, vV9`, exact identities $\mathrm{famV}(t, h_I(n)) = 1 - (t - n)^2$ ($n \ge 2$) and $\mathrm{famG}(t, h_J(n)) = 1 - (t - n)^2$ ($n \ge 1$) hold for all checked $t, n$; cross-witnesses `hG2`, `hE2` separate $E_s$ and $G_s$ for all $s \ge 2$. Note also that on `hG2`, Matúš's actual 2nd list takes nonpositive $\max_{S_4}$ values $0, -2, -6, -12, -20, -30$ ($s=1..6$), while on `hE2` it takes $0, 2, 4, 6, 8, 10$.
- **Discrete 4-atom tangent curve (`MatusTangentCurveW7`, `MatusActiveWitnessW7`):**
  - Base point $p_0 = \frac{1}{3}(\delta_{0000} + \delta_{1100} + \delta_{0011})$ has entropy vector **exactly equal** to $\frac{\log_2 3}{3} u + \frac{1}{3} w$ (verified to machine precision $1.11 \times 10^{-16}$), where $nING(p_0)=0$ and $nIBC(p_0) = -2/3$.
  - On the polymatroid ray $a u + b w + c l$, `famV(s)` evaluates identically to $-2b + (s+1)c$ ($s=0..9$ verified), violating $E_s$ whenever $s > 2b/c - 1$.
  - On the concrete 4-atom binary laws $p_m$ (`counts = [m, m, m, 1]`, $\varepsilon = 1/(3m+1)$ with 4th atom `[0,1,0,1]`), because `prodS` sits inside $-\log_2$, the Lean predicates `eNegative 1 0 s` and `ePositive 1 0 (s+1)` certify exact positive/negative first differences $\Delta_s = E_s - E_{s-1} = nING + s\,nX > 0$ and $\Delta_{s+1} < 0$. Hence at each formal witness pair $(s, m) \in \{(1,3), (2,7), (3,15), (4,32), (5,65), (6,131), (7,264), (8,530)\}$, **$E_s$ strictly peaks (closest to $0$, most active)** over all $k \ge 0$: e.g., at $m=3$: $(E_0, E_1, E_2) = (-0.365148, \mathbf{-0.309616}, -0.343744)$; at $m=32$: $(E_3, E_4, E_5) = (-0.525729, \mathbf{-0.520249}, -0.524963)$.

---

## 4. Choice-Free Pair-Decrement Constants & LP Certificates

All rational constants across `PairDecrementCoreW11.lean` and the companion JSON LP certificates cross-check identically in exact `Fraction` arithmetic:

| Parameter $\eta$ | Certificate artifact / Lean module | `t_bound` | Decrement `1 - t_bound` | $M = \frac{1}{\eta}+4$ (identity start) | $M' = \frac{1}{\eta}+2$ (swapped start) | Symmetric $c = \frac{1}{2\eta}+1$ | Covering exponent $1+2c = \frac{1}{\eta}+3$ |
|---:|---|---:|---:|---:|---:|---:|---:|
| $1/9$ | `PairDecrementCoreW11.lean` (12 PR rows, `9216`-scaled); `pd_w11_row_semantics_eta_1_9.json` (43 rows) | `71/72` | `1/72` | `13` | `11` | `11/2` (`5.5`) | `12` (`2K^{12}`) |
| $63/512$ | Intermediate rational specialization (used in 2-group theorems) | — | — | `764/63` (`12.126984`) | `638/63` (`10.126984`) | `319/63` (`5.063492`) | `701/63` (`11.126984`) |
| $4033/32768$ | `pair_decrement_cert_full_eta_4033_32768.json` (42 rows); `corollary_constants_cert.json` | `7648096129 / 7648346112` | `249983 / 7648346112` | `48900 / 4033` (`12.124969`) | `40834 / 4033` (`10.124969`) | `20417 / 4033` (`5.062485`) | `44867 / 4033` (`11.124969`) |

**Exact Lean-to-JSON bridge (`eta = 1/9`):**
- `PairDecrementCoreW11.pdTarget` (`15` nonzero masks `0..44`) satisfies $\frac{1}{9216}\,\mathrm{pdTarget} = \mathrm{lhs\_coeffs} - \frac{71}{72}\,k_{\text{def}}$ identically, where $k_{\text{def}} = h_3 - \frac{1}{2} h_1 - \frac{1}{2} h_2$ is the entropic Ruzsa distance $d[X_1; X_2]$ across `pdTab`'s 67 subspaces of $(X_1, X_2, \tilde{X}_1, \tilde{X}_2)$.
- Both the 12-row integer-scaled `pdCert` in Lean (`prRows`) and the 43-row semantic LP certificate (`sum weight_y * rhs == 71/72`, dual column mismatch `0`) check cleanly.
- At $\eta = 4033/32768$, the 42-row LP dual matrix $y^T A$ matches `objective` identically (`rhs_sum = 7648096129/7648346112`, nonzero dual weights `>= 0` on all `le` rows).
- **Band widths (`BandsW11.lean`):** `H2_1_band_four` certifies band `4W`, `C2A_band_two` certifies band `2W`, and `lemma_H2_1_band_two` certifies band `2W`.

---

## 5. Non-Abelian 2-Group Constants & PFR Literature Comparison

### 5.1 Audited Constants for Heisenberg $H_n(\mathbb{F}_2)$ and Finite 2-Groups

All constants use symmetric entropic constant $c = 319/63 \approx 5.063492$ ($2c = 638/63 \approx 10.126984$, $1 + 2c = 701/63 \approx 11.126984$) from the $\eta = 63/512$ pair-decrement corollary, together with $\kappa = 7213/10000 \le 1/(2\ln 2)$:

- **Section obstruction & coset/quotient regimes:** $\sigma[U_S] \ge 1/2$ ($\ge 9/16$ if $V$ non-isotropic); binary entropy $h(1/4) = 2 - \frac{3}{4}\log_2 3 \approx 0.811278$; Parseval quotient bounds $\frac{1}{2(1/(2\ln 2)-1/2)} \approx 2.258891 < 2.26$ (isotropic, not totally singular) and $5.19$ (non-isotropic). Note the minor prose rounding `319/63 = 5.06` in informal summaries: exact value is $319/63 = 5.063492\dots$.
- **All finite 2-groups / $H_n(\mathbb{F}_2)$ covering & entropic bounds:** $2K^{701/63}$ and $|\Phi(G)| K^{701/63}$; $d \le \frac{319}{63}\sigma + \frac{1}{2}(\log_2|\Phi| - H(X \mid X \bmod \Phi))$.
- **Linear PFR on 2-groups with $|\Phi(G)| \le 2$:**
  - *Original certified (`cert_heis_linear_constants.py`, $x_0 = 7/10$, $\delta_0 = 4\times 10^{-5}$):* $\max(\text{caseA}=12505.0635,\, \text{caseB}=28.5377,\, \text{caseTS}=17.1970) \le \mathbf{12506}$, covering exponent $1 + 2\cdot 12506 = \mathbf{25013}$.
  - *Refined certified (`cert_heis_linear_constants_refined.py`, $x_0 = 141/200$, $\delta_0 = 1.4\times 10^{-4}$):* $\max(\text{caseA}=3576.4921,\, \text{caseB}=35.7383,\, \text{caseTS}=17.2134) \le \mathbf{3577}$, covering exponent $1 + 2\cdot 3577 = \mathbf{7155}$.
- **Central elementary abelian extensions $\Phi = \mathbb{F}_2^m$:** For $\sigma < \delta_0$, $d \le 17.20\sigma + 11.13\sigma = 28.33\sigma \le \mathbf{28.4}\sigma$; globally $d \le (28.4 + 12500m)\sigma$ (refined: $(28.4 + 3572m)\sigma$).

### 5.2 Primary PFR Literature Benchmark (Unpacked arXiv `.tex` Verified)

| Work | ArXiv / Publication | Setting | Exact Main Bound (Verbatim Verified) | Relation to Choice-Free Constants |
|---|---|---|---|---|
| **Gowers–Green–Manners–Tao (GGMT 2023)** | `arXiv:2311.05762`, *Ann. Math.* **201**(2):515–549 (2025) | $\mathbb{F}_2^n$ | Covering $2K^{12}$ (`Theorem pfr`; Liao notes $7+\sqrt{17}\approx 11.123$); updated preprint entropic $C'=11$ (`Theorem pfr-entropy`), covering $11$ via Liao | Uses compactness + `argmin`; our **choice-free** $\eta=4033/32768$ achieves $M'=10.125$ (`cov=11.125`), beating GGMT's original $12$ and $11$ |
| **Gowers–Green–Manners–Tao (GGMT 2024)** | `arXiv:2404.02244` | Abelian groups of torsion $m$ | Covering $(2K)^{O(m^3)}$ (`Theorem mainthm`), $H \subseteq \ell A - \ell A$; entropic $\ll m^3 d[X;Y]$ | Contrasts with our $\Omega(\log p)$ pair-decrement torsion lower bound |
| **J.-J. Liao (2024)** | `arXiv:2404.09639` | $\mathbb{F}_2^n$ | Covering $2K^9$ (`Theorem theorem:Marton`); two-law entropic $C'=10$ (`Theorem theorem:Marton-entropic`) | Uses compactness + `argmin` ($\eta < 1/8$) |
| **R. Raghavan (2025)** | `arXiv:2512.11217v2` | General finite abelian groups | `Theorem improvedFreiman` (Thm 1.4 in v2): $f(K) = O(\log(3K)\log\log(3K))$ (translates $\le \exp(f(K))$, dim $\le f(K)$, size $\le \exp(f(K))|A|$; abstract notes $\exp(C_\epsilon\log(2K)^{1+\epsilon})$) | Used for general abelian PFR / $\log\log K$ structure bridges |
| **Z. Song & S. Yue (2026)** | `arXiv:2608.30336v2` (Sept 2026) | $\mathbb{F}_2^n$ | Covering $2K^{5.287}$ (`Theorem thm:main`: exact $C_0 = \frac{1057363397}{200000000} = 5.286816985$); two-law entropic $\frac{7792457}{1000000} = 7.792457$ (`Corollary cor:entropic:general`); cites Green–Tao (2009) $C_* \ge 1.466$ | Best classical (`argmin`/compactness) exponent; our $10.125$ / $11.125$ contribution is the **choice-free / compactness-free / Lean-verified** descent regime |
| **S. Lovett & O. Regev (2017)** | `arXiv:1612.03332`, *Discrete Analysis* 2017:8 (`DOI: 10.19086/da.1640`) | $\mathbb{R}^n$ / $\mathbb{Z}^n$ | Refutes Euclidean GAP ("strong PFR") variant (`Theorem thm:main`: $|A \cap G| \le K^{-(1/(100c))\log\log K}|A|$) | Clarifies gap vs. convex progression formulations |

---

## 6. Constructive Open Extensions & Attribution Summary

1. **Completed Attribution Corrections:**
   - `DFZ2..DFZ6` are exact DFZ (2006 / 2011 Eqs. (19)–(23)) two-copy inequalities (not misremembered); `DFZ4`, `DFZ6`, and the previously omitted `DFZ11 Eq. (24)` `(3,2,2,2,1,1,2)` are now explicitly certified by exact-`Fraction` two-copy LP derivations.
   - `MatusFamilyW11` ($E_s$) matches Matúš (2007) Cor. 3(4) verbatim under `Yv B C A D`.
   - `SecondFamilyW11` ($G_s$) is accurately attributed to **Dougherty–Freiling–Zeger (`arXiv:1104.3602v1`, Section 6, Rule [2] iterated)** rather than Matúš's second infinite family.
2. **Remaining Formalization Extensions (Non-blocking, Well-Defined):**
   - Port the three exact-`Fraction` 2-copy certificates for `DFZ4` (`Eq. (23)`), `DFZ6` (`Eq. (21)`), and `Eq. (24)` into standalone `Init`-only `ConcreteW11` Lean 4 files (matching `DFZ2/3/5ConcreteW11.lean`).
   - Formalize **Matúš's actual second infinite list** (`nonShannon.tex:2244–2248`, whose $s=2$ member is `DFZ3`) via an alternating/multi-step copy compiler, since `FamilyCompilerW11`'s single-step 3-row compiler cannot generate it.
   - Formalize the $\eta = 4033/32768$ (42-row) LP certificate inside `PairDecrementCoreW11` alongside the already-verified $\eta = 1/9$ certificate.
