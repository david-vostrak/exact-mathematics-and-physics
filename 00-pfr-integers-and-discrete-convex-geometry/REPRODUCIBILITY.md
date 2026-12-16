<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Reproducibility Protocol, Lean 4.34.1 Atlas, and Exact-Arithmetic Verification Scripts

This standalone reproducibility note documents the machine-checked Lean 4.34.1 formalization modules and exact-arithmetic Python verification scripts accompanying the monograph *Quasipolynomial Freiman--Ruzsa Structure over the Integers with Linear Dimension and Discrete Convex Geometry* and its companion papers in `00-pfr-integers-and-discrete-convex-geometry/`.

All mathematical proofs stand on their own inside the manuscripts; this document records the computational verification artifacts separately from the mathematical text.

---

## 1. Axiom Policy and Verification Status (Honest Separation)

Every Lean 4 module in `lean4/` imports only core `Init` (no Mathlib) and is checked for zero occurrences of `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `native_decide`.

| Status Category | Modules | Public Theorems | Strictly Axiom-Free | At Most `propext`/`Quot.sound` | Disallowed (`Classical.choice`, `sorryAx`, `Lean.ofReduceBool` / `native_decide`) |
|---|---|---:|---:|---:|---:|
| **Live-compiled & kernel-checked** (Lean 4.34.1) | `#1`–`#10` (+ `MonographReadingOrderIndex.lean`) | **666** | 54 | 612 | **0** |
| **Static pre-flight audited** (awaiting live Lean 4.34.1 pass) | `#11`–`#14` (companion modules) | **348** | pending live pass | pending live pass | **0** (static audit) |
| **Repository total** | **14 standalone modules** | **1,014** | 54 confirmed | 612 confirmed | **0** |

> **Important honesty note:** Modules `#11`–`#14` (`348` public theorems) have passed static pre-flight auditing (zero Mathlib imports, zero `Classical.choice`/`sorry`/`admit`/`Float`/`native_decide`) and await a live `leanprover/lean4:v4.34.1` compiler pass. Only Modules `#1`–`#10` (`666` public theorems) are currently kernel-compiled.

---

## 2. Inventory of Lean 4.34.1 (`Init`-only) Modules

### 2.1 Live-Compiled Monograph Proof Modules (`#1`–`#10`)

| # | Module Filename (`lean4/`) | Scope | Public Thms | Axiom-Free | Disallowed |
|---:|---|---|---:|---:|---:|
| 1 | `FinitaryPrimitives.lean` | List Cauchy--Schwarz and discrete tent-kernel lemmas (§2) | 34 | 3 | 0 |
| 2 | `SymmetryCenterZeroWrap.lean` | Centered modular Freiman-2 rounding and wrap-free lift (§2) | 19 | 2 | 0 |
| 3 | `FreimanQuotientLift.lean` | Freiman-$k$ quotient preservation and rigidity lemmas (§2) | 24 | 0 | 0 |
| 4 | `ZeroWrapAndReductionCore.lean` | Wrap-free cut witnesses, Ruzsa kernels, and reduction bounds (§2) | 211 | 22 | 0 |
| 5 | `TypeLikelihoodAndLift.lean` | Kelley--Meka (all $m$), $\Phi_N/\Psi_N$, doubling excess, $L(n)$, Fannes, Pinsker, Freiman-$H$ embedding, convexification cases (§2–§4) | 70 | 3 | 0 |
| 6 | `RationalDFTBohrPFRZ.lean` | Rational DFT, Bohr sets, rank-jump witnesses, $d_{\mathbb{Z}} \le 2000k$ (§5) | 59 | 1 | 0 |
| 7 | `StepConcavePeelVolume.lean` | Discrete log-concave variance and $64^r$ recursive coordinate decomposition (§6) | 34 | 5 | 0 |
| 8 | `DiscreteConvexRigidity.lean` | Hölder, Stirling, Faulhaber 1–4, Brunn--Minkowski, $\mathbb{E}[x^4]$, $36^{2r}$ $\mathrm{LDL}^\top$, Reverse Minkowski, cosets (§2, §6–§8) | 94 | 4 | 0 |
| 9 | `BarnesWallMinimalNorm.lean` | $\mathrm{BW}_{16}$ minimal norm 8 and discrete Rogers--Shephard shells (§8) | 62 | 10 | 0 |
| 10 | `SublatticePeeling.lean` | Sublattice coset counts, $D_{\mathrm{covol}}$, and parity-mesh cancellation (§8) | 59 | 4 | 0 |
| **Index** | `MonographReadingOrderIndex.lean` | Reading-order re-export and live `#print axioms` check across `#1`–`#10` | 119 | 4 | 0 |

### 2.2 Companion `Init`-Only Modules (`#11`–`#14`, Awaiting Live Compiler Pass)

| # | Module Filename (`lean4/`) | Companion Scope | Public Thms | Status |
|---:|---|---|---:|---|
| 11 | `Mod2RankAndProperization.lean` | Paper 09: $\mathbb{F}_2^m$ rank induction, $10^r$ prime-avoidance properization, Bernoulli $L^2$-averaged Bohr, regularized packing | 90 | Static audit passed; awaiting live Lean 4.34.1 pass |
| 12 | `ClusterRectificationAndMatrixFisher.lean` | Paper 10: finite-index $\frac{3125}{4096}$ monotonicity, $q(x) < r + 4$, $(14^r, 35^r)$ packing, $4^{-d}$ rounding, $\mathrm{SL}_2(\mathbb{Z})$ shear, CRT | 89 | Static audit passed; awaiting live Lean 4.34.1 pass |
| 13 | `SpectralF2LaplacianAndL4Doubling.lean` | Paper 11: $\mathcal{L}_{\mathrm{F2}}^{\mathrm{norm}}$ cube gap $> 8/3$, corner-collapse refutation, $L^4$ spectral doubling, binary & log-concave Matrix-Fisher | 92 | Static audit passed; awaiting live Lean 4.34.1 pass |
| 14 | `StrongPFRInterleavedLyapunov.lean` | Paper 12: subset-energy descent, parity bounds, post-porosity slicing gates, coordinate-cross gap, rational exponential gates | 77 | Static audit passed; awaiting live Lean 4.34.1 pass |

---

## 3. Exact-Arithmetic Python Verification Scripts (`verifiers/`)

All numerical tables, explicit witnesses, and high-dimensional lattice counts in the monograph and companion papers are checked offline by deterministic Python 3 scripts run in isolated mode (`python -I -B -u`) using exact integer and `fractions.Fraction` arithmetic (zero floating-point arithmetic).

Principal verification scripts in `verifiers/`:
- `sec04_mary_universal_lift_klogk_verify.py`
- `sec04_universal_lift_hull_walls_verify.py`
- `sec05_rational_dft_bohr_closure_verify.py`
- `sec06_general_symmetric_covlll_verify.py`
- `sec07_zero_c2_reverse_minkowski_verify.py`
- `sec08_bw_ambient_barrier_parity_verify.py`
- `sec08_blind_plateau_hnf_coset_verify.py`
- `sec08_adversarial_tie_deg2hop_audit.py`
- `verify_09_polynomial_freiman2_lifts.py`
- `verify_10_pontryagin_lifting_and_rectification.py`
- `verify_11_spectral_f2_and_l4_doubling.py`
- `verify_12_approximate_freiman2_homomorphisms.py`
- `verify_12_strong_pfr_interleaved_lyapunov.py`
- `verify_12_halfspace_w_le_1_and_noncomm.py`
- `verify_12_holonomy_and_odd_srank.py`

*(Exact SHA-256 digests for every script and file in the repository are recorded in the root `SHA256SUMS.txt` manifest.)*

---

## 4. Offline Reproduction Commands

On any workstation with Lean 4.34.1 (`leanprover/lean4:v4.34.1`) and Python 3.10+:

```bash
# 1. Compile the 10 monograph Init-only Lean 4.34.1 modules inside lean4/:
cd 00-pfr-integers-and-discrete-convex-geometry/lean4
for f in FinitaryPrimitives SymmetryCenterZeroWrap FreimanQuotientLift \
         ZeroWrapAndReductionCore TypeLikelihoodAndLift RationalDFTBohrPFRZ \
         StepConcavePeelVolume DiscreteConvexRigidity BarnesWallMinimalNorm \
         SublatticePeeling; do
  lean -o "${f}.olean" "${f}.lean"
done
LEAN_PATH=. lean MonographReadingOrderIndex.lean

# Optional live compilation of companion modules #11-#14:
lean Mod2RankAndProperization.lean
lean ClusterRectificationAndMatrixFisher.lean
lean SpectralF2LaplacianAndL4Doubling.lean
lean StrongPFRInterleavedLyapunov.lean

# 2. Run exact-arithmetic Python verifiers in isolated mode:
cd ..
for s in verifiers/*.py; do
  python -I -B -u "$s"
done
```
