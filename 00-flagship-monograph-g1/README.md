<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Quasipolynomial Freiman–Ruzsa Structure over the Integers with Linear Dimension and Discrete Convex Rigidity

**Author:** David Vostřák · **Document:** [`Monograph_G1_ChoiceFree_Convex_PFR_Integers_2026.pdf`](Monograph_G1_ChoiceFree_Convex_PFR_Integers_2026.pdf) (`85 pp.`) · **License:** [Apache-2.0](../LICENSE)

This directory contains the flagship 2026 monograph (compiled PDF and complete 14-file LaTeX source), its companion standalone Lean `4.34.1` (`Init`-only) formalization suite (`10` proof modules + reading-order index, `666` public theorems, `0` occurrences of `Classical.choice`, `sorryAx`, or `native_decide`), and `8` exact integer/rational Python verification scripts matching Appendix A of the monograph.

---

## Main Results

Let $`A \subset \mathbb{Z}`$ be a finite nonempty set with $`\lvert A + A \rvert \le K \lvert A \rvert`$ ($`K \in \mathbb{Q}_{\ge 1}`$), and set $`k := \mathrm{bitlen}(3\lceil K \rceil)`$ and $`b_k := \mathrm{bitlen}_{\mathrm{std}}(k)`$ (so $`k = \Theta(\log(3K))`$ and $`2^{O(k b_k)} = 2^{O(\log(3K)\log\log(3K))}`$). Every definition, construction, and positive proof operates strictly within finite integer and rational arithmetic $`(\mathbb{Z}, \mathbb{Q})`$ without real or complex numbers, compactness, transcendental functions, continuous volume, or the Axiom of Choice.

1. **Theorem A — Unconditional Quasipolynomial $`\mathrm{PFR}(\mathbb{Z})`$ at Linear Dimension (§1, §3–§5):**
   $`A`$ is covered by $`\lvert T \rvert \le 4K \cdot 2^{160 k L_{\max}} = 2^{O(k b_k)}`$ translates of a proper centered convex progression $`P_{\mathrm{conv}} = \Phi(\widehat{C}_{\mathbb{Q}} \cap \mathbb{Z}^{d_{\mathbb{Z}}})`$ of size $`\lvert P_{\mathrm{conv}} \rvert \le 16\lvert A \rvert \cdot 2^{46 k L_{\max} + 2} = 2^{O(k b_k)} \lvert A \rvert`$ and **linear dimension** $`d_{\mathbb{Z}} \le 2000 k = O(\log(3K))`$, improving the $`O(k \log k)`$ dimension of earlier quasipolynomial bounds via $`M`$-ary dissociation at $`M = 2^{b_k + 16} = \Theta(k)`$, a homogeneous type-likelihood potential $`\Psi_N`$, and a finite-polynomial DFT on $`\mathbb{Z}/P\mathbb{Z}`$.
2. **Theorem B — Fourier-Free Linear-Rank Freiman $`H`$ Lifting & Bounded-Diameter Closure (§4):**
   Without Fourier analysis or Bohr sets, constructs a dense symmetric covering core $`X_0 = S - S`$ and an injective universal Freiman $`H`$ lattice lift $`\pi : X_0 \hookrightarrow \Lambda \cong \mathbb{Z}^{d'}`$ ($`H = O(k^2)`$) of linear rank $`d' < 1050 k`$, achieving unconditional Fourier-free convex closure across bounded-quotient-diameter and dense-subset regimes (Regimes A, B, B', and C), and isolating the large-diameter regime $`\Delta_{\mathrm{Cay}} \gg H`$ as an explicit open problem (§9).
3. **Theorem C — Discrete Convex Lattice Rigidity, Reverse Minkowski Bounds, and Sublattice Peeling (§6–§8):**
   - General 0-symmetric convex body closure: $`\lvert \mathcal{E}_{\mathrm{cov}}(2r) \cap \mathbb{Z}^r \rvert^2 \le 36^{2r} \prod_{i=1}^r \max(1, d_i(U))`$ for every $`U \in \mathrm{GL}_r(\mathbb{Z})`$, yielding $`\lvert \mathcal{E}_{\mathrm{cov}}(2r) \cap \mathbb{Z}^r \rvert \le (72 r^2)^r \lvert C \cap \mathbb{Z}^r \rvert`$ for every full-rank $`C = -C \subset \mathbb{Q}^r`$.
   - Sharp $`(2m-1)^r`$ ($`3^r`$ at $`m=2`$) discrete Brunn–Minkowski dilation, sharp $`3^{-(r-1)}`$ slice-cliff floor, step-concave fourth-moment bound $`\mathbb{E}[x^4] \le 6\sigma^4 + \sigma^2`$, and leaf-independent $`64^r \lvert S \rvert`$ windowed cliff peeling.
   - Logarithm-free multiplicative Harder–Narasimhan filtration and discrete Reverse Minkowski bounds $`\lvert B_2^r(2r) \cap \Lambda \rvert^2 \le 256^r (\prod_m k_m!) D_{\mathrm{covol}}(\Lambda)^2`$ and $`\lvert X \rvert^2 \le (35 B_\sharp)^{2r} D_{\mathrm{covol}}(\Lambda)^2`$ without continuous volume or theta functions.
   - Four-branch sublattice–quotient dichotomy and blind Plateau-HNF + 2-hop additive-closure recovery of hidden sublattices without prior sublattice metadata.
4. **Theorem D — Matching Obstructions and Lower Bounds (§2, §4–§8):**
   Includes an explicit Barnes–Wall family $`X_m^{\mathrm{Q}\circ}(M) \subset \mathbb{Z}^m`$ uniform modulo $`2\mathbb{Z}^m`$ forcing $`K^{\Omega(\log\log K)}`$ overhead on every ambient symmetric cover (whereas passing to $`\Delta = \mathrm{BW}_m`$ achieves cover ratio 1), universal convex-hull $`2^{\Omega(r b_r)}`$ and Bohr-pullback rank-jump witnesses, sharp $`3^{-(r-1)}`$ discrete convex cliffs, the torsion-free $`2X_1`$ type-likelihood defect $`\Omega^\Psi > 1`$, the binary Chang $`\Omega(d \,\mathrm{bitlen}\, d)`$ barrier, and $`\Omega(h^2 k^2)`$ single-shot $`L^{2p}`$ walls.

**Scope and Open Frontier (§9):** Theorem A uses finite rational-bracket harmonic analysis on $`\mathbb{Z}/P\mathbb{Z}`$; both the polynomial $`K^{O(1)}`$ covering exponent for unrestricted $`\mathrm{PFR}(\mathbb{Z})`$ and the fully Fourier-free closure of the large-quotient-diameter regime ($`\Delta_{\mathrm{Cay}} \gg H`$) remain explicitly open.

---

## Directory Contents

- `Monograph_G1_ChoiceFree_Convex_PFR_Integers_2026.pdf` — Complete monograph (`85 pp.`).
- `tex/` — Complete `14`-file LaTeX source (`Monograph_G1_ChoiceFree_Convex_PFR_Integers_2026.tex`, `00_preamble.tex`, `sec01`–`sec09`, `appA`, `appB`, `bibliography.tex`).
- `lean4/` — `10` standalone `Init`-only Lean `4.34.1` proof modules (`666` public theorems: `54` strictly axiom-free, `612` using at most `propext` and `Quot.sound`), the reading-order entrypoint `MonographReadingOrderIndex.lean` (`119` capstone re-exports), and `lean-toolchain` (`leanprover/lean4:v4.34.1`).
- `verifiers/` — `8` exact integer/rational Python 3 verification scripts covering Sections 4–8 (full SHA-256 digests and scope recorded in Appendix A, Table 2).

---

## Offline Reproduction (Matches Appendix A)

On any offline workstation with Lean `4.34.1` and Python `3.10+` (standard library only, no third-party packages):

```bash
# 1. Check standalone Init-only Lean 4.34.1 modules (from inside lean4/):
cd lean4
lean TypeLikelihoodAndLift.lean
lean RationalDFTBohrPFRZ.lean
lean DiscreteConvexRigidity.lean
lean MonographReadingOrderIndex.lean

# 2. Run all 8 exact-arithmetic verification scripts (isolated mode, no bytecode):
cd ..
python -I -B -u verifiers/sec04_mary_universal_lift_klogk_verify.py
python -I -B -u verifiers/sec04_universal_lift_hull_walls_verify.py
python -I -B -u verifiers/sec05_rational_dft_bohr_closure_verify.py
python -I -B -u verifiers/sec06_general_symmetric_covlll_verify.py
python -I -B -u verifiers/sec07_zero_c2_reverse_minkowski_verify.py
python -I -B -u verifiers/sec08_bw_ambient_barrier_parity_verify.py
python -I -B -u verifiers/sec08_blind_plateau_hnf_coset_verify.py
python -I -B -u verifiers/sec08_adversarial_tie_deg2hop_audit.py
```

### Lean 4.34.1 Module Inventory (Appendix A, Table 1)

| # | Module (`lean4/`) | Scope | Theorems | Axiom-Free | `sorry`/`choice` |
|---:|---|---|---:|---:|---:|
| 1 | `FinitaryPrimitives.lean` | List Cauchy–Schwarz & discrete tent kernels (§2) | 34 | 3 | 0 |
| 2 | `SymmetryCenterZeroWrap.lean` | Quarter-arc Freiman-2 rounding & zero-wrap lift (§2) | 19 | 2 | 0 |
| 3 | `FreimanQuotientLift.lean` | Freiman $`k`$ quotient preservation & rigidity (§2) | 24 | 0 | 0 |
| 4 | `ZeroWrapAndReductionCore.lean` | Zero-wrap cut witnesses, Ruzsa kernels & reductions (§2) | 211 | 22 | 0 |
| 5 | `TypeLikelihoodAndLift.lean` | Kelley–Meka all $`m`$, $`\Phi_N/\Psi_N`$, $`2X_1`$ defect, $`L(n)`$, Fannes, Pinsker, $`M`$-ary lift, Regimes A–C (§2–§4) | 70 | 3 | 0 |
| 6 | `RationalDFTBohrPFRZ.lean` | Polynomial DFT, Bohr sets, rank-jump witnesses, $`d_{\mathbb{Z}} \le 2000k`$ (§5) | 59 | 1 | 0 |
| 7 | `StepConcavePeelVolume.lean` | Step-concave variance & $`64^r`$ peel-tree closure (§6) | 34 | 5 | 0 |
| 8 | `DiscreteConvexRigidity.lean` | Hölder, Stirling, Faulhaber 1–4, BM, $`\mathbb{E}[x^4]`$, $`36^{2r}`$ $`\mathrm{LDL}^\top`$, Reverse Minkowski, cosets (§2, §6–§8) | 94 | 4 | 0 |
| 9 | `BarnesWallMinimalNorm.lean` | $`\mathrm{BW}_{16}`$ minimal norm 8 & discrete Rogers–Shephard shells (§8) | 62 | 10 | 0 |
| 10 | `SublatticePeeling.lean` | Sublattice coset counts, $`D_{\mathrm{covol}}`$, & parity-mesh cancellation (§8) | 59 | 4 | 0 |
| — | **Total (10 modules)** | **Sections 1–8** | **666** | **54** | **0** |
| Index | `MonographReadingOrderIndex.lean` | Reading-order re-export & live `#print axioms` check of 119 capstones | 119 | 4 | 0 |
