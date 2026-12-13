<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Choice-Free Discrete Mathematics & Physics in Lean 4

**61 standalone Lean 4 (`v4.34.1`, `Init`-only) packages · 445 `.lean` files · 0 `Classical.choice` · 0 `sorry` · 0 `native_decide`**

Every package below compiles directly against core Lean 4 `Init` with an empty `lake-manifest.json` (no Mathlib download required) and backs Monographs `Vol I` and `M1`–`M10` in [`01-monographs/`](../01-monographs/).

## Directory Structure

| Subdirectory | Packages | `.lean` Files | LOC | Scope & Companion Monographs |
| :--- | ---: | ---: | ---: | :--- |
| [`choice-free-foundations/`](choice-free-foundations/) | 49 | 327 | 190,593 | 45 Lake packages covering discrete mathematics, additive combinatorics, Boolean Fourier analysis, Szemerédi regularity/Roth, matroids, expanders, `CAT(0)` buildings, Grothendieck/$\mathrm{SoS}_4$, and $E_8$/Leech $\Lambda_{24}$ modular forms (`82/82 []`); plus 4 discrete-physics bundles (`82`–`91`, 1,652 theorems) backing `Vol I` and `M1`–`M8`. |
| [`extremal-combinatorics/`](extremal-combinatorics/) | 7 | 67 | 68,194 | Fano plane $\pi(\mathbb{F})=3/4$, hypercube $\Theta_{3,\dots,3}=1/2$ and vertex $Q_3$-free bounds, all-layer weak diamond-free & $D_5/D_6$-free posets, kissing numbers $\tau(8)=240$ & $\tau(24)=196{,}560$, and pretzel knot $P(7,7,7,2)$ lower bound (`M1`, `M2`, `M3`, `M10`). |
| [`discrete-geometry-and-sdp/`](discrete-geometry-and-sdp/) | 3 | 17 | 14,615 | Choice-free energy LP certificates (`EnergyLPCertificates`), unified kissing bounds (`UnifiedKissing`), and exact rational MRA SDP non-tightness (`MRASdpAllL`) (`M3`, `M8`). |
| [`topology-pqc-and-qldpc/`](topology-pqc-and-qldpc/) | 2 | 34 | 32,161 | Division-free integral Freudenthal–Tits $E_6$/$E_7$ over $\mathbb{Z}$ (`100_integral_e6_e7_freudenthal_tits`, 509 probed theorems) and two-sided Brittenham–Hermiller unknotting verification (`export_op1_two_sided_unknotting`, 651 public theorems) (`M10`). |

## Building Any Standalone Package

With [`elan`](https://github.com/leanprover/elan) installed (no network downloads beyond the pinned `leanprover/lean4:v4.34.1` toolchain):

```bash
# Example 1: 82/82 literal [] E8/Leech modular-forms & Section-7 positivity pillar
(cd 04-discrete-math-lean4/choice-free-foundations/38_leech_e8_zero_axiom_master && lake build && lake env lean MasterAxiomAudit.lean)

# Example 2: Combinatorial D4 triality Cartan automorphism shadow (builds in seconds)
(cd 04-discrete-math-lean4/choice-free-foundations/84_d4_triality_cartan_automorphisms && lake build && lake env lean VerifyAxioms.lean)

# Example 3: Integral Freudenthal-Tits E6 cubic norm & E7 quartic invariant over Z
(cd 04-discrete-math-lean4/topology-pqc-and-qldpc/100_integral_e6_e7_freudenthal_tits && lake build && lake env lean VerifyAxioms.lean)
```

For the fast 6-package atomic seed (`406/406` literal `[]` theorems, ~13 s full clean build), see [`02-atomic-lean4/`](../02-atomic-lean4/). Additional extended JSON/SDP/binary certificate tables and quantum-physics Lean packages are distributed in the companion GitHub Release asset `extended-certificates-archive-v1.1.1.zip`.
