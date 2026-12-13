<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák. All rights reserved. -->

# Finitary Entropic Additive Combinatorics and PFR (`05-choice-free-entropy-and-pfr`)

Standalone `Init`-only Lean 4.34.1 formalizations (zero `Mathlib`, zero `Real`, zero `Classical.choice`, zero `sorry`, zero `native_decide`), exact rational Python verification scripts, and the full mathematical manuscript.

## Contents

| Directory | Contents | Verification |
|---|---|---|
| [`paper/`](./paper/) | [`choice_free_entropy_and_pfr.pdf`](./paper/choice_free_entropy_and_pfr.pdf), [`choice_free_entropy_and_pfr.tex`](./paper/choice_free_entropy_and_pfr.tex) | Compiles cleanly (`EXIT 0`, zero overfull `\hbox`) with `tectonic` / `xelatex` / `pdflatex` |
| [`lean4/`](./lean4/) | 7 standalone `Init`-only Lean 4.34.1 packages (`w8_abelian_tower`, `w10_entropy_bridge`, `w11_zero_defect_shannon`, `matus_nonpolyhedral`, `pair_decrement_certs`, `kl_split_certs`, `nonabelian_farkas`) | **`1,169 / 1,169` public theorems** (`205` `[]`, `328` `{propext}`, `636` `{propext, Quot.sound}`, `0` `Classical.choice`), **`8 / 8` negative tests rejected** |
| [`verifiers/`](./verifiers/) | Elementary Python 3 standard-library exact-integer / `Fraction` / directed-rounding `Decimal` verifiers + JSON certificates | `14 / 14` master suite PASS + $\mathbb{Z}^d$ / $\tau$-duality verifier PASS (`0` third-party packages) |
| [`docs/`](./docs/) | [`COEFFICIENTS_AND_LITERATURE_AUDIT.md`](./docs/COEFFICIENTS_AND_LITERATURE_AUDIT.md) — exact DFZ (2006/2011) Eqs. (19)–(24), Matúš (2007) $E_s$ vs. DFZ Rule [2] $G_s$ attribution, and unpacked arXiv `.tex` verification | Cross-checked in exact `Fraction` arithmetic |

## Main Results & Verification Scope

To maintain a clean boundary between machine-checked proofs and classical analytic proofs, every result in the manuscript falls into one of three explicit tiers:

1. **Full semantic `Init`-only Lean 4 formalizations** (Sections 2–4, core Section 5 `PairDecrementCoreW11`, and Section 8 Theorem 8.3 `Top8Top9ColAW10`):
   - Dyadic floor-logarithm $`\mathrm{flog}_M(n, d)`$, pure $`\mathbb{N}`$ AM–GM, zero-defect Gibbs at every resolution $`M \ge 1`$, Bishop constructive order equivalence $`\mathrm{LimLe}`$, and exact integer-power decidability of rational entropy inequalities (`w10_entropy_bridge`, `w11_zero_defect_shannon`).
   - Sharp abelian and central-kernel quotient contraction ($`\sigma_+[X] \ge \sigma_+[\pi(X)] + \frac{1}{2}\mathbb{E}[\sigma_+[X \mid \pi(X)]]`$) and universal non-abelian fibre rigidity ($`r_{L\text{-quot}} \le 2`$) (`w8_abelian_tower`, `w10_entropy_bridge`, `w11_zero_defect_shannon`, `nonabelian_farkas`).
   - Zhang–Yeung, three mutually independent DFZ two-copy inequalities (all six DFZ 2011 Eqs. (19)–(24) exact-LP certified), full $`S_4`$-irredundancy and cross-independence of Matúš's family $`E_s`$ and the DFZ Rule [2] family $`G_s`$, and constructive Bishop real-facet non-polyhedrality of $`\overline{\Gamma}_4^*`$ (`w11_zero_defect_shannon`, `matus_nonpolyhedral`).
   - Pure $`\mathbb{N}`$ curved-tube floor sum $`6\sum_{s=0}^{2R-2}\Delta_s^+ + 21R \ge R^2`$ (`w10_entropy_bridge/Top8Top9ColAW10`).
2. **Kernel-checked zero-axiom Farkas and integer certificates in Lean 4** (Sections 5–6; `pair_decrement_certs`, `kl_split_certs`):
   - Minimiser-free Marton descent over $\mathbb{F}_2^n$ (swapped-start $40834/4033 \approx 10.125$, covering $2K^{44867/4033} < 2K^{11.125}$); split-penalty KL certificates refuting $4 - \sqrt{15}$ as the 4-copy ceiling with covering bounds $2K^{8.528}$ (4 copies) and $2K^{8.3029}$ (5 copies, exact rational exponent $1136933739/136933739 \approx 8.3028021$), calibrated transparently against Zhao Song and Song Yue's classical $2K^{5.287}$ (`arXiv:2608.30336v2`).
   - $\mathbb{F}_3^n$ 4-copy pair-template barrier and prime-torsion collapse witnesses up to $p = 1{,}000{,}003$.
3. **Classical analytic proofs in the manuscript + exact rational Python verifiers** (Sections 5–8; `verifiers/`):
   - Final Ruzsa covering step $2K^C$; $18{,}974{,}736$-tuple non-Shannon 4-copy barrier; template-free collapse $\mathrm{C}_{\mathrm{ent}}(\mathbb{F}_p^n) > \frac{1}{2}\log_2 p - 0.172$ ($p \ge 5$, interval-verified $p \le 6000$) and $\mathrm{C}_{\mathrm{ent}}(G) > \frac{1}{2}\log_2 m - 1.64$ ($m \ge 5$, interval-verified $m \le 3000$), juxtaposed with the quasi-polynomial upper bound $m(3K)^{C_R(2+\log m)\log\log(3K)}$ conditional on Rushil Raghavan (`arXiv:2512.11217v2`, Theorem 1.4).
   - Zero-group-factor linear PFR in finite $2$-groups with $\lvert \Phi(G) \rvert \le 2$: $\min_{H \le G} d[X; U_H] \le 3577\,\sigma_+[X]$ ($2K^{7155}$ left cosets), and $m$-independent $28.4\,\sigma_+[X]$ for small doubling in central extensions $1 \to \mathbb{F}_2^m \to G \to \mathbb{F}_2^d \to 1$.
   - Sharp 1D max-convolution, unconditional polynomial proper convex covering across ten classes in $\mathbb{Z}^d$, Haar-random Lovett–Regev ellipsoids (conditional on Rogers 1955), deterministic smooth-or-slice dichotomy, and universal $\tau$-duality with exact $4 \times 4$ box bound $\frac{\log 4}{\log(49/16)} \approx 1.2386$.

## Independent Verification (3 Commands)

```bash
# 1. Verify all 7 Init-only Lean 4.34.1 packages (1,169 theorems + 8/8 negative tests)
python3 lean4/verify_all_lean4.py --clean

# 2. Verify all 14 elementary Python exact-rational / interval suites
python3 -I verifiers/verify_all_elementary_certificates.py

# 3. Verify Z^d max-convolution, convex covering, box optimality, and tau-duality certificates
python3 -I -O verifiers/verify_unc_plus_and_tau_elementary.py
```

## License

Apache License 2.0 (`SPDX-License-Identifier: Apache-2.0`).
