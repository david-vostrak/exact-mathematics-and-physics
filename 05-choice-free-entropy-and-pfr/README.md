<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Finitary Entropic Additive Combinatorics and Polynomial Freiman–Ruzsa (`05-choice-free-entropy-and-pfr`)

Complete unified monograph (`46 pp.`) accompanied by **five disjoint, self-contained single-problem papers (`20–23 pp.` each)**, LaTeX sources (`tex/`), `7` standalone Lean `4.34.1` packages (`1,169` verified theorems, `0` `Classical.choice`/`sorry`), and `14` exact rational Python verification scripts.

## All 6 PDFs Side by Side (`152 pp.` Total)

| # | Manuscript PDF | Pages | Single Core Result |
| :---: | :--- | :---: | :--- |
| **0** | [**`00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf`**](./00_Complete_Monograph_Finitary_Entropy_and_PFR_2026.pdf) | **46 pp.** | Complete unified monograph assembling Papers 1–5 with full proofs and Appendix A verification tables |
| **1** | [**`01_Finitary_Shannon_Calculus_and_Nonpolyhedrality_of_Gamma4_2026.pdf`**](./01_Finitary_Shannon_Calculus_and_Nonpolyhedrality_of_Gamma4_2026.pdf) | **22 pp.** | Constructive non-polyhedrality of $`\overline{\Gamma}_4^*`$, Zhang–Yeung, Dougherty–Freiling–Zeger (DFZ) Eqs. (19)–(24), and infinite families $`E_s, G_s`$ over $`(\mathbb{Z}, \mathbb{Q})`$ |
| **2** | [**`02_Minimizer_Free_Marton_Conjecture_Over_F2_2026.pdf`**](./02_Minimizer_Free_Marton_Conjecture_Over_F2_2026.pdf) | **20 pp.** | Minimizer-free Marton covering bounds $`2K^{8.528}`$ (4-copy) and $`2K^{8.3029}`$ (5-copy), refutation of $`4 - \sqrt{15}`$, and $`66^4 = 18{,}974{,}736`$-tuple non-Shannon barrier |
| **3** | [**`03_Torsion_Barriers_and_Fiber_Negativity_in_Entropic_PFR_2026.pdf`**](./03_Torsion_Barriers_and_Fiber_Negativity_in_Entropic_PFR_2026.pdf) | **20 pp.** | Logarithmic torsion lower bounds $`\mathrm{C}_{\mathrm{ent}}(\mathbb{F}_p^n) > \frac{1}{2}\log_2 p - 0.172`$ & $`\mathrm{C}_{\mathrm{ent}}(G) > \frac{1}{2}\log_2 m - 0.2702`$ ($`m \ge 5`$), $`\mathbb{F}_3^n`$ / doubling obstruction, and $`\mathbb{F}_2^n`$ fiber negativity in entropic Polynomial Freiman–Ruzsa (PFR) |
| **4** | [**`04_Entropic_Quotient_Contraction_and_Linear_PFR_in_Finite_2_Groups_2026.pdf`**](./04_Entropic_Quotient_Contraction_and_Linear_PFR_in_Finite_2_Groups_2026.pdf) | **21 pp.** | Sharp quotient contraction, non-abelian fiber rigidity, and group-independent linear PFR ($`3577\,\sigma_+[X]`$) in finite $`2`$-groups with $`\lvert \Phi(G) \rvert \le 2`$ |
| **5** | [**`05_Max_Convolution_and_Polynomial_Convex_Covering_in_Zd_2026.pdf`**](./05_Max_Convolution_and_Polynomial_Convex_Covering_in_Zd_2026.pdf) | **23 pp.** | Sharp 1D max-convolution, unconditional polynomial convex covering across 10 classes in $`\mathbb{Z}^d`$, Rogers ellipsoids, two-scale Gaussian-smoothing dichotomy, and sharp $`4\times 4`$ box optimality ($`1.238613`$) |

## Directory Layout

- `00_...pdf` through `05_...pdf` — All `6` compiled PDFs (`152 pp.` total) side by side.
- [`tex/`](./tex/) — Complete LaTeX sources for all `6` manuscripts.
- [`lean4/`](./lean4/) — `7` standalone Lean `4.34.1` packages (`1,169 / 1,169` public theorems, `0` `Classical.choice`/`sorry`, `8/8` negative tests rejected).
- [`verifiers/`](./verifiers/) — Exact integer / `Fraction` / directed-rounding Python 3 verifiers (`14/14` master suite PASS + $`\mathbb{Z}^d`$ verifier PASS, zero third-party packages).
- [`docs/`](./docs/) — [`COEFFICIENTS_AND_LITERATURE_AUDIT.md`](./docs/COEFFICIENTS_AND_LITERATURE_AUDIT.md) — exact DFZ (2006/2011) Eqs. (19)–(24) and Matúš (2007) $`E_s`$ vs. DFZ $`G_s`$ attribution audit.

## Independent Verification (3 Commands)

```bash
# 1. Verify all 7 standalone Lean 4.34.1 packages (1,169 theorems + 8/8 negative tests)
python3 lean4/verify_all_lean4.py --clean

# 2. Verify all 14 standalone Python exact-rational / interval suites
python3 -I verifiers/verify_all_elementary_certificates.py

# 3. Verify Z^d max-convolution, convex covering, and box optimality certificates
python3 -I -O verifiers/verify_unc_plus_and_tau_elementary.py
```

## License

Apache License 2.0 (`SPDX-License-Identifier: Apache-2.0`).
