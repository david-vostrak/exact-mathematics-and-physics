<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák. All rights reserved. -->

# Zero-Float Exact Rational Certification Across Eight Domains of Physics & Physical Chemistry (`06-eight-domain-exact-physics-certifiers`)

Self-contained zero-floating-point exact rational verification suite and companion mathematical manuscript covering eight problems across condensed-matter topology, nonequilibrium heat conduction, chemical reaction networks, atomic dispersion chemistry, quantum information, molecular excited-state spectroscopy, kinetic gas theory, and discrete general relativity.

## Contents

- [`paper/exact_zero_float_eight_physics_certifiers.pdf`](./paper/exact_zero_float_eight_physics_certifiers.pdf) & [`.tex`](./paper/exact_zero_float_eight_physics_certifiers.tex) — Full publication-style `amsart` manuscript covering all eight domains with explicit algebraic proofs, outward-rounded rational enclosures, and explicit continuum scope boundaries.
- [`verifiers/`](./verifiers/) — Eight standalone standard-library Python verifiers (`verify_phys01..08.py`), eight JSON certificates (`cert_phys01..08.json`), and master runner [`verify_all_eight_physics.py`](./verifiers/verify_all_eight_physics.py) (`8/8` domains PASS, `24/24` negative validation checks rejected, `< 3 s` total runtime, zero external packages, zero floating-point operations).

## Independent Verification (1 Command)

```bash
python3 -I -B verifiers/verify_all_eight_physics.py
```

### Scope of `verifiers/` vs. Extended-Precision Companion Runs

Running `verify_all_eight_physics.py` replays all eight primary certification suites (`cert_phys01..08.json`) and all `24/24` negative validation checks: same-data $`N = 6`$ Hydrogen $`C_6`$ baseline and double-pole enclosures (`cert_phys04`), $`3\times 3`$ / $`4\times 4`$ / pure-state Umegaki DPI and Petz recovery (`cert_phys05`), 36-step Sylvester $`E_0, E_1, E_2`$, Temple–Lehmann, Davis–Kahan-padded $`S_{\mathrm{TRK}}`$ and $`f_{01}`$, and coupled perturbation bounds (`cert_phys06`), staggered Kitaev $`L \in \{16, 32, 64\}`$ Pfaffians and stability radii plus Kasteleyn hydrocarbons (`cert_phys01`), KMP/SSEP heat conduction and $`10^{-6}`$ Sturm–Bareiss brackets (`cert_phys02`), Schnakenberg $`10^{-12}`$, Oregonator, Schlögl, and discrete Neumann modes (`cert_phys03`), Kac $`N=3\dots 1000`$ and D2Q9 BGK/MRT (`cert_phys07`), and $`5\times 5`$ (28-step) / $`7\times 7`$ / $`8\times 8`$ Brill waves (`cert_phys08`). Higher-precision stress-test runs cited in the manuscript ($`10^{-30}`$ DPI, 112-step CAS, $`10^{-30}`$ KMP and Schnakenberg, and 80-step Brill bisection) use the exact same rational matrices and routines with increased iteration/series parameters; the extended multipole and Helium dispersion runs ($`N = 24`$, order 80 $`C_6`$, and $`C_8, C_9, C_{10}, {}^4\mathrm{He}`$) live in the companion monographs and extended certificate archives indexed in the top-level repository manifest.

## License

Apache License 2.0 (`SPDX-License-Identifier: Apache-2.0`).
