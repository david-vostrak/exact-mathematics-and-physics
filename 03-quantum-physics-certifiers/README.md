<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Zero-Float Quantum Physics & Chemistry Certifiers

Ten standalone exact-rational verifiers written strictly in the Python 3 standard library (`int`, `fractions.Fraction`). Every verifier enforces an AST zero-float self-audit (`0` float literals, `0` `float` calls, `0` third-party packages), checks exact rational algebraic identities from first principles, and runs an adversarial mutation suite verifying that tampered certificates are rejected.

## One-Command Execution

From the repository root:

```bash
python -I -X utf8 -B -W error 03-quantum-physics-certifiers/verify_all_physics.py
```

## Certified Suites (10/10)

| Directory | Verifier Script | Certified Physical Result & Adversarial Suite |
| :--- | :--- | :--- |
| [`tfim-3d-ising-5p0208-5p4180/`](tfim-3d-ising-5p0208-5p4180/) | `verify_wallbreaker_r2_zero_float.py` | 3D transverse-field Ising model (`C_33`, $2^{33} = 8.59 \times 10^9$ states) 5-point $\Lambda$-wall rigorous critical window $h_c^{\mathrm{3D}} \in [5.0208, 5.4180]$ (`12/12` mutations rejected) |
| [`tfim-3d-lambda-simon-lieb/`](tfim-3d-lambda-simon-lieb/) | `verify_wallbreaker_r2_zero_float.py` | 3D TFIM $\Lambda$-Simon–Lieb upper bounds: `C_27` $\le 5.4250$, `C_33` $\le 5.4200$ (`10/10` mutations rejected) |
| [`tfim-3d-ehrenfest-5plus/`](tfim-3d-ehrenfest-5plus/) | `verify_tfim3d_5plus_zero_float.py` | 3D TFIM Ehrenfest-deflated DoubleStar-12 + $2\times 2\times 4$ Glued-CMFT lower bound $h_c^{\mathrm{3D}} \ge 5.00$ |
| [`quantum-chemistry-2rdm/`](quantum-chemistry-2rdm/) | `verify_vt6_zero_float.py`, `verify_vt6b_zero_float.py`, `verify_vt6c_zero_float.py` | Hardened zero-float quantum chemistry (`VT-6` reduced-support `T2`, `VT-6B` multireference curves + `BeH2` avoided crossing, `VT-6C` `K8`/`K10` split-valence) with cryptographic Hamiltonian pinning & `--test-mutations` |
| [`hubbard-2d-3d/`](hubbard-2d-3d/) | `verify_vt_phys1_hubbard.py` | Hardened 2D Hubbard `DQG+T1+T2` exact rational bounds (`15/15` certificates, `14/14` mutations rejected) |
| [`reduced-support-energy-witness/`](reduced-support-energy-witness/) | `verify_reduced_support_energy_witness.py` | Reduced-support energy witnesses (`VT-1`/`VT-2` models, stoquastic vs. frustrated gauges, Yang–Mills Airy bounds) + exact `K18` witness (`cert_k18.json`) |
| [`yang-mills-mass-gaps/`](yang-mills-mass-gaps/) | `verify_vt5_zero_float.py`, `verify_vt_phys2_ym.py` | Yang–Mills `VT-5` excited spectral crossovers & `VT-PHYS-2` $D=3$ $SU(3)$ and $D=2$ $SU(2)$ lattice mass-gap certifications |

Companion monographs: [`01-monographs/Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf`](../01-monographs/Exact_Critical_Field_Bounds_for_Quantum_Ising_Phase_Transitions_2026.pdf), [`01-monographs/Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf`](../01-monographs/Exact_Rational_2RDM_Bounds_for_Molecular_Quantum_Chemistry_2026.pdf), [`01-monographs/Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf`](../01-monographs/Exact_Bounds_for_Hubbard_Lattices_and_Frustrated_Antiferromagnets_2026.pdf), [`01-monographs/Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf`](../01-monographs/Exact_Spectral_Bounds_for_Yang_Mills_Matrix_Mechanics_and_Schrodinger_Operators_2026.pdf) (plus focused single-problem papers in [`01-monographs/standalone-papers/`](../01-monographs/standalone-papers/README.md)); per-volume commands in [`01-monographs/COMPANION_SERVICE_INDEX.md`](../01-monographs/COMPANION_SERVICE_INDEX.md).
