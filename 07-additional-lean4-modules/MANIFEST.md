<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- Copyright (c) 2026 David Vostřák -->

# Standalone `Init`-Only Lean 4.34.1 Modules Manifest (`20` Modules, `588` Verified Theorems)

- **Lean Toolchain:** `leanprover/lean4:v4.34.1` (`import Init` only — no external packages, no `Classical.choice`, no `sorryAx`, no `Lean.ofReduceBool`)
- **Total Verified Modules:** `20 / 20` (`0` errors, `0` warnings)
- **Total `#print axioms`-Verified Public Theorems:** `588` (`140` axiom-free `[]`; remaining depend only on `[propext]` or `[propext, Quot.sound]`)
- **Total Lines / Bytes:** `11,780` lines / `613,740` bytes

## Summary by Subdirectory

| Subdirectory | Scope | Modules | Verified Theorems | Axiom-Free (`[]`) | Non-Constructive Axioms |
|---|---|---:|---:|---:|---:|
| `physics-and-monographs/` | Vol. I, Monographs M1b/M2/M3/M7b/M8/M10a/M12–M15 & Paper 06 | 9 | 353 | 68 | 0 |
| `additive-entropy-and-grassmann/` | Grassmann Pfaffian/$U^4$, Non-Abelian PFR, Graph AM–GM & Thermo Bridge | 11 | 235 | 72 | 0 |
| **TOTAL** | **All standalone modules** | **20** | **588** | **140** | **0** |

## Module Inventory & SHA-256 Checksums

| # | Subdirectory | File | Lines | Bytes | Verified Theorems | Axiom-Free | SHA-256 |
|---:|---|---|---:|---:|---:|---:|---|
| 1 | `physics-and-monographs` | `m13a_m13b_wave12_core.lean` | 625 | 30127 | 19 | 8 | `61756B274A05F68B12A4F9F2A41A7560893DF43F7B5B705ED84E8ECD5F095D3C` |
| 2 | `physics-and-monographs` | `m14_m12_finite_core.lean` | 485 | 20259 | 24 | 9 | `B671BB8BF1F1DE77D23627018E103CD619422B7F364C0E335F1B5ECCCF02E1E8` |
| 3 | `physics-and-monographs` | `m15_finite_core.lean` | 599 | 24193 | 28 | 4 | `C04A3FC049FB68CDFFF96909964900DA5A45ED9E5124533DAE0B1D2B29301F0F` |
| 4 | `physics-and-monographs` | `m3_m2_m1b_wave10_core.lean` | 1398 | 135472 | 36 | 4 | `F92310AA36B5D95EB3DDACA28B4D638CDFBD07803ABE43B5B4FCC17E60D44F3B` |
| 5 | `physics-and-monographs` | `m7b_star_erratum_rescue.lean` | 1094 | 56223 | 55 | 15 | `C65347A8076B20CFCA96176C54F1BC2469A27FC5D6A93B8696081DDC789F3AE7` |
| 6 | `physics-and-monographs` | `m8_m10a_wave4_core.lean` | 780 | 45941 | 18 | 4 | `8DBDBCBC27E72DCB8EB9552A9B6893B04CA8EA317139887BFFC3583B3FD7F3E9` |
| 7 | `physics-and-monographs` | `paper06_transfer_and_brill_core.lean` | 515 | 24736 | 28 | 3 | `F524F0405C73EAA82C6C33CEEA72AC4B49CF10853F590A57812A246A988883FB` |
| 8 | `physics-and-monographs` | `vol1_coarse_contamination.lean` | 564 | 24558 | 34 | 5 | `018F786AACA9637C3509C4F9CD338BCB8EE7A389067A0A0F0C73933302B86FC2` |
| 9 | `physics-and-monographs` | `vol1_g5_unified_thermo_bridge.lean` | 2020 | 89829 | 111 | 16 | `EB69C62314227C3EC82FC89519062B8D5294BE526209D47DF05DA7A6EB6CF004` |
| 10 | `additive-entropy-and-grassmann` | `G3_Metabelian_M1_InitOnly.lean` | 162 | 7350 | 10 | 6 | `285450E82B1DB9E68DF59D5332C21534D48CD6BEFD4BCDDE842EA82AB32650AF` |
| 11 | `additive-entropy-and-grassmann` | `G3_U1Tight_M4_InitOnly.lean` | 112 | 5513 | 13 | 11 | `AD636644B8456C4DF3EF1593A3BC1D0F4FFEA9CEC47E37693F41DC117D8FD1DD` |
| 12 | `additive-entropy-and-grassmann` | `G5_Graph_AMGM_InitOnly.lean` | 449 | 19674 | 22 | 1 | `38CA302EFDEBB21CA5FE193A05EC2AFE5ADF5692B1496595E33D47564CF3BEB4` |
| 13 | `additive-entropy-and-grassmann` | `G5_Thermo_Bridge_InitOnly.lean` | 1473 | 64221 | 78 | 11 | `5A0E4F950C111B0089D356AFB636EAFD80A06C7FBF0EA3173FC91C66E519AC5D` |
| 14 | `additive-entropy-and-grassmann` | `G6_Relay_Identities_InitOnly.lean` | 142 | 6252 | 9 | 0 | `3CF882B2C6A57FE4668E25A31DC1ED5B18F35DE7F543D04938487B910F0C591C` |
| 15 | `additive-entropy-and-grassmann` | `G8_Core_InitOnly.lean` | 256 | 10759 | 20 | 6 | `1AE78444DB24D73F9BC12DA6B97EDD8F0CAC4A630D3056EC90CF20D52FEF05E8` |
| 16 | `additive-entropy-and-grassmann` | `G8_Level2_Pfaffian_InitOnly.lean` | 326 | 13834 | 15 | 4 | `8EA0E55AB62811244ADF14F5EFBB1D509009615B3903F7DC33A12FFAEDB6B6A1` |
| 17 | `additive-entropy-and-grassmann` | `G8_Level3_Pfaffian_InitOnly.lean` | 205 | 8764 | 14 | 2 | `7982D7AED114AFDD3FF69B6DAA6156F0084935D54408C3CCB150D6FEBEF3F455` |
| 18 | `additive-entropy-and-grassmann` | `G8_OddP_And_Binary_InitOnly.lean` | 195 | 9283 | 11 | 7 | `A61034CBA077D0F06C2D6CB147887F487B86FF2FC7715D2C24CE31C984434EBD` |
| 19 | `additive-entropy-and-grassmann` | `W2_G2_G3_Constants_InitOnly.lean` | 251 | 10684 | 28 | 16 | `408499EAC0C17C576E49849C1F38B7EDB975ABAF69E905310E9B23CDA07F0DA2` |
| 20 | `additive-entropy-and-grassmann` | `W2_G2_Sharp_Constants_InitOnly.lean` | 129 | 6068 | 15 | 8 | `C8F7A082547EB86088653A7C717662260213074436103BA1612C3F18F639578E` |
