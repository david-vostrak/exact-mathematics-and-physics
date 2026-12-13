-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package energy_lp_certificates where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib EnergyLPCertificates where
  roots := #[`EnergyLPCertificates]
