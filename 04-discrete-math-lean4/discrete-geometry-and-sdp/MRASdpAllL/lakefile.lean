-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package mra_sdp_all_L_nontightness where

@[default_target]
lean_lib MRASdpAllL where
  roots := #[`MRASdpAllL]
