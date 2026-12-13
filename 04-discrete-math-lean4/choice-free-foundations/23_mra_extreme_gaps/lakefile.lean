-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package mra_extreme_gaps where

@[default_target]
lean_lib MraExtremeGaps where
  roots := #[`MraExtremeGaps]
