-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package large_cage_moore_cat0_poincare where

@[default_target]
lean_lib DiscreteMath where
  roots := #[`DiscreteMath]
