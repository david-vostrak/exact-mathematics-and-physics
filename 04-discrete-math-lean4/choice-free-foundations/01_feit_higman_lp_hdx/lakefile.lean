-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package theory1_feit_higman_lp_hdx where

@[default_target]
lean_lib Theory1 where
  roots := #[`Theory1]
