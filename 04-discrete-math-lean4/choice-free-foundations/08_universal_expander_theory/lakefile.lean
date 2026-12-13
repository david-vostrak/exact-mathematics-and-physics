-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package universal_expander where

@[default_target]
lean_lib UniversalExpander where
  roots := #[`UniversalExpander]
