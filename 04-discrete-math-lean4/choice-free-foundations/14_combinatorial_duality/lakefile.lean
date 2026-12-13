-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package combinatorial_duality where

@[default_target]
lean_lib CombinatorialDuality where
  roots := #[`CombinatorialDuality]
  moreLeanArgs := #["--memory=8192"]
