-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package hdx_local_to_global_cat0 where

@[default_target]
lean_lib HdxLocalToGlobalCat0 where
  roots := #[`HdxLocalToGlobalCat0]
