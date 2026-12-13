-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 David Vostřák
import Lake
open Lake DSL

package «lean4_zykov_master» where
  version := v!"1.0.0"

@[default_target]
lean_lib «ZykovMaster» where
  roots := #[`ZykovMaster]
