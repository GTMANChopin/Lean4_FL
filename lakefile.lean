import Lake
open Lake DSL

package «FL» where
  -- use community defaults for reproducible builds
  moreServerArgs := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib FL where
  roots := #[`FL]
