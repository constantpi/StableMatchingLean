import Lake
open Lake DSL

package "StableMatching" where
  version := v!"0.2.0"

@[default_target]
lean_lib «StableMatching» where
  -- add library configuration options here

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"
