import Lake
open Lake DSL

package formalgen

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.12.0"

@[default_target]
lean_lib Dyn
lean_lib Prelude
@[default_target]
lean_lib Static
