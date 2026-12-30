import Lake
open Lake DSL

package submodularSecretary where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Compile only the core integer loops for the finite calendar check.
lean_lib CalendarArithmetic where
  precompileModules := true

lean_lib FineArithmetic where
  precompileModules := true

lean_lib SubmodularSecretary

@[default_target] lean_lib Secretary where
  roots := #[`Model, `Secretary, `MainTheorems, `Audit]
  globs := #[`Secretary.+, .one `Model, .one `MainTheorems, .one `Audit]
