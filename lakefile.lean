import Lake
open Lake DSL

package «Teorema390BloqueC5101» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema390BloqueC5101» where
  roots := #[`Teorema390BloqueC5101, `Teorema390BloqueC5101Verificado]
