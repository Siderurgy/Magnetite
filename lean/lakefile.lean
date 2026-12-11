import Lake
open Lake DSL

require aeneas from "../.tools/aeneas/backends/lean"

package «magnetite» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.dupNamespace, false⟩
  ]

@[default_target]
lean_lib «Magnetite» where
