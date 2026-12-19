import Lake
open Lake DSL

package «vinroot-classical» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «VinrootClassical» where
  roots := #[`VinrootClassical]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
