import Lake
open Lake DSL

package «quantum-wasserstein-qec-geometry» where
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib QuantumWassersteinQEC where
  srcDir := "."

lean_lib AuditAxioms where
  srcDir := "."
