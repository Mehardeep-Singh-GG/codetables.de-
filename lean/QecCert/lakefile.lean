import Lake
open Lake DSL

package QecCert where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLeanArgs := #["-j1"]

@[default_target]
lean_lib QecCert where
