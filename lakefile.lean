import Lake
open Lake DSL

package vdw_w319_modular_sat_kernels where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib VdW319Kernels where
  srcDir := "lean"

@[default_target]
lean_lib VdW319Certs where
  srcDir := "lean"
