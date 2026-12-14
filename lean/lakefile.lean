import Lake
open Lake DSL

package LpSurfaceAreaBM where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib LpSurfaceAreaBM where
  roots := #[`LpSurfaceAreaBM]