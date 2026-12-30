module
public import Sharp.Market29Charge
public import Sharp.Crate29Catalog
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Market

open Quarry (Index Param Part bill meanParts covParts)
open Crate (Poly Quota Record config)
open Splice (ID)
variable {x y a b : ℝ} {z p : Param}

open Crate.Catalog (grid)
set_option maxHeartbeats 380000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 350000

theorem cov_check : audit (grid false) 0 covParts (Quota.frac 257 100) = true := by
  decide +kernel

#print axioms cov_check

end Market
end
end Landau.Sharp
