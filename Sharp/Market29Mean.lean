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
set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 350000

theorem hot_check : audit (grid false) 1 meanParts (Quota.frac 51 100) = true := by
  decide +kernel

theorem cold_check : audit (grid true) 1 meanParts (Quota.frac 111 100) = true := by
  decide +kernel

#print axioms cold_check
#print axioms hot_check

end Market
end
end Landau.Sharp
