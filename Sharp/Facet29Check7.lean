module
public import Sharp.Facet29Clear
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

set_option maxHeartbeats 175000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 5500000

theorem below7 : sufficient false 7 ⟨379,1,19,21⟩ = true := by
  decide +kernel

theorem above7 : sufficient true 7 ⟨379,1,19,21⟩ = true := by
  decide +kernel

#print axioms below7
#print axioms above7

end Facet
end
end Landau.Sharp
