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

theorem below5 : sufficient false 5 ⟨364,1,19,20⟩ = true := by
  decide +kernel

theorem above5 : sufficient true 5 ⟨364,1,19,20⟩ = true := by
  decide +kernel

#print axioms below5
#print axioms above5

end Facet
end
end Landau.Sharp
