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

theorem below10 : sufficient false 10 ⟨356,1,19,20⟩ = true := by
  decide +kernel

theorem above10 : sufficient true 10 ⟨356,1,19,20⟩ = true := by
  decide +kernel

#print axioms below10
#print axioms above10

end Facet
end
end Landau.Sharp
