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

theorem below11 : sufficient false 11 ⟨72,1,4,4⟩ = true := by
  decide +kernel

theorem above11 : sufficient true 11 ⟨72,1,4,4⟩ = true := by
  decide +kernel

#print axioms below11
#print axioms above11

end Facet
end
end Landau.Sharp
