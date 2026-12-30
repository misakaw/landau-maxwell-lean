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

theorem below6 : sufficient false 6 ⟨353,1,19,19⟩ = true := by
  decide +kernel

theorem above6 : sufficient true 6 ⟨353,1,19,19⟩ = true := by
  decide +kernel

#print axioms below6
#print axioms above6

end Facet
end
end Landau.Sharp
