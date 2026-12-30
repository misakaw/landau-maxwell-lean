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

theorem below8 : sufficient false 8 ⟨353,1,19,19⟩ = true := by
  decide +kernel

theorem above8 : sufficient true 8 ⟨353,1,19,19⟩ = true := by
  decide +kernel

#print axioms below8
#print axioms above8

end Facet
end
end Landau.Sharp
