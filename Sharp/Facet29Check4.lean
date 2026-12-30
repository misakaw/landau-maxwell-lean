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

theorem below4 : sufficient false 4 ⟨354,1,19,19⟩ = true := by
  decide +kernel

theorem above4 : sufficient true 4 ⟨354,1,19,19⟩ = true := by
  decide +kernel

#print axioms below4
#print axioms above4

end Facet
end
end Landau.Sharp
