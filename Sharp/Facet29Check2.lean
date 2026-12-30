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

theorem below2 : sufficient false 2 ⟨190,1,9,11⟩ = true := by
  decide +kernel

theorem above2 : sufficient true 2 ⟨190,1,9,11⟩ = true := by
  decide +kernel

#print axioms below2
#print axioms above2

end Facet
end
end Landau.Sharp
