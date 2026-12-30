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

theorem below1 : sufficient false 1 ⟨201,1,9,12⟩ = true := by
  decide +kernel

theorem above1 : sufficient true 1 ⟨201,1,9,12⟩ = true := by
  decide +kernel

#print axioms below1
#print axioms above1

end Facet
end
end Landau.Sharp
