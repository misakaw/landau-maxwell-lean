module
public import Sharp.Digits28BoostMargin
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Boost
open Term

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem check_First :
    verify ⟨2^795,49⟩ ⟨16,39,624⟩ ⟨0,1,10⟩ (margin X (X*Y)) = true := by
  rfl

#print axioms check_First

end D3.Boost

end
end Landau.Sharp.Digits
