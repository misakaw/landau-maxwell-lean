module
public import Sharp.Digits28Margin
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3
open Term

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem check_First :
    verify ⟨2^675,44⟩ ⟨25,104,400⟩ ⟨0,1,50⟩ (margin X Y) = true := by
  rfl

#print axioms check_First

end D3

end
end Landau.Sharp.Digits
