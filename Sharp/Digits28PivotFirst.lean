module
public import Sharp.Digits28PivotMargin
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem check_First :
    verify ⟨2^828,55⟩ ⟨0,1,39⟩ ⟨0,1,4⟩ (Bar.balance X Y) = true := by
  rfl

#print axioms check_First

end D3.Pivot

end
end Landau.Sharp.Digits
