module
public import Sharp.Digits28PivotPoly
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

set_option exponentiation.threshold 800
def times : Segment := ⟨0,1,39⟩
def widths : Segment := ⟨0,1,200⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_hot : verify ⟨2^410,16⟩ times widths hot = true := by
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_cold : verify ⟨2^460,28⟩ times widths cold = true := by
  rfl

#print axioms check_hot
#print axioms check_cold

end D3.Pivot

end
end Landau.Sharp.Digits
