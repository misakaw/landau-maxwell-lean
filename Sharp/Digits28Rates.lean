module
public import Sharp.Digits28ODE
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3
open Term

def times : Segment := ⟨0,13,50⟩
def widths : Segment := ⟨0,1,5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_hot : verify ⟨2^192,14⟩ times widths hot = true := by
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_cold : verify ⟨2^220,26⟩ times widths cold = true := by
  rfl

#print axioms check_hot
#print axioms check_cold

end D3

end
end Landau.Sharp.Digits
