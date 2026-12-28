module
public import Sharp.Digits28BoostPoly
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Boost
open Term

def times : Segment := ⟨0,1,16⟩
def widths : Segment := ⟨0,1,5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_hot : verify ⟨2^234,14⟩ times widths hot = true := by
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check_cold : verify ⟨2^242,26⟩ times widths cold = true := by
  rfl

#print axioms check_hot
#print axioms check_cold

end D3.Boost

end
end Landau.Sharp.Digits
