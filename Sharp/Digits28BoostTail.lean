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
theorem check_Tail :
    verify ⟨2^728,56⟩ ⟨0,1,39⟩ ⟨0,9,10⟩ (margin X (X*(Y+((Term.val 43)/100)-11*X))) = true := by
  rfl

#print axioms check_Tail

end D3.Boost

end
end Landau.Sharp.Digits
