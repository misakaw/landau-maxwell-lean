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
theorem check_Tail :
    verify ⟨2^620,59⟩ ⟨0,1,16⟩ ⟨0,1,5⟩ (margin X (Y+(((Term.val 9)*X)/10)-11*X^2)) = true := by
  rfl

#print axioms check_Tail

end D3

end
end Landau.Sharp.Digits
