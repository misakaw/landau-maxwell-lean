module
public import Sharp.Pack29Flame
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreFlame
open Expr

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem second :
    verify ⟨287,25,34,25⟩ ⟨0,1,1⟩ ⟨0,1,10⟩ ⟨0,1,3⟩ ⟨0,1,8⟩
      (margin X Y Z W ((1:Expr)/10) 3) = true := by
  rfl

#print axioms second
end CoreFlame

end
end Landau.Sharp.Digits.Vector
