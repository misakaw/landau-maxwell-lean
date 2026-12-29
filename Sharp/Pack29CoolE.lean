module
public import Sharp.Pack29Cool
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreCool
open Expr

set_option maxHeartbeats 52000000 in
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 330000 in
theorem last :
    verify ⟨127,3,15,7⟩ ⟨10,13,60⟩ ⟨2,3,6⟩ ⟨0,1,3⟩ ⟨0,1,4⟩
      (budget X Y Z W) = true := by
  rfl

#print axioms last
end CoreCool

end
end Landau.Sharp.Digits.Vector
