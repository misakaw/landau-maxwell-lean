module
public import Sharp.Pack29Axial
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial
open Expr

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 10000 in
set_option exponentiation.threshold 160000 in
theorem lower :
    verify ⟨215,27,32,23⟩ ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨0,1,3⟩ ⟨2,5,20⟩
      (margin X Y Z W 0) = true := by
  rfl

#print axioms lower
end Axial

end
end Landau.Sharp.Digits.Vector
