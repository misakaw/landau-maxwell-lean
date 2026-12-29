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

def budget (y j w : Expr) : Expr :=
  let n := 1+j
  let u := 1-y
  let P := 2-y
  let B := 2*n*(1+2*j)/3+y*w
  let K := 2*n-y*B
  let D := P+j*(P-y*K)
  let g := (104+70*j+130*y)/100
  2*(n+j*K-B)*D*P+2*(n*P*(P-y*K)-u^2*K)*K-g*(u*K*D*P)

theorem terminal :
    verify ⟨63,1,9,7⟩ ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨0,1,3⟩ ⟨2,5,20⟩
      (budget Y Z W) = true := by
  rfl

#print axioms terminal
end Axial

end
end Landau.Sharp.Digits.Vector
