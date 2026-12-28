module
public import Sharp.Digits28Margin
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3
open Term

namespace Slide

def shift (x r : Term) := (1-6*x-r)/2
def extra (x r : Term) := ((Term.frac 13 2)-40*x-3*r)*x^2
def limit (x r : Term) := (Term.frac 1 12+4*x)*r
def win (x r : Term) := 2*heat x (x*r)
def cold (x r : Term) := win x r+extra x r

def hx (x d k : Term) := ah x d+2*k*d*b₀ x
def cx (x d k : Term) := ac x d+k*(d*b₁ x-bc x d)
def hfee (x d k : Term) := 2*k^2*d*b₀ x+2*k*x*d*(b₁ x-4*b₀ x)
def cfee (x d k : Term) := 2*k^2*d*b₁ x+2*k*x*d*(2*b₀ x-3*b₁ x)
def hotResid (x d k W : Term) :=
  (ph x d+hfee x d k-4*x^2*bh x d)*vh x d-(hx x d k-W)^2
def coldResid (x d k U : Term) :=
  (pc x d+cfee x d k-2*(k-2*x)^2*bc x d)*vc x d-2*(cx x d k-U)^2

def balance (x r : Term) :=
  let d := x*r
  let k := shift x r
  let W := win x r
  let U := cold x r
  (8*(ratio x)^2*lo x d*hi x-(1+ratio x)*
    (2*k*limit x r*lo x d*hi x+extra x r*ic x d))*vh x d*vc x d*W*U -
  (1+ratio x)*lo x d*hi x*(hotResid x d k W*vc x d*U+coldResid x d k U*vh x d*W)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem check_scaled :
    verify ⟨2^710,56⟩ ⟨0,1,16⟩ ⟨0,9,10⟩ (balance X Y) = true := by
  rfl

#print axioms check_scaled

theorem valid {x r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/16) (hr : 0 ≤ r) (hv : r ≤ 9/10) :
    0 ≤ (balance X Y).eval x r :=
  nonneg (by decide) (by decide) check_scaled
    (by norm_num [Segment.lo,Segment.hi]) (by norm_num [Segment.lo,Segment.hi])
    (by norm_num [Segment.lo,Segment.hi];exact ⟨hx,hu⟩)
    (by norm_num [Segment.lo,Segment.hi];exact ⟨hr,hv⟩)

#print axioms valid

end Slide

end D3

end
end Landau.Sharp.Digits
