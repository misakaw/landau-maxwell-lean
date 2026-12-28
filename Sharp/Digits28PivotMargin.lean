module
public import Sharp.Digits28PivotPoly
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

def unit (x : Term) : Term := 1-(ratio x)^2
def width (x : Term) : Term := ((ratio x)^2*(1-(ratio x)^4))/2
def ang (x : Term) : Term := 2*x*(ratio x)^5
def lo (x d : Term) : Term := unit x-width x+d*width x
def hi (x : Term) : Term := unit x+(width x / 2)
def ih (x d : Term) : Term :=
  lo x d+((width x-ang x)/2)+((ang x*(3-2*d))/2)
def ic (x d : Term) : Term := 2*lo x d+(width x-ang x)+ang x*d

def bh (x d : Term) : Term := (ratio x)^4*(3-2*d)
def bc (x d : Term) : Term := (ratio x)^4*d
def vh (x d : Term) : Term := 1+2*z x d-bh x d
def vc (x d : Term) : Term := 1-z x d-bc x d
def ah (x d : Term) : Term := 2*x*(1-z x d-vh x d)+heat x d
def ac (x d : Term) : Term := 2*x*(1+(z x d / 2)-vc x d)+heat x d

def b₀ (x : Term) : Term := ((ratio x)^2-(ratio x)^5)/3
def b₁ (x : Term) : Term := (2*(ratio x)^2+(ratio x)^5)/3
def ph (x d : Term) : Term :=
  H x d+(d/2)*(((b₀ x*unit x)/2)+((2*d*x^2)/9))
def pc (x d : Term) : Term :=
  K x d+(d/2)*(((b₁ x*unit x)/2)+((10*d*x^2)/9))
namespace Bar

def shift (x r : Term) := ((Term.val 1)/2-8*x-((2*r)/5))
def extra (x _r : Term) := ((Term.frac 11 2)-70*x)*x^2
def limit (x r : Term) := r/15+x*(Term.frac 3 20+(28*r)/5+(6*r^2)/5)+x^2*(13+7*r+2*r^2)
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

end Bar

end D3.Pivot

end
end Landau.Sharp.Digits
