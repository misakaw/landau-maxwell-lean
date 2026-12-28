module
public import Sharp.Digits28BoostPoly
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Boost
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
def wh (x d : Term) : Term := 2*heat x d
def wc (x d : Term) : Term := 2*heat x d+3*x^2

def rh (x d : Term) : Term :=
  (ph x d-4*x^2*bh x d)*vh x d-(ah x d-wh x d)^2
def rc (x d : Term) : Term :=
  (pc x d-8*x^2*bc x d)*vc x d-2*(ac x d-wc x d)^2

def margin (x d : Term) : Term :=
  (8*(ratio x)^2*lo x d*hi x-(1+ratio x)*(3*x^2*ic x d))*
    vh x d*vc x d*wh x d*wc x d -
  (1+ratio x)*lo x d*hi x*(rh x d*vc x d*wc x d+rc x d*vh x d*wh x d)

theorem plug_margin (x y : ℝ) (u v : Term) :
    (margin u v).eval x y = (margin X Y).eval (u.eval x y) (v.eval x y) :=
  eval_plug x y (margin X Y) u v

end D3.Boost

end
end Landau.Sharp.Digits
