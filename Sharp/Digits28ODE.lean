module
public import Sharp.Digits28Calc
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3
open Term

def H0 (x : Term) : Term :=
  x*(x*(474552000 + x*(-2333214000 + x*(5012455500 + x*(-6046385670 + x*(4558348782 + x*(-2427214842 + x*(751097178 + x*(254043504)))))))))

def H1 (x : Term) : Term :=
  x*(49432500 + x*(-583303500 + x*(2392533000 + x*(-4960995000 + x*(6041323782 + x*(-4891939065 + x*(2693932839 + x*(142998336 + x*(-1613002248)))))))))

def H2 (x : Term) : Term :=
  x*(x*(6591000 + x*(1352000 + x*(-43680000 + x*(-56531007 + x*(340016508 + x*(86269599 + x*(-1671846696 + x*(1943132256)))))))))

def H3 (x : Term) : Term :=
  x*(x*(2535000 + x*(-7280000 + x*(-8550000 + x*(60960159 + x*(-28809261 + x*(-325226304 + x*(817356501 + x*(-660517065)))))))))

def H (x d : Term) : Term :=
  (Term.frac (H0 x + d*(H1 x + d*(H2 x + d*H3 x))) 19773000)

def K0 (x : Term) : Term :=
  x*(771147000 + x*(-7325896500 + x*(34958664000 + x*(-87139611000 + x*(140814012690 + x*(-166820174118 + x*(99368460126 + x*(75990881772 + x*(-135719558559)))))))))

def K1 (x : Term) : Term :=
  x*(128524500 + x*(5140980000 + x*(-30997473000 + x*(86797639500 + x*(-166718125665 + x*(198401985405 + x*(-2124252936 + x*(-345921378309 + x*(323191306386)))))))))

def K2 (x : Term) : Term :=
  x*(171366000 + x*(224094000 + x*(-2253784000 + x*(-3674554000 + x*(27219175659 + x*(152430057 + x*(-189544076865 + x*(368383091076 + x*(-209535548742)))))))))

def K3 (x : Term) : Term :=
  x*(65910000 + x*(-218010000 + x*(-539240000 + x*(3961810000 + x*(-3043203111 + x*(-28726510995 + x*(96395945490 + x*(-114100195365 + x*(34190344539)))))))))

def K (x d : Term) : Term :=
  (Term.frac (K0 x + d*(K1 x + d*(K2 x + d*K3 x))) 257049000)

def ratio (x : Term) : Term := 1-x
def r (x : Term) : Term := (ratio x)^6
def z (x d : Term) : Term := (1-d)*r x
def heat (x d : Term) : Term :=
  x*ratio x - ((1-d)/2)*(ratio x)^2*(1-3*(ratio x)^4+2*(ratio x)^5)
def dnom (x : Term) : Term := (2+r x)*(10+3*r x)
def fh (x d : Term) : Term :=
  ((Term.val 5)/2)*(ratio x)^2*(1-z x d)+30*ratio x*x*z x d-2*ratio x*heat x d
def fc (x d : Term) : Term :=
  let L := ratio x-6*x
  let V := (1+5*x)*(1-z x d)
  dnom x * (((2+z x d)/2)*L^2+2*L*V+
    ((ratio x)^2/2)*(1+2*z x d)-30*ratio x*x*z x d-4*ratio x*heat x d) +
    (V^2*(4*(10+3*r x)+20*d*r x))/2

def hot : Term :=
  ratio X * (H X Y).dx + 4*H X Y - K X Y - fh X Y
def cold : Term :=
  (ratio X * (K X Y).dx - 2*H X Y + 3*K X Y) * dnom X - fc X Y

end D3

end
end Landau.Sharp.Digits
