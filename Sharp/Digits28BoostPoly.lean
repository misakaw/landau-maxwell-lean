module
public import Sharp.Digits28Swap
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Boost
open Term

def H0 (x : Term) : Term :=
  x*(x*(166488660 + x*(-808188420 + x*(1715142975 + x*(-2036434452 + x*(1495919724 + x*(-754854048)))))))

def H1 (x : Term) : Term :=
  x*(19245720 + x*(-209659710 + x*(834772120 + x*(-1696824220 + x*(2017748967 + x*(-1596353382 + x*(903804057)))))))

def H2 (x : Term) : Term :=
  x*(x*(3163680 + x*(-1460160 + x*(-18978960 + x*(-5503485 + x*(127127208 + x*(-96235191)))))))

def H3 (x : Term) : Term :=
  x*(x*(1216800 + x*(-4305600 + x*(404400 + x*(22719177 + x*(-32750679 + x*(-41154204)))))))

def H (x d : Term) : Term :=
  (Term.frac (H0 x + d*(H1 x + d*(H2 x + d*H3 x))) 6591000)

def K0 (x : Term) : Term :=
  x*(257049000 + x*(-2339145900 + x*(11203909080 + x*(-27410848530 + x*(43049881056 + x*(-51803599068 + x*(36256418718)))))))

def K1 (x : Term) : Term :=
  x*(77114700 + x*(1591990140 + x*(-9700106520 + x*(26191988420 + x*(-50592812595 + x*(66010440249 + x*(-21169870176)))))))

def K2 (x : Term) : Term :=
  x*(82255680 + x*(25309440 + x*(-1005888000 + x*(-357246240 + x*(9894758523 + x*(-8119749495 + x*(-38303385588)))))))

def K3 (x : Term) : Term :=
  x*(31636800 + x*(-136281600 + x*(-34944000 + x*(1476693600 + x*(-2801662734 + x*(-4956675867 + x*(23611064529)))))))

def K (x d : Term) : Term :=
  (Term.frac (K0 x + d*(K1 x + d*(K2 x + d*K3 x))) 85683000)

def ratio (x : Term) : Term := 1-x
def r (x : Term) : Term := (ratio x)^6
def z (x d : Term) : Term := (1-d)*r x
def heat (x d : Term) : Term :=
  x*ratio x - ((1-d)/2)*(ratio x)^2*(1-3*(ratio x)^4+2*(ratio x)^5) +
    ((x*ratio x-((1-d)*((ratio x)^2-(ratio x)^7))/5)/5)
def dnom (x : Term) : Term := (2+r x)*(10+3*r x)
def fh (x d : Term) : Term :=
  ((Term.val 73)/25)*(ratio x)^2*(1-z x d)+30*ratio x*x*z x d-2*ratio x*heat x d
def fc (x d : Term) : Term :=
  let L := ratio x-6*x
  let V := (1+5*x+(ratio x / 5))*(1-z x d)
  dnom x * (((2+z x d)/2)*L^2+2*L*V+
    ((ratio x)^2/2)*(1+2*z x d)-30*ratio x*x*z x d-4*ratio x*heat x d) +
    (V^2*(4*(10+3*r x)+20*d*r x))/2

def hot : Term :=
  ratio X * (H X Y).dx + 4*H X Y - K X Y - fh X Y
def cold : Term :=
  (ratio X * (K X Y).dx - 2*H X Y + 3*K X Y) * dnom X - fc X Y

end D3.Boost

end
end Landau.Sharp.Digits
