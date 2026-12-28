module
public import Sharp.Digits28Swap
@[expose] public section
namespace Landau.Sharp.Digits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D3.Pivot
open Term

def H0 (x : Term) : Term :=
  x*(x*(474552000 + x*(-2333214000 + x*(5012455500 + x*(-6046385670 + x*(4557360132 + x*(-2382349905)))))))

def H1 (x : Term) : Term :=
  x*(49432500 + x*(2975836500 + x*(-10657647000 + x*(13724490000 + x*(-1788784218 + x*(-16146789984 + x*(13329275895)))))))

def H2 (x : Term) : Term :=
  x*(1186380000 + x*(20175051000 + x*(-82056598000 + x*(171361612500 + x*(-241190678313 + x*(178908417441 + x*(8748306801)))))))

def H3 (x : Term) : Term :=
  x*(8897850000 + x*(-48540180000 + x*(141648520000 + x*(-264226140000 + x*(274056844815 + x*(-45519858306 + x*(-181385717292)))))))

def H4 (x : Term) : Term :=
  x*(x*(6084000000 + x*(-23251800000 + x*(13807800000 + x*(98610442398 + x*(-274882288473 + x*(238854340179)))))))

def H5 (x : Term) : Term :=
  x*(x*(2281500000 + x*(-15678000000 + x*(54432000000 + x*(-118732633578 + x*(157104097605 + x*(-83978007165)))))))

def H (x d : Term) : Term :=
  (Term.frac (H0 x + d*(H1 x + d*(H2 x + d*(H3 x + d*(H4 x + d*H5 x))))) 19773000)

def K0 (x : Term) : Term :=
  x*(771147000 + x*(-7325896500 + x*(34958664000 + x*(-87139611000 + x*(140814012690 + x*(-166857189174 + x*(102598794909)))))))

def K1 (x : Term) : Term :=
  x*(128524500 + x*(51409800000 + x*(-246918633000 + x*(873367579500 + x*(-1978916660253 + x*(1937703222936 + x*(489291486255)))))))

def K2 (x : Term) : Term :=
  x*(15594306000 + x*(-61467666000 + x*(2399770256000 + x*(-8875872889000 + x*(11645975352609 + x*(-807725329749 + x*(-9622657847439)))))))

def K3 (x : Term) : Term :=
  x*(10347870000 + x*(1023430200000 + x*(-5420693720000 + x*(9716652850000 + x*(-636454866294 + x*(-18477933691581 + x*(5825933586369)))))))

def K4 (x : Term) : Term :=
  x*(158184000000 + x*(-748636200000 + x*(415732200000 + x*(6409669200000 + x*(-22716230348448 + x*(28204139101788 + x*(8326879236468)))))))

def K5 (x : Term) : Term :=
  x*(59319000000 + x*(-552123000000 + x*(2626650000000 + x*(-7717617000000 + x*(13794405803451 + x*(-11389964316471 + x*(-5480141246658)))))))

def K (x d : Term) : Term :=
  (Term.frac (K0 x + d*(K1 x + d*(K2 x + d*(K3 x + d*(K4 x + d*K5 x))))) 257049000)

def ratio (x : Term) : Term := 1-x
def r (x : Term) : Term := (ratio x)^6
def z (x d : Term) : Term := (1-d)*r x
def heat (x d : Term) : Term :=
  x*ratio x - ((1-d)/2)*(ratio x)^2*(1-3*(ratio x)^4+2*(ratio x)^5) +
    30*d*(x*ratio x-((1-d)*((ratio x)^2-(ratio x)^7))/5)
def dnom (x : Term) : Term := (2+r x)*(10+3*r x)
def fh (x d : Term) : Term :=
  ((Term.val 5)/2+60*d+450*d^2)*(ratio x)^2*(1-z x d)+30*ratio x*x*z x d-2*ratio x*heat x d
def fc (x d : Term) : Term :=
  let L := ratio x-6*x
  let V := (1+5*x+30*d*ratio x)*(1-z x d)
  dnom x * (((2+z x d)/2)*L^2+2*L*V+
    ((ratio x)^2/2)*(1+2*z x d)-30*ratio x*x*z x d-4*ratio x*heat x d) +
    (V^2*(4*(10+3*r x)+20*d*r x))/2

def hot : Term :=
  ratio X * (H X Y).dx + 4*H X Y - K X Y - fh X Y
def cold : Term :=
  (ratio X * (K X Y).dx - 2*H X Y + 3*K X Y) * dnom X - fc X Y

end D3.Pivot

end
end Landau.Sharp.Digits
