module
public import Sharp.Pack29WingShift
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreWing
open Expr

def d0 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((((-6570794902)*y+(1048714114)*j+(-5506343902)*w+1214035255)*y+((-407198316)*j+(574078319)*w-92458575)*j+((-505852143)*w+564292425)*w-240372473)*y+(((-363819163)*w+66865147)*j+((-111291270)*w+122171568)*w+16460938)*j+((140381593)*w-92461328)*w+77538566)*y+((((23805866)*w+34257921)*w-1072222)*j+((36959017)*w-119187)*w-3430698)*j+((11448646)*w+4075952)*w-23605579)*y+((((-2400000)*w-3000000)*w-600000)*j+((-4800000)*w-9800000)*w-1800000)*j+((-2400000)*w-6800000)*w+2400000)*y+((2400000)*w+600000)*j+(2400000)*w+600000)/1800000

def d1 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((372444731)*y+(-458043342)*j+(110320501)*w-265216116)*y+((-6599562)*j+(-477744640)*w+213412924)*j+((-73653996)*w-193524358)*w+136934853)*y+(((73304907)*w+14131602)*j+((33578415)*w+159040871)*w-58072700)*j+((19055903)*w+88949665)*w-42573244)*y+(((-9600000)*w-2400000)*j+(-21600000)*w+8000000)*j+(-12000000)*w+10400000)*y)/1800000

def d2 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((-250566882)*y+(107296009)*j+(-124029417)*w+58306404)*y+((46141260)*j+(222129411)*w-89541383)*j+((29326909)*w+231755776)*w-54685760)*y+(((18489651)*w-13819767)*j+((3768662)*w-51417040)*w+15414773)*j+((-16169111)*w-120091)*w+9067562)*y)*y)/1800000

def d3 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((68328075)*y+(47490555)*j+(-106146111)*w-2184814)*y+((466326)*j+(14942556)*w-1420704)*j+((20874531)*w-45409533)*w+1715233)*y)*y)/1800000

def d4 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((853332)*y+(-11932975)*j+(52229312)*w+21269483)*y+((-23637)*j+(-3727322)*w-1017841)*j+((-9385742)*w+38823525)*w-667533)*y)*y)/1800000

def d5 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((-1949121)*y+(821105)*j+(-12650923)*w+894)*y)*y)/1800000

def price (x : Expr) : Expr :=
  (((((d5)*x+d4)*x+d3)*x+d2)*x+d1)*x+d0

def average : Expr :=
  d0/1+d1/2+d2/3+d3/4+d4/5+d5/6

def margin (x y j w g a : Expr) : Expr :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let p := 2-s
  let A := n*w
  let D := y*A
  let B0 := (n+4*A)/3+2*y*U
  let K := 2*n-s*(2*n*(1+2*j)/3+s*g)
  let Z₀ := s*(p-s*K)
  let R := u^2-j*Z₀
  let m := (1-D)*R
  let h := 1-m
  let M := 1+j*R
  let N := 1+(j-D)*R
  let J := (y-s)*(u-j*(y-s)*(a)/4)
  let e := J*(1-B0)
  let r := u^2-e
  let l := u^2*B0+j*e
  let P := r+(u^2-n*J)*(2*B0-1)^2/8
  let L := 2*u-U
  let B := U*(1-2*n*s)
  let C := B-L
  let b := 2*u*y-s*U
  let v := 2*u*U*s*(2*y-s)+(4*D+n*s)*U/3-b
  let E := s*v*(2*r-l)
  let H := U-B*m+2*s*u^2*U*(4*y-3*s)+(4*D+n*s*(1+u))*U/3+s*b
  let F := j*(1-j)*N*(C*R*l+E)^2+M*(C*(j-D)*R*l+j*E)^2
  let hr := (-8*s*(D*u^2+n*(1-D)*Z₀)*U^2+4*s*n*m*U^2+
        4*s^2*D*u^2*U^2-2*s*b*U+U^2*h+4*s*v^2)
  let cr := (-4*s*(1-D)*((3+j)*u^2-n*(1+n)*Z₀)*U^2+
        4*s^2*(1-D)*u^2*U^2+2*s*v*U+U^2*(1-D*u^2-(1-D)*Z₀))
  let base := L^2+u^2*U^2*(1-8*s+4*s^2)-2*s*b*U
  let tax := U^2*(1-j)*D*P*s*(2+s+s^2)*(2+y*w)
  let small := (l*(2*L*B-L^2)*m+2*L*E+r*hr+l*cr+e*base+tax)
  let num := (M*N*l*(r*H^2+h*small)+h*F)
  let den := 2*u^6*h*M*N*l
  den*(price x)-U^2*num

def budget (x y j w : Expr) : Expr :=
  let n := 1+j
  let p := 2-y
  let U := 1-y
  let L := n*w
  let D := y*L
  let B := (n+4*L)/3+2*y*U
  let K := 2*n-y*(2*n*(1+2*j)/3+y*x)
  let R := p-y*K
  let h := K+L*R
  let Y₀ := 2*U^2-y
  let a := 2*U^2*L+2*n*(1-D)*R-B
  let c := (1-D)*Y₀*(4*(U^2-n*y*R)*p-Y₀*R)
  2*p^2*h*(4*y*B*U^2-(average))+U*(y*p^2*a^2+B*h*c)

end CoreWing

end
end Landau.Sharp.Digits.Vector
