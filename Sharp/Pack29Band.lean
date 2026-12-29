module
public import Sharp.Pack29Rectangle
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CoreBand
open Expr

def d0 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((((40179992)*y+(-39222440)*j+(5218535)*w-51519984)*y+((948423)*j+(-38421917)*w+37015678)*j+((-3975343)*w+7761053)*w+35434204)*y+(((-337289)*w-103012)*j+((-128002)*w+30537473)*w-13005393)*j+((2506468)*w-3741063)*w-15585522)*y+((((-37676)*w+887307)*w-145305)*j+((-1462)*w-9499417)*w+1935551)*j+((-387131)*w-2417167)*w+3093818)*y+((((-7375)*w-182819)*w+14962)*j+((-56653)*w+1340418)*w-46616)*j+((2564)*w+968382)*w-1392)/1000000

def d1 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((-36053690)*y+(20041797)*j+(-75721106)*w+39481952)*y+((1768718)*j+(-6432979)*w-16230308)*j+((-6012409)*w+53354456)*w-19321561)*y+(((-93588)*w-713441)*j+((960632)*w+4929832)*w+3058012)*j+((3666788)*w-11297448)*w+4840154)*y+((((71686)*w-117017)*w-74399)*j+((-79149)*w-911865)*w+161018)*j+((-171120)*w+384709)*w+44792)/1000000

def d2 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((((-12571444)*y+(2286217)*j+(42135520)*w+38596890)*y+((673776)*j+(22264175)*w-123907)*j+((10403998)*w-18061296)*w-22769669)*y+(((196176)*w+751401)*j+((2146695)*w-10550752)*w-753967)*j+((-6709909)*w+7637508)*w+5416773)*y+((((-57047)*w-94245)*w+838222)*j+((118727)*w+702761)*w-296461)*j+((-268765)*w-52374)*w-315294)/1000000

def d3 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((-68158339)*y+(-2928317)*j+(-30599902)*w+43895385)*y+((-2516887)*j+(-1342272)*w+3744663)*j+((4056209)*w+4353985)*w-14062471)*y+(((128949)*w-3098438)*j+((-384800)*w-224099)*w+1163053)*j+((2288580)*w-1747278)*w+981999)/1000000

def d4 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((((44639527)*y+(610748)*j+(31560891)*w-28338047)*y+((1047184)*j+(3581047)*w-3604273)*j+((-1352170)*w-3835469)*w+19923023)*y+(((-10162)*w+5516605)*j+((143073)*w+1332370)*w-2339339)*j+((-3982351)*w+1758449)*w-1653743)/1000000

def d5 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((-426826)*y+(2078106)*j+(-6131410)*w-18189664)*y+((-4570282)*j+(-2093783)*w+2104312)*j+((3016943)*w+368039)*w+1781748)/1000000

def d6 : Expr :=
  let y := Y
  let j := Z
  let w := W
  (((2872682)*y+(-685824)*j+(2797589)*w+11229452)*y+((1432657)*j+(829543)*w-721215)*j+((-851108)*w-933958)*w-1187458)/1000000

def d7 : Expr :=
  let y := Y
  let j := Z
  let w := W
  ((-3173490)*y+(24155)*j+(303606)*w+344565)/1000000

def price (x : Expr) : Expr :=
  (((((((d7)*x+d6)*x+d5)*x+d4)*x+d3)*x+d2)*x+d1)*x+d0

def average : Expr :=
  d0/1+d1/2+d2/3+d3/4+d4/5+d5/6+d6/7+d7/8

def margin (x y j w g a : Expr) : Expr :=
  let s := x*y
  let n := 1+j
  let u := 1-s
  let U := 1-y
  let p := 2-s
  let A := n*w
  let D := y*A
  let B0 := A+2*y*U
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
  let v := 2*u*U*s*(2*y-s)+D*U-b
  let E := s*v*(2*r-l)
  let H := U-B*m+2*s*u^2*U*(4*y-3*s)+D*U+s*b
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
  let B := L+2*y*U
  let K := 2*n-y*(2*n*(1+2*j)/3+y*x)
  let R := p-y*K
  let h := K+L*R
  let Y₀ := 2*U^2-y
  let a := 2*U^2*L+2*n*(1-D)*R-B
  let c := (1-D)*Y₀*(4*(U^2-n*y*R)*p-Y₀*R)
  2*p^2*h*(4*y*B*U^2-(average))+U*(y*p^2*a^2+B*h*c)

end CoreBand

end
end Landau.Sharp.Digits.Vector
