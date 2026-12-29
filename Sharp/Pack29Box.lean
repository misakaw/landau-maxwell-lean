module
public import Sharp.Pack29Certificate
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial
open Set

/-- Normalized coordinates for the axial estimate. -/
structure Box where
  x : ℝ
  y : ℝ
  j : ℝ
  w : ℝ

namespace Box

variable (p : Box)
def s := p.x*p.y
def n := 1+p.j
def u := 1-p.s
def U := 1-p.y
def P := 2-p.s
def B := 2*p.n*(1+2*p.j)/3+p.s*p.w
def K := 2*p.n-p.s*p.B
def D := p.P+p.j*(p.P-p.s*p.K)
def R := 1-p.s*p.D
def M := 1+p.j*p.R
def L := 2*p.u*p.U
def A := 2*p.U*(p.n*(p.P-p.s*p.K)+p.u*p.y*(2-p.x))
def C := 2*p.U*p.n*p.R+p.y*(2*p.u-p.U*p.x)
def v := p.L*p.s*(2-p.x)-(2*p.u-p.U*p.x)
def h := p.U*p.K*p.D+p.C*p.K-p.A*p.D
def H := (1-p.x)*(1-2*p.y*p.U)
def r (a : ℝ) := p.u-p.y*a
def l (a : ℝ) := 2*p.U*p.u+p.j*a
def W := p.U*p.M-2*p.U*p.j*p.n*p.s*p.R+2*p.u*p.y-2*p.U*p.s-p.j*p.s*p.y*p.v
def V (a : ℝ) := p.W*p.l a+2*p.j*p.r a*p.s*p.v
def F := 2*p.s*((p.h+p.y*p.u*(4-3*p.x)*p.L*p.K)^2+p.h^2)
  +8*p.s*p.y*p.v*p.h*p.K+8*p.s*p.y^2*p.v^2*p.K^2*p.D
def G (a : ℝ) :=
  2*p.K*(p.D*p.V a-p.M*p.l a*p.C)^2+
    2*p.j*p.s^2*(2*p.U*p.K*p.D-p.h)^2*p.M*(p.l a)^2+
    2*p.n*p.u^2*(p.U*(1-2*p.s)*p.D-p.C)^2*p.K*p.M*(p.l a)^2
def rhs := rate p.x p.y p.j
def gap (a : ℝ) :=
  4*p.u^3*p.y^3*(2+p.j*p.rhs*p.P^2)*p.L^2*p.K^2*p.D^2*p.M*p.l a-
    p.P^2*p.U*(p.j*p.r a*p.F*p.D*p.M*p.l a+p.y*p.K*p.G a)

structure Good (q : Box) : Prop where
  x : q.x ∈ Ioc (0:ℝ) 1
  y : q.y ∈ Ioc (0:ℝ) (1/3)
  j : q.j ∈ Ioc (0:ℝ) (1/3)
  w : q.w ∈ Icc (1/10:ℝ) (1/4)
  R : 0 < q.R

theorem endpoints (hp : p.Good) : 0 ≤ p.gap 0 ∧ 0 ≤ p.gap p.H := by
  have hx := Ioc_subset_Icc_self hp.x
  have hy := Ioc_subset_Icc_self hp.y
  have hj := Ioc_subset_Icc_self hp.j
  have hf := first hx hy hj hp.w
  have hs := second hx hy hj hp.w
  simp only [value,zero_mul,one_mul] at hf hs
  exact ⟨hf,hs⟩

#print axioms endpoints
end Box
end Axial

end
end Landau.Sharp.Digits.Vector
