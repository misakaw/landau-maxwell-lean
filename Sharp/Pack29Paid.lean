module
public import Sharp.Pack29Perspective
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial.Box
open Set
variable {p : Box} {a : ℝ}

def high (p : Box) (a : ℝ) := p.U*p.r a/(2*p.u^2*p.y^3)
def low (p : Box) (a : ℝ) := p.U*p.l a/(2*p.u^2*p.y^2)
def hot (p : Box) := p.F/(p.L^2*p.K^2*p.D)
def cold (p : Box) (a : ℝ) := p.G a/(p.L^2*p.D^2*p.M*(p.l a)^2*p.K)
def pay (p : Box) := 2*p.u*(2*(1/p.j)/p.P^2+p.rhs)

theorem paid (hp : p.Good) (ha : a ∈ Icc 0 p.H) :
    p.high a*p.hot+(1/p.j)*p.low a*p.cold a ≤ p.pay := by
  have h := interpolated hp ha
  have hu := hp.u_pos
  have hj := hp.j.1
  have hy := hp.y.1
  have hP := hp.P_pos
  have hk := hp.K_pos
  have hd := hp.D_pos
  have hm := hp.M_pos
  have hl := hp.l_pos ha.1
  have hL := hp.L_pos
  unfold gap at h
  unfold pay high hot low cold
  field_simp
  linarith only [h]

#print axioms paid
end Axial.Box

end
end Landau.Sharp.Digits.Vector
