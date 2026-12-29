module
public import Sharp.Pack29Mix
public import Sharp.Pack29Positive
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial.Box
open Set
variable {p : Box} {a : ℝ}

def lead (p : Box) := 4*p.u^3*p.y^3*(2+p.j*p.rhs*p.P^2)*p.L^2*p.K^2*p.D^2*p.M
def front (p : Box) := p.P^2*p.U*p.j*p.F*p.D*p.M
def back (p : Box) := p.P^2*p.U*p.y*p.K*
  (2*p.j*p.s^2*(2*p.U*p.K*p.D-p.h)^2*p.M+
    2*p.n*p.u^2*(p.U*(1-2*p.s)*p.D-p.C)^2*p.K*p.M)
def slope (p : Box) := p.P^2*p.U*p.y*2*p.K^2
def shift (p : Box) := p.D*p.W-p.M*p.C
def tilt (p : Box) := p.D*2*p.j*p.s*p.v

theorem gap_eq (p : Box) (a : ℝ) :
    p.gap a = quad p.slope (2*p.U*p.u) p.j
      (p.lead-p.front*p.u-p.back*(2*p.U*p.u)) (p.front*p.y-p.back*p.j)
      (p.shift*(2*p.U*p.u)+p.tilt*p.u) (p.shift*p.j-p.tilt*p.y) a := by
  calc
    _ = p.l a*(p.lead-p.front*p.r a-p.back*p.l a) -
          p.slope*(p.D*p.V a-p.M*p.l a*p.C)^2 := by
      unfold gap G lead front back slope
      ring
    _ = _ := by
      unfold V l r quad shift tilt
      ring

theorem interpolated (hp : p.Good) (ha : a ∈ Icc 0 p.H) : 0 ≤ p.gap a := by
  obtain ⟨h₀,h₁⟩ := p.endpoints hp
  rw [gap_eq] at h₀ h₁ ⊢
  have hu := hp.u_pos
  have hU := hp.U_pos
  have hy := hp.y.1
  exact between (by unfold slope; positivity) (by positivity) hp.j.1.le ha h₀ h₁

#print axioms interpolated
end Axial.Box

end
end Landau.Sharp.Digits.Vector
