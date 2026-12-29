module
public import Sharp.Pack29Angles
@[expose] public section
namespace Landau.Sharp.Digits.Vector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Axial.Box
open Set
variable {p : Box} {a : ℝ}

theorem thermal (p : Box) :
    p.R = 1-2*(1+p.j)*p.s+(1+p.j)*(1+2*p.j)*p.s^2-
      2*p.j*(1+p.j)*(1+2*p.j)*p.s^3/3-p.j*p.w*p.s^4 := by
  unfold R D K B n P
  ring

theorem split (p : Box) : p.u^2-p.R = p.j*p.s*(p.P-p.s*p.K) := by
  unfold u R D P
  ring

theorem variance (hp : p.Good) :
    1+(1/p.j)*p.R-(1+1/p.j)*p.u^2 = p.s^2*p.K := by
  have hj := hp.j.1
  field_simp
  unfold R D P u
  ring

theorem primary (hp : p.Good) (b : ℝ) :
    (p.X*(2*(1+1/p.j)*(p.u^2-p.R))+b)/(p.s^2*p.K) =
      p.axial+b/(p.s^2*p.K) := by
  rw [split]
  have hj := hp.j.1
  have hu := hp.u_pos
  have hs := hp.s_pos
  have hk := hp.K_pos
  unfold axial X n
  field_simp
  ring

theorem secondary (hp : p.Good) (b : ℝ) :
    (p.X*(2*p.n*p.R)+b)/(p.s*p.D) = p.trans+b/(p.s*p.D) := by
  have hu := hp.u_pos
  have hs := hp.s_pos
  have hd := hp.D_pos
  unfold trans X
  field_simp

#print axioms thermal
#print axioms primary
#print axioms secondary
end Axial.Box

end
end Landau.Sharp.Digits.Vector
