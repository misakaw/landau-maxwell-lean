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

theorem ratio (hp : p.Good) (ha : 0 ≤ a) :
    p.high a*(1/p.low a) = p.r a/(p.y*p.l a) := by
  have hu := hp.u_pos
  have hU := hp.U_pos
  have hy := hp.y.1
  have hl := hp.l_pos ha
  unfold high low
  field_simp

theorem identity (hp : p.Good) (ha : 0 ≤ a) :
    2*p.M*p.incidence a = p.c*p.M+p.X*(-2*(2*p.n*p.R)*p.j)+
      (p.db+2*p.aC+2*p.j*(p.aC-p.aH)+4*p.j*(p.aH-p.aC)*p.high a*(1/p.low a)) := by
  rw [← neg_sub p.aH p.aC,heat_eq hp,mul_assoc (4*p.j*_) (p.high a),ratio hp ha]
  have hu := hp.u_pos
  have hU := hp.U_pos
  have hy := hp.y.1
  have hl := hp.l_pos ha
  have hm := hp.M_pos
  unfold incidence V W db X c L
  field_simp
  ring

#print axioms identity
end Axial.Box

end
end Landau.Sharp.Digits.Vector
