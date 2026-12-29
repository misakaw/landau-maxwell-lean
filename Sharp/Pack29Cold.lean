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

theorem reflect (hp : p.Good) :
    p.c/2+p.top-p.side = (2*p.U*p.K*p.D-p.h)/(p.L*p.K*p.D) := by
  rw [show p.c/2+p.top-p.side=p.c-p.Y by rw [← y_eq hp];ring]
  have hl := hp.L_pos
  have hd := hp.D_pos
  have hk := hp.K_pos
  have hu := hp.u_pos
  unfold c Y
  field_simp
  unfold L
  ring

theorem residual_eq (hp : p.Good) :
    p.c/2-2*p.X-p.side = (p.U*(1-2*p.s)*p.D-p.C)/(p.L*p.D) := by
  have hl := hp.L_pos
  have hd := hp.D_pos
  have hu := hp.u_pos
  unfold c X side
  field_simp
  unfold L
  ring

theorem cold_eq (hp : p.Good) (ha : 0 ≤ a) :
    2*p.M*(p.incidence a-p.side)^2+2*p.j*(p.s^2*p.K)*(p.c/2+p.top-p.side)^2+
      2*(p.n*p.u^2)*(p.c/2-2*p.X-p.side)^2 = p.cold a := by
  rw [reflect hp,residual_eq hp]
  have hl := hp.L_pos
  have hd := hp.D_pos
  have hk := hp.K_pos
  have hm := hp.M_pos
  have h := hp.l_pos ha
  unfold cold G side incidence
  field_simp

#print axioms cold_eq
end Axial.Box

end
end Landau.Sharp.Digits.Vector
