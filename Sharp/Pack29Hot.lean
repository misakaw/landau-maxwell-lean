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

def up (p : Box) := p.c/2+p.side+p.da/(2*(p.s*p.D))

theorem rise (hp : p.Good) :
    p.up-p.top = p.Y+p.y*p.u*(4-3*p.x)/p.D := by
  have hs := hp.s_pos
  have hd := hp.D_pos
  rw [up,← y_eq hp,add_sub_right_comm]
  congr 1
  unfold da
  field_simp
  unfold s
  ring

theorem hot_le (hp : p.Good) {I : ℝ} (hi : I ≤ 1/p.s) :
    2*(p.s*p.D)*((p.up-p.top)^2+(p.c/2+p.side-p.top)^2)+
      8*(p.aH-p.aC)*(p.c/2+p.side-p.top)+8*(p.aH-p.aC)^2*I ≤ p.hot := by
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*(p.aH-p.aC)^2)))
  rw [rise hp,y_eq hp,heat_eq hp]
  have hs := hp.s_pos
  have hd := hp.D_pos
  have hl := hp.L_pos
  have hk := hp.K_pos
  apply le_of_eq
  unfold hot F Y
  field_simp

#print axioms hot_le
end Axial.Box

end
end Landau.Sharp.Digits.Vector
