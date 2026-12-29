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

def rest (p : Box) := (1/p.j)*p.s/p.P+p.s*(1+7*p.j/10+13*p.s/10)

theorem terminal (hp : p.Good) :
    2*(p.axial+(1/p.j)*p.trans)+p.rest+p.s/25 ≤ 1+1/p.j+1 := by
  have hu := hp.u_pos
  have hj := hp.j.1
  have hs := hp.s_pos
  have hP := hp.P_pos
  have hk := hp.K_pos
  have hd := hp.D_pos
  have hz := end_le ⟨hp.s_pos.le,hp.s_le⟩ (Ioc_subset_Icc_self hp.j) hp.w
  have h : 0 ≤ p.s*cost p.s p.j p.w/(p.u*p.K*p.D*p.P) :=
    div_nonneg (mul_nonneg hs.le hz) (by positivity)
  apply sub_nonneg.mp
  apply h.trans_eq
  change p.s*(2*(p.n+p.j*p.K-p.B)*p.D*p.P+
      2*(p.n*p.P*(p.P-p.s*p.K)-p.u^2*p.K)*p.K-
      (104+70*p.j+130*p.s)/100*(p.u*p.K*p.D*p.P))/(p.u*p.K*p.D*p.P) = _
  unfold axial trans rest
  field_simp
  unfold R D K P u n
  ring

#print axioms terminal
end Axial.Box

end
end Landau.Sharp.Digits.Vector
