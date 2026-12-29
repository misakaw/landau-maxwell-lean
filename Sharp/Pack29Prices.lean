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

def coord (p : Box) (z : ℝ) :=
  p.u*(1-z)*(1-2*p.y*p.U)/(p.n*p.y)
def adj (p : Box) (v z : ℝ) :=
  let m := (1/(2*p.y^3)+(1/p.j)*(p.U/p.y^2))/(1+1/p.j)
  m*(p.U/p.u)+(v-m)*(p.U/p.u*z)

theorem coord_range (hp : p.Good) {z : ℝ} (hz : z ≤ 1)
    (hl : 1-p.n*(1-p.U/p.u) ≤ z) : p.coord z ∈ Icc 0 p.H := by
  have hu := hp.u_pos
  have hy := hp.y.1
  have hn := hp.n_pos
  have hh : 0 ≤ 1-2*p.y*p.U := by
    unfold U
    linarith only [sq_nonneg (p.y-1/2)]
  have h : p.u*(1-z) ≤ (1-p.x)*(p.n*p.y) := by
    have he := mul_le_mul_of_nonneg_left hl hu.le
    have hf : p.u*(1-p.n*(1-p.U/p.u)) = p.u-(1-p.x)*(p.n*p.y) := by
      field_simp
      unfold u U s
      ring
    rw [hf] at he
    linarith only [he]
  unfold coord H
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hz)) hh) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h hh).trans_eq (by ring)

theorem adjoint (hp : p.Good) (z : ℝ) :
    p.adj (1/(2*p.y^3)) z = p.high (p.coord z) ∧
    p.adj (p.U/p.y^2) z = p.low (p.coord z) := by
  have hu := hp.u_pos
  have hy := hp.y.1
  have hj := hp.j.1
  have hn := hp.n_pos
  constructor
  · unfold adj high r coord
    dsimp
    field_simp
    unfold n
    ring
  unfold adj low l coord
  dsimp
  field_simp
  unfold n
  ring

#print axioms adjoint
#print axioms coord_range
end Axial.Box

end
end Landau.Sharp.Digits.Vector
