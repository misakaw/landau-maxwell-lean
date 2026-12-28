module
public import Sharp.AlignPlane28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem turn_axis_diff (hw : w j = 0) (b : ℝ) :
    r2 (turn j w hw b (e j)-e j) = 4*b^2*r2 w/r2 (normal j w b) := by
  let P := turn j w hw b
  have he : P (e j) j = -1 + 2 / r2 (normal j w b) := by
    unfold P
    rw [turn_apply,reflect_self (basis_pos j),reflect,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,normal_axis hw,Pi.neg_apply,show e j j = (1:ℝ) by simp [e] ]
    rw [show -(e j) = (-1:ℝ) • e j by simp,dot_scale,vdot_basis,normal_axis hw]
    ring
  have h := normal_pos hw b
  rw [← vdot_self,dot_diff,vdot_basis,Pi.sub_apply,dot_swap,dot_diff,vdot_self,
    (turn_orthogonal hw b).norm,basis_r2,vdot_basis]
  change 1-P (e j) j - (P (e j) j - e j j) = _
  rw [he,show e j j = (1:ℝ) by simp [e] ]
  field_simp
  rw [normal_sq hw]
  ring

theorem displacement_cap {s : ℝ} (hw : w j = 0) (b : ℝ) (hs : s ≤ 1) :
    4*b^2*s/r2 (normal j w b) ≤ 4*b^2 := by
  rw [div_le_iff₀ (normal_pos hw b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [normal_sq hw]
  exact hs.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (r2_nonneg _)))

theorem turn_basis (hw : w j = 0) (hW : r2 w ≤ 1) (b : ℝ) (i : Fin d) :
    r2 (turn j w hw b (e i)-e i) ≤ 4*b^2 := by
  by_cases hi : i=j
  · subst i
    rw [turn_axis_diff]
    exact displacement_cap hw b hW
  rw [turn_effect (show e i j = 0 by simp [e,hi]),vdot_basis]
  exact displacement_cap hw b ((Conservation.coordinate_sq_le_r2 w i).trans hW)

theorem turn_vector (hw : w j = 0) (hW : r2 w ≤ 1) (b : ℝ) :
    r2 (turn j w hw b w-w) ≤ 4*b^2 := by
  rw [turn_effect hw,vdot_self]
  exact displacement_cap hw b (pow_le_one₀ (r2_nonneg _) hW)

#print axioms turn_vector
#print axioms turn_basis

end Align

end
end Landau.Sharp
