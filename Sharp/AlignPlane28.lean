module
public import Sharp.AlignReflect28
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

def normal (j : Fin d) (w : Space d) (b : ℝ) := e j + b • w

theorem normal_axis (hw : w j = 0) (b : ℝ) :
    normal j w b j = 1 := by simp [normal,e,hw]

theorem normal_sq (hw : w j = 0) (b : ℝ) :
    r2 (normal j w b) = 1 + b^2*r2 w := by
  rw [← vdot_self,normal,dot_sum,vdot_basis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    hw,dot_scale,dot_swap _ w,dot_sum,vdot_basis,hw,dot_scale,vdot_self]
  simp [e,sq,mul_assoc]

theorem normal_pos (hw : w j = 0) (b : ℝ) : 0 < r2 (normal j w b) := by
  rw [normal_sq hw]
  have := r2_nonneg w
  positivity

theorem basis_pos (i : Fin d) : 0 < r2 (e i) := by rw [basis_r2]; exact one_pos

def turn (j : Fin d) (w : Space d) (hw : w j = 0) (b : ℝ) :=
  (reflector (e j) (basis_pos j)).trans (reflector (normal j w b) (normal_pos hw b))

theorem turn_orthogonal (hw : w j = 0) (b : ℝ) : Orthogonal (turn j w hw b) :=
  (reflector_orthogonal (basis_pos j)).prod (reflector_orthogonal _)

theorem turn_apply (hw : w j = 0) (b : ℝ) (x : Space d) :
    turn j w hw b x = reflect (normal j w b) (reflect (e j) x) := rfl

theorem reflect_self {n : Space d} (hn : 0 < r2 n) :
    reflect n n = -n := by
  rw [reflect,vdot_self,mul_div_cancel_right₀ _ hn.ne']
  module

theorem turn_midpoint (hw : w j = 0) (b : ℝ) :
    turn j w hw b (e j - b • w) = e j + b • w := by
  have he : reflect (e j) (e j - b • w) = -normal j w b := by
    rw [reflect,vdot_basis_left,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hw,
      show e j j = (1:ℝ) by simp [e],basis_r2,normal]
    module
  rw [turn_apply,he]
  change reflector _ (normal_pos hw b) (-normal j w b) = normal j w b
  rw [map_neg,show reflector _ (normal_pos hw b) (normal j w b) = -normal j w b from
    reflect_self (normal_pos hw b),neg_neg]

theorem turn_effect {x : Space d} (hx : x j = 0) (hw : w j = 0) (b : ℝ) :
    r2 (turn j w hw b x-x) = 4*b^2 * (vdot w x)^2/r2 (normal j w b) := by
  have h := normal_pos hw b
  have he : reflect (e j) x = x := by simp [reflect,vdot_basis_left,hx]
  have hn : vdot (normal j w b) x = b*vdot w x := by
    rw [normal,dot_swap,dot_sum,vdot_basis,hx,dot_scale,dot_swap x w,zero_add]
  rw [turn_apply,he,reflect,hn,sub_right_comm,sub_self,zero_sub,← neg_smul,r2_smul]
  field_simp
  ring

#print axioms turn_midpoint
#print axioms turn_effect

end Align

end
end Landau.Sharp
