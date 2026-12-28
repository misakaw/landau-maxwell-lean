module
public import Sharp.PlaneTilt28Law
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}


variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2}

/-- The time r varies, t denotes the fixed target time. The rescaled
transverse label and the ratio y of the least diffusivity to scale stay
fixed. The label law itself need not prescribe the matrix at time r. -/
def label (j : Fin 2) (t r : ℝ) (v : Space 2) :=
  v j • e j + Real.sqrt (scale r/scale t) • Shift.off j v

def energy (A : Cloud ι 2) (j : Fin 2) (t y r b : ℝ) :=
  ∑ k, A.p k * pointEntropy j (scale r*y) r (label j t r (A.z k)) b

theorem label_self (j : Fin 2) (ht : 0 < t) (v : Space 2) : label j t t v = v := by
  simp [label,div_self (scale_range ht).1.ne',Shift.off]

theorem label_off (j : Fin 2) (t r : ℝ) (v : Space 2) :
    Shift.off j (label j t r v) = Real.sqrt (scale r/scale t) • Shift.off j v := by
  have hh : label j t r v j = v j := by
    rw [label,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Shift.off_axis]
    simp [e]
  rw [Shift.off,hh,label,add_sub_cancel_left]

theorem label_second (hs : Standard A.start) (ht : 0 < t) (hr : 0 < r)
    (hj : scale t*y = diffusivity A.start j) :
    ∑ k, A.p k*r2 (Shift.off j (label j t r (A.z k))) = scale r*y := by
  have ha := (scale_range hr).1
  have hb := (scale_range ht).1
  simp only [label_off,r2_smul,Real.sq_sqrt (div_nonneg ha.le hb.le)]
  calc
    _ = (scale r/scale t)*(∑ k, A.p k*r2 (Shift.off j (A.z k))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Shift.cloud_side le_rfl A hs,← hj,show order 2 = 1 by norm_num [order],one_mul]
      field_simp

theorem at_target (hs : Standard A.start) (ht : 0 < t)
    (hj : scale t*y = diffusivity A.start j) :
    energy A j t y t = Shift.cloudEnergy A j t := by
  funext b
  unfold energy Shift.cloudEnergy
  simp only [label_self j ht,point_identity hs hj]

theorem comparison_at (hr : 0 < r) (hy : y ∈ Ioo (0:ℝ) 1) (j : Fin 2) :
    Standard (exampleLaw j (scale r*y)) ∧
    scale r*y = diffusivity (exampleLaw j (scale r*y)) j ∧
    MinDiffusion (exampleLaw j (scale r*y)) (diffusivity (exampleLaw j (scale r*y)) j) := by
  obtain ⟨hl,hu⟩ := scale_range hr
  exact example_correct j ⟨mul_pos hl hy.1,(mul_le_of_le_one_right hl.le hy.2.le).trans_lt hu⟩

#print axioms label_second
#print axioms at_target

end PlaneBlend

end
end Landau.Sharp
