module
public import Sharp.Vista29Rotation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}

def damp (a t : ℝ) := Real.exp ((-2*a)*t)
def clock (j t : ℝ) := (1-damp (1-j) t)/(1-j)

theorem damp_add (a b t : ℝ) : damp a t * damp b t = damp (a+b) t := by
  rw [damp,damp,← Real.exp_add,damp]
  congr 1
  ring

theorem damp_pos (a t : ℝ) : 0 < damp a t := Real.exp_pos _

theorem damp_one (t : ℝ) : damp 1 t = 1-scale t := by
  simp [damp,scale]

theorem damp_mono (ht : 0 ≤ t) (hab : a ≤ b) : damp b t ≤ damp a t := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hab ht]

theorem damp_le (ht : 0 < t) (ha : a ∈ Icc (0:ℝ) 1) :
    damp a t ≤ 1-a*scale t := by
  have hj : 1-a ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  have h := (deviation_time hj ht).1
  rw [deviation,rho_sq,sub_sub_cancel] at h
  unfold damp
  linarith only [h]

theorem clock_bounds (ht : 0 < t) (hj : j ∈ Icc (0:ℝ) (1/3)) :
    scale t ≤ clock j t ∧ clock j t*damp j t ≤ scale t := by
  have h₀ := hj.1
  have h₁ : 0 < 1-j := by linarith only [hj.2]
  constructor
  · rw [clock,le_div_iff₀ h₁]
    linarith only [damp_le ht ⟨h₁.le,sub_le_self _ h₀⟩]
  rw [clock,div_mul_eq_mul_div,div_le_iff₀ h₁,sub_mul,one_mul,damp_add,
    sub_add_cancel,damp_one]
  linarith only [damp_le ht (a:=j) ⟨h₀,by linarith only [hj.2]⟩]

theorem clock_shrink (ht : 0 < t) (hj : j ∈ Icc (0:ℝ) (1/3)) :
    damp (1-j) t*clock j t ≤ (1-scale t/4)*scale t := by
  have hq : 1-2*j ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hj.2], by linarith only [hj.1]⟩
  have hs := positive ht
  have hd : damp (1-2*j) t ≤ 1-scale t/4 :=
    (damp_le ht hq).trans (by linarith only [mul_le_mul_of_nonneg_right hj.2 hs.le,hs])
  calc
    _ = damp (1-2*j) t * (clock j t * damp j t) := by
        rw [mul_comm (clock j t),← mul_assoc,damp_add,show 1-2*j+j=1-j by ring]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (clock_bounds ht hj).2 (damp_pos _ _).le).trans
      (mul_le_mul_of_nonneg_right hd hs.le)

#print axioms clock_bounds
#print axioms clock_shrink

end Vista
end
end Landau.Sharp
