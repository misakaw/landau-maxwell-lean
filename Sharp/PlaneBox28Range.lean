module
public import Sharp.PlaneBox28Choice
public import Sharp.PlaneBox28GridD
public import Sharp.PlaneBox28GridE
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


theorem side_pass (hx : 0 ≤ x) (hu : x ≤ 9/25) (hy : y^2 ≤ (1-12/5*x)^2) :
    0 ≤ margin (1-x) y (slope x) := by
  have hp : 0 < (1-12/5*x)^2 := sq_pos_of_pos (by linarith)
  have hk := boxD (x:=25/9*x) (y:=y^2/(1-12/5*x)^2) (by positivity) (by linarith)
    (by positivity) (div_le_one_of_le₀ hy hp.le)
  apply nonneg_of_mul_nonneg_right (a:=(3600:ℝ)) _ (by norm_num)
  rw [middlePower_identity]
  rwa [show 9/25*(25/9*x)=x by ring,div_mul_cancel₀ _ hp.ne'] at hk

theorem edge_pass (hx : 0 < x) (hu : x ≤ 9/25) (hy : y^2 ≤ 1)
    (hl : 1-x^3 ≤ y^2) : 0 ≤ margin (1-x) y (axialSlope x) := by
  have hp : 0 < x^3 := pow_pos hx _
  have hk := boxE (x:=25/9*x) (y:=(1-y^2)/x^3) (by positivity) (by linarith)
    (div_nonneg (sub_nonneg.mpr hy) hp.le) (div_le_one_of_le₀ (by linarith) hp.le)
  apply nonneg_of_mul_nonneg_right (a:=(3600:ℝ)) _ (by norm_num)
  rw [axialPower_identity]
  rwa [show 9/25*(25/9*x)=x by ring,div_mul_cancel₀ _ hp.ne',sub_sub_cancel] at hk

def Covered (x z : ℝ) : Prop :=
  1/6 ≤ z ∨ 3/10 ≤ x ∨ 12/5*x ≤ z ∨ z ≤ x^3/2

theorem weights_exist (hx : 0 < x) (hu : x ≤ 9/25) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hh : Covered x z) : ∃ w : ℝ, -1 < w ∧ w < 1 ∧ 0 ≤ margin (1-x) (1-z) w := by
  have hy : (1-z)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hw : -1 < slope x ∧ slope x < 1 := by unfold slope;constructor <;> linarith
  rcases hh with h|h|h|h
  · refine ⟨_,hw.1,hw.2,middle_pass hx.le hu hy (.inl ?_)⟩
    exact (pow_le_pow_left₀ (by linarith) (show 1-z ≤ 5/6 by linarith) 2).trans (by norm_num)
  · exact ⟨_,hw.1,hw.2,middle_pass hx.le hu hy (.inr h)⟩
  · exact ⟨_,hw.1,hw.2,side_pass hx.le hu (pow_le_pow_left₀ (by linarith)
      (by linarith) 2)⟩
  exact ⟨axialSlope x,by unfold axialSlope;linarith,by unfold axialSlope;linarith,
    edge_pass hx hu hy (by linarith only [h,sq_nonneg z])⟩

#print axioms weights_exist

end PlaneBox

end
end Landau.Sharp
