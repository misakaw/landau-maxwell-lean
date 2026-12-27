module
public import Sharp.TagResidual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {hd : 2 ≤ d} {hs : Standard μ} {I J : Space d}

theorem clock_residual_min (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) : clockResidual hd hs t i (clockProjection μ t i) =
    clockCoordSpeed hd hs i t - 4*Real.exp (-2*t)^2*diagonal μ i -
    clockVarHalf μ t i ^ 2 / clockVar μ t i := by
  have hc := (clockVar_pos hd hs ht i).ne'
  unfold clockResidual clockProjection
  field_simp
  ring

theorem clock_complete_square (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) (b : ℝ) :
    clockResidual hd hs t i b = clockResidual hd hs t i (clockProjection μ t i)
      + clockVar μ t i * (b-clockProjection μ t i)^2 := by
  rw [clock_residual_min hd hs ht]
  have hc := (clockVar_pos hd hs ht i).ne'
  unfold clockResidual clockProjection
  field_simp
  ring

theorem clock_residual_nonneg [NeZero d] (hv : MomentFlow ν) (he : ν 0 = μ)
    (hs : Standard μ) (ht : 0 < t) (i : Fin d) (b : ℝ) :
    0 ≤ clockResidual hv.dim hs t i b := by
  obtain ⟨E,_,_,_⟩ := universal_realization hv.dim
  obtain ⟨_,h⟩ := clock_derivative_exists E hv he ht
  rw [← (h.center_residual hv he hs ht i b).value]
  exact integral_nonneg fun _ => sq_nonneg _

theorem clock_price_min_mono (ht : 0 < t) (hle : ∀ i, I i ≤ J i) (B : Space d) :
    clockPrice hd hs t I (clockProjection μ t) ≤ clockPrice hd hs t J B := by
  refine Finset.sum_le_sum fun i _ => add_le_add le_rfl ?_
  apply mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub (hle i) le_rfl))
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [clock_complete_square hd hs ht i (B i)]
  exact le_add_of_nonneg_right (mul_nonneg (clockVar_pos hd hs ht i).le (sq_nonneg _))

theorem clock_price_min (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (I : Space d) :
    clockPrice hd hs t I (clockProjection μ t) =
    ∑ i, (clockVarHalf μ t i / clockVar μ t i + Real.sqrt (I i - 1/clockVar μ t i) *
      Real.sqrt (clockCoordSpeed hd hs i t - 4*Real.exp (-2*t)^2*diagonal μ i -
      clockVarHalf μ t i ^ 2 / clockVar μ t i)) := by
  unfold clockPrice
  simp_rw [clock_residual_min hd hs ht,clockProjection]

#print axioms clock_residual_nonneg
#print axioms clock_price_min_mono
#print axioms clock_price_min

end
end Landau.Sharp
