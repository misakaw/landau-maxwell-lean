module
public import Sharp.CovRateBulk
public import Sharp.CovRateEdge
public import Sharp.CovDerivative
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_clock_rule {d : ℕ} {m t δ : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hm : m ∈ Icc (0:ℝ) (1/6)) (hdlt : δ = 0 ∨ δ = 1/6) :
    deriv (cvClock m δ) t/2 + cvClock m δ t +
      (1+m)*cvClock m δ t*(cvClock m δ t*cvTrace m t-1) ≤
      lowerCoeff d δ t := by
  have ⟨hs,hu⟩ := scale_range ht
  have hD := cv_den_pos hu.le
  have hw : scale t ∈ Icc (0:ℝ) 1 := ⟨hs.le,hu.le⟩
  have hp : (1-scale t)*cvMotion m δ (scale t) -
      m*scale t^2*cvNum m δ (scale t)*cvDen (scale t) +
      (1+m)*(scale t*cvNum m δ (scale t))^2*cvMean m (scale t) ≤
      (1-(1-δ)*(1-scale t)^2)*cvDen (scale t)^2 := by
    rcases hdlt with h|h <;> rw [h]
    · exact cv_rate_edge hm hw
    · exact cv_rate_bulk hm hw
  have hr : thermalFactor d t ≤ (1-scale t)^2 := by
    simpa [scale] using thermalFactor_le_sq hd t ht.le
  have h₁ : 0 ≤ 1-δ := by rcases hdlt with rfl|rfl <;> norm_num
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hr h₁) 1)
  rw [cv_clock_der]
  unfold cvClock cvTrace
  have he : scale t^2 * cvNum m δ (scale t) / cvDen (scale t) *
      (cvMean m (scale t) / scale t^2) =
      cvNum m δ (scale t)*cvMean m (scale t)/cvDen (scale t) := by field_simp
  rw [he]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hD)
  apply le_trans _ hp
  exact le_of_eq (by field_simp; ring)

end
end Landau.Sharp
