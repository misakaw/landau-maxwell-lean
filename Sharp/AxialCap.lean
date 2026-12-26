module
public import Sharp.PositiveAxial
public import Sharp.Dominant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Velocity.Walk Landau.Dynamics
namespace Axial

theorem time_scale (t : ℝ) : s (timeX t) / u (timeX t) = Real.exp (2*t)-1 := by
  have he : u (timeX t) = Real.exp (-2*t) := by
    simp only [timeX,u,r,sub_sub_cancel,pow_two,← Real.exp_add]
    congr 1
    ring
  rw [s, he]
  simpa only [Landau.Sharp.scale, sub_sub_cancel] using scale_ratio t

variable {P Q : ℝ → ℝ} {t J : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem scaled2_of_moments {ν : Curve 2} (ht : 0 < t) (hb : timeX t ≤ 9/50)
    (flow : ResidualFlow 1 (fun a => r (timeX a)^8) P Q t)
    (score : ScoreData 1 (r (timeX t)^8) (r (timeX t)^6) (timeX t) (P t) (Q t) J Ω)
    (hc : dissipationAt ν t ≤ J) : ScaledD ν t < 3 := by
  have h := axial2_estimate ht hb flow score
  rw [time_scale] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*t))).le) h

theorem scaled3_of_moments {ν : Curve 3} (ht : 0 < t) (hb : timeX t ≤ 13/50)
    (flow : ResidualFlow 2 (fun a => r (timeX a)^6) P Q t)
    (score : ScoreData 2 (r (timeX t)^6) (r (timeX t)^5) (timeX t) (P t) (Q t) J Ω)
    (hc : dissipationAt ν t ≤ J) : ScaledD ν t < 4 := by
  have h := axial3_estimate ht hb flow score
  rw [time_scale] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*t))).le) h

end Axial

end
end Landau.Sharp
