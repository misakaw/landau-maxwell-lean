module
public import Sharp.ChordSlopes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {δ T : ℝ → ℝ} {c w : ℝ}

theorem drift_slope (hd : 2 ≤ d) :
    Tendsto (fun t => driftWidth d t/t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  exact first_limit (driftWidth_zero _) ((drift_ode hd 0).congr_deriv
    (by simp [thermalFactor,driftWidth_zero]))

theorem angular_slope (hd : 2 ≤ d) :
    Tendsto (fun t => angularWidth d t/t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  exact first_limit (angularWidth_zero _) ((angular_width_ode hd 0).congr_deriv
    (by simp [thermalFactor,angularWidth_zero]))

theorem width_regime (hd : 2 ≤ d)
    (hδ : Tendsto (fun t => δ t / t) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun t => bandClock d (δ t) t / t^2) (𝓝[>] (0:ℝ))
      (𝓝 (relaxationRate d + 2*c)) := by
  refine ((fisher_slope hd).add ((drift_slope hd).mul hδ)).congr' ?_
  filter_upwards with t
  rw [band_expansion]
  ring

theorem slow_zero (hδ : Tendsto (fun t => δ t / t) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto δ (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := hδ.mul hi
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (ne_of_gt (show 0 < t from ht))

theorem upper_gap_zero (hd : 2 ≤ d) :
    Tendsto (fun t => (driftWidth d t-angularWidth d t)/upperWidth d t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := order_pos hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := ((gap_slope hd).mul hi).div (upper_slope hd) (by positivity)
  rw [mul_zero,zero_div] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h' : 0 < t := ht
  have := upper_pos hd h'
  dsimp
  field_simp

theorem cold_regime (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hδ : Tendsto (fun t => δ t / t) (𝓝[>] (0:ℝ)) (𝓝 c))
    (hT : Tendsto (fun t => T t / t) (𝓝[>] (0:ℝ)) (𝓝 w)) :
    Tendsto (fun t => (driftWidth d t-angularWidth d t+angularWidth d t*T t) /
      (order d * bandClock d (δ t) t)) (𝓝[>] (0:ℝ))
        (𝓝 ((relaxationRate d/2 + 2*w)/(order d * (relaxationRate d + 2*c)))) := by
  have h := order_pos hd
  have h' := relaxationRate_pos hd
  have he := ((gap_slope hd).add ((angular_slope hd).mul hT)).div
    ((width_regime hd hδ).const_mul (order d)) (by positivity)
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  dsimp
  rw [div_mul_div_comm,← sq,← add_div,← mul_div_assoc,div_div_div_cancel_right₀ (by positivity)]

#print axioms width_regime
#print axioms cold_regime

end Chord

end
end Landau.Sharp
