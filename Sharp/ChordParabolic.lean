module
public import Sharp.ChordRegime
public import Sharp.ChordHottest
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

variable {δ : ℝ → ℝ} {c w : ℝ} {ρ : ℝ → Measure (Space d)}

/-- The extremal direction in the critical regime. Both the initial law
and its least diffusivity may vary with the time. -/
theorem hot_limit (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hδ : Tendsto (fun t => δ t / t) (𝓝[>] (0:ℝ)) (𝓝 c)) (e : Fin d)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), MinDiffusion (ρ t) (δ t) ∧ diffusivity (ρ t) e = δ t) :
    Tendsto (fun t => t^2 * chordInfo (ρ t) (δ t) ((d:ℝ)/order d) t e)
      (𝓝[>] (0:ℝ)) (𝓝 (1/(relaxationRate d+2*c))) := by
  have h := relaxationRate_pos hd
  have h₁ := ((slow_zero hδ).const_sub 1).mul (upper_gap_zero hd)
  have h₂ := (h₁.const_sub 1).div (width_regime hd hδ) (by positivity)
  simp only [mul_zero,sub_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin,he] with t ht he'
  have ht' : 0 < t := ht
  have ha := bandClock_pos_of_pos hd he'.1.1 he'.1.2.1 ht'
  change (1-(1-δ t)*((driftWidth d t-angularWidth d t)/upperWidth d t)) /
    (bandClock d (δ t) t / t^2) = _
  rw [← mul_div_assoc,← hottest_identity hd he'.1 he'.2 ht']
  field_simp

/-- A transverse entry of the chord at the scale of the parabolic limit. -/
theorem transverse_limit (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hδ : Tendsto (fun t => δ t / t) (𝓝[>] (0:ℝ)) (𝓝 c)) (i : Fin d)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), MinDiffusion (ρ t) (δ t))
    (hT : Tendsto (fun t => diagonal (ρ t) i / t) (𝓝[>] (0:ℝ)) (𝓝 w)) :
    Tendsto (fun t => t * chordInfo (ρ t) (δ t) ((d:ℝ)/order d) t i)
      (𝓝[>] (0:ℝ)) (𝓝 ((1+(relaxationRate d/2+2*w)/
        (order d*(relaxationRate d+2*c))) / (2*((d:ℝ)/order d)))) := by
  have h := order_pos hd
  have h' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h₁ := cold_regime hd hc hδ (T := fun t => diagonal (ρ t) i) hT
  refine ((h₁.const_add 1).div (upper_slope hd) (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,he] with t ht he'
  have ht' : 0 < t := ht
  have ha := bandClock_pos_of_pos hd he'.1 he'.2.1 ht'
  have hu := upper_pos hd ht'
  have heq := cold_identity hd he' ht' i
  change (1+(driftWidth d t-angularWidth d t+angularWidth d t*diagonal (ρ t) i)/
    (order d * bandClock d (δ t) t)) / (upperWidth d t / t) = _
  rw [← heq,mul_div_cancel_left₀ _ (mul_pos h ha).ne']
  field_simp
  ring

#print axioms hot_limit
#print axioms transverse_limit

end Chord

end
end Landau.Sharp
