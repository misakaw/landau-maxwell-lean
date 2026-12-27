module
public import Landau.WalkLaw
public import Landau.WeakApproximation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {M : ℝ → Fin d → ℝ} {φ : Space d → ℝ}

/-- The law may have no density at zero. A moving translate of a fixed
compact continuous test is still an admissible observation there. -/
theorem tag_translated (h : LinearLaw M ν) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {w : ℝ → Space d} (hw : Continuous w) :
    ContinuousOn (fun s => ∫ x, φ (x + w s) ∂ν s) (Ici 0) := by
  intro t ht
  have hshift (s : ℝ) : Continuous (fun x => φ (x + w s)) :=
    hφ.comp (continuous_id.add continuous_const)
  have hsupp (s : ℝ) : HasCompactSupport (fun x => φ (x + w s)) :=
    hc.comp_homeomorph (Homeomorph.addRight (w s))
  have hh := (h.cont _ (hshift t) (hsupp t) t ht).tendsto
  apply hh.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hφ) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    (hw.continuousWithinAt (x := t) (s := Ici 0)).tendsto.eventually
      (Metric.ball_mem_nhds (w t) hδ)] with s hs hw'
  have := h.prob s hs
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,
    pairing,dist_eq_norm,← integral_sub ((hshift t).integrable_of_hasCompactSupport (hsupp t))
      ((hshift s).integrable_of_hasCompactSupport (hsupp s))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (integrable_const (ε/2)) ?_) ?_
  · refine ae_of_all _ fun x => ?_
    rw [← dist_eq_norm]
    apply le_of_lt (hu ?_)
    rw [dist_add_left,dist_comm]
    exact hw'
  · simpa using (half_lt_self he)

#print axioms tag_translated

end
end Landau.Sharp
