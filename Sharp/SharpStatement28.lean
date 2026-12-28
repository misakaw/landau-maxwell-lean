module
public import Sharp.SharpShortTime28
public import Beams.Statement
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

open Landau.Paper Landau.Paper.TwoBeamAudit

/-- Physical short-time statement in the extended nonnegative reals.
The time slice is taken after the same supremum over the six original
conditions (weak equation, smoothness, positivity and the three normalizations). -/
theorem physical_short_time (hd : 2 ≤ d) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (2*t)-1) *
      (⨆ (f : ℝ → V d → ℝ) (_ : testData f), Paper.production (f t)))
      (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ≥0∞)+1)) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (sharp_short_time hd)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  change ENNReal.ofReal ((Real.exp (2*t)-1)*(JQHL.supremum d t).toReal) =
    _ * atTime d t
  rw [same_production hd hp,ENNReal.ofReal_mul (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by positivity))),
    ENNReal.ofReal_toReal (fixed_time_bounds (static_estimate hd) hd hp).1]

theorem smooth_near_sharp (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ f : ℝ → V d → ℝ, testData f ∧ (d:ℝ)+1-ε <
        (Real.exp (2*t)-1) * (Paper.production (f t)).toReal := by
  let C : ℝ := max ((d:ℝ)+1-ε) 0
  have hc : C < (d:ℝ)+1 := max_lt (sub_lt_self _ hε) (by positivity)
  have hc' : 0 ≤ C := le_max_right _ _
  filter_upwards [self_mem_nhdsWithin,(sharp_short_time hd).eventually
    (lt_mem_nhds hc)] with t ht hv
  have ht' : 0 < t := ht
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  by_contra! hb
  have hu : atTime d t ≤ ENNReal.ofReal (C/(Real.exp (2*t)-1)) := by
    refine iSup_le fun f => iSup_le fun hf => ?_
    rw [← ENNReal.ofReal_toReal (finite_split hd hf ht').1]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr ?_)
    rw [mul_comm]
    exact (hb f hf).trans (le_max_left _ _)
  rw [same_production hd ht'] at hu
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity),le_div_iff₀ hp,mul_comm] at hle
  exact (not_lt_of_ge hle) hv

#print axioms physical_short_time
#print axioms smooth_near_sharp

end
end Landau.Sharp
