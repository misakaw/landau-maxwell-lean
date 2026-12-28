module
public import Sharp.PlaneBlend28Rectangle
public import Sharp.PlaneGap28All
public import Sharp.PlaneStep28Explicit
public import Sharp.PlaneTilt28Net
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


open Landau.Paper.TwoBeamAudit

theorem margin_limit :
    Tendsto (fun t : ℝ => scale t*(21/100-scale t/4)/t) (𝓝[>] (0:ℝ)) (𝓝 (21/50)) := by
  have hs : HasDerivAt scale 2 0 := by
    unfold scale
    convert (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp.const_sub 1) using 1
    norm_num
  have hm : (0:ℝ) ∉ Ioi (0:ℝ) := by simp
  have he : Tendsto (fun t : ℝ => scale t/t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
    apply ((hasDerivWithinAt_iff_tendsto_slope' hm).mp hs.hasDerivWithinAt).congr'
    filter_upwards with t
    rw [slope_def_field,show scale 0 = 0 by norm_num [scale],sub_zero,sub_zero]
  have hx : Tendsto scale (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto scale (𝓝[>] (0:ℝ)) (𝓝 (scale 0)) :=
      hs.continuousAt.continuousWithinAt
    rwa [show scale 0 = 0 by norm_num [scale] ] at h
  have ho := he.mul ((hx.div_const 4).const_sub (21/100))
  convert ho using 2
  · ring
  norm_num

/-- A first-order upper barrier for the supremum over the original class. -/
theorem gap {c : ℝ} (hc : c < 21/50) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum 2 t ≤ 3-c*t := by
  filter_upwards [self_mem_nhdsWithin,PlaneGap28.scaled_supremum_gap,
    margin_limit.eventually (lt_mem_nhds hc)] with t ht hs he
  exact hs.trans (sub_le_sub_left ((lt_div_iff₀ (show 0 < t from ht)).mp he).le _)

theorem physical_gap {c : ℝ} (hc : c < 21/50) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ENNReal.ofReal (Real.exp (2*t)-1) *
      (⨆ (f : ℝ → Paper.V 2 → ℝ) (_ : testData f), Paper.production (f t)) ≤
      ENNReal.ofReal (3-c*t) := by
  filter_upwards [self_mem_nhdsWithin,gap hc] with t ht he
  rw [Peak.physical_time le_rfl ht]
  exact ENNReal.ofReal_le_ofReal he

theorem ten_percent :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (∀ j : Fin 2, ∃ ρ : ℝ, 0 < ρ ∧ Accurate ε j (1/10) ρ ∧ ∃ S, Net ε j ρ S) ∧
      (FiniteTest ε (1/10) → Twin.bestConstant 2 = 3) := by
  obtain ⟨ε,hε,hu,hh⟩ := sample_criterion
  exact ⟨ε,hε,hu,hh _ explicit_steps (1/10) ⟨by norm_num,le_rfl⟩⟩

#print axioms physical_gap
#print axioms ten_percent
#print axioms rectangle_sufficient

end PlaneBlend

end
end Landau.Sharp
