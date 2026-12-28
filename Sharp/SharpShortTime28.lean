module
public import Sharp.TangentEntropy28
public import Sharp.MovingCriterion28
public import Sharp.TagEntropy28Main
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

open Landau.Dynamics Landau.Velocity.Atom

theorem Moving.weight_control (hd : 2 ≤ d) [NeZero d] : Moving.MomentBound d := by
  intro I _ A τ c j hs ht hc
  exact Moving.moment_bound (A := A) j hd hs ht hc

theorem Moving.mixture_control (hd : 2 ≤ d) [NeZero d] (E : Experiment d) :
    Moving.MixtureBound E := by
  intro ι _ A a b hs ha hab
  exact tag_entropy_drop E hd hs ha hab

/-- The supremum at a fixed time is taken over the original smooth
initial data. The law and the initial covariance may both depend on t. -/
theorem sharp_short_time (hd : 2 ≤ d) :
    Tendsto (scaledSupremum d) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  exact Moving.sharp_of_order hd (Moving.weight_control hd) (Moving.mixture_control hd E)
    (Tangent.tangent_order hd)

/-- The resulting upper estimate also holds for normalized weak
solutions, with the time cutoff uniform over the full initial class. -/
theorem sharp_short_time_weak (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ScaledD ξ t ≤ (d:ℝ)+1+ε := by
  filter_upwards [self_mem_nhdsWithin,(sharp_short_time hd).eventually
    (gt_mem_nhds (lt_add_of_pos_right ((d:ℝ)+1) hε))] with t ht hu
  exact (fixed_bound_iff hd ht).mp (le_of_lt hu)

#print axioms sharp_short_time
#print axioms sharp_short_time_weak

end
end Landau.Sharp
