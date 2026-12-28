module
public import Sharp.SmallTunedTransfer28
public import Landau.Results
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

open Landau.Dynamics

theorem all_moment_eighth (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
      ScaledD ξ t < (d:ℝ)+1+1/8 := by
  filter_upwards [self_mem_nhdsWithin,uniform_eighth hd] with t ht hu
  have hp : 0 < t := ht
  intro ξ hv
  by_cases h : ScaledD ξ t ≤ (d:ℝ)+1
  · exact h.trans_lt (lt_add_of_pos_right _ (by norm_num))
  obtain ⟨i,hi,hr⟩ := offer_alternative hv hp (lt_of_not_ge h)
  exact (dissipation_le_tuned hv rfl hp hi).trans_lt (hu i _ (hv.normal 0 le_rfl) hr)

/-- The original fixed-time supremum. The initial condition may vary with
time, with no lower bound on any eigenvalue of the diffusion matrix. -/
theorem supremum_eighth (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ (d:ℝ)+1+1/8 := by
  filter_upwards [self_mem_nhdsWithin,all_moment_eighth hd] with t ht h
  exact fixed_moment_bound hd ht (fun ξ hv => (h ξ hv).le)

theorem below (hd : 2 ≤ d) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) (scaledSupremum d) := by
  refine ⟨(d:ℝ),show ∀ᶠ t in 𝓝[>] (0:ℝ), (d:ℝ) ≤ scaledSupremum d t from ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((supremum_bounds hd).bounds t ht).1

/-- Two-sided bounds in the limit for the unrestricted smooth problem.
The error in the upper bound is absolute, independent of dimension. -/
theorem short_time_bounds (hd : 2 ≤ d) :
    (d:ℝ)+1 ≤ liminf (scaledSupremum d) (𝓝[>] (0:ℝ)) ∧
    liminf (scaledSupremum d) (𝓝[>] (0:ℝ)) ≤ limsup (scaledSupremum d) (𝓝[>] (0:ℝ)) ∧
    limsup (scaledSupremum d) (𝓝[>] (0:ℝ)) ≤ (d:ℝ)+1+1/8 :=
  ⟨(supremum_bounds hd).short_time,
    liminf_le_limsup ⟨_,supremum_eighth hd⟩ (below hd),
    limsup_le_of_le (below hd).isCoboundedUnder_le (supremum_eighth hd)⟩

#print axioms supremum_eighth
#print axioms short_time_bounds

end Small

end
end Landau.Sharp
