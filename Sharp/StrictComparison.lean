module
public import Sharp.StrictSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def StrictSliceComparison (d : ℕ) (M : ℝ) : Prop :=
  ∃ p g : ℝ → ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ Icc (0:ℝ) M ∧
    HasDerivAt (fun r => scale r*p r) (g t) t ∧
    ∀ T I : Fin d → ℝ, StrictSliceBounds t T I →
      2*Real.exp (-2*t)*(signedProxy t T I - (p t)^2/(d:ℝ)) ≤ g t

/-- The same obstruction persists if the temperatures are positive and
    both information bounds are strict in every direction. -/
theorem strict_comparison_iff {d : ℕ} {M : ℝ} (hd : 2 ≤ d) :
    StrictSliceComparison d M ↔ offsetRoot d ≤ M := by
  rw [← slice_comparison_iff hd]
  constructor
  · rintro ⟨p,g,h⟩
    refine ⟨p,g,?_⟩
    filter_upwards [h,self_mem_nhdsWithin] with t hh ht
    refine ⟨hh.1,hh.2.1,?_⟩
    intro T I hw
    let F := fun a : ℝ => 2*Real.exp (-2*t)*(signedProxy t
      (fun i => (1-a)*T i+a)
      (fun i => (1-a)*I i+a*((1+1/fisherClock d t)/2)) - (p t)^2/(d:ℝ))
    have hc : Continuous F := by unfold F signedProxy;fun_prop
    have hz : F 0 ≤ g t := by
      apply le_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with a ha hb
      exact hh.2.2 _ _ (strict_slice_mix hd ht hw ⟨ha,hb⟩)
    simpa [F] using hz
  rintro ⟨p,g,h⟩
  refine ⟨p,g,?_⟩
  filter_upwards [h] with t hh
  refine ⟨hh.1,hh.2.1,?_⟩
  intro T I hw
  obtain ⟨hT,he,hi,hj⟩ := hw
  exact hh.2.2 T I ⟨fun i => (hT i).le,he,fun i => (hi i).le,fun i => (hj i).le⟩

theorem strict_comparison_fails {d : ℕ} (hd : 2 ≤ d) :
    ¬ StrictSliceComparison d 1 :=
  mt (strict_comparison_iff hd).mp (offset_above_one hd).not_ge

end
end Landau.Sharp
