module
public import Sharp.AlignCompare28
public import Sharp.ShiftIncrement28
public import Sharp.ShiftMotion28Experiment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {ε : ℝ}

/-- The price comparison and the true response estimate imply a
one-sided slope bound simultaneously for all initial laws, all
axial labels and all transverse radii. -/
theorem whole_range (hd : 2 ≤ d) (hc : Align.Comparison d) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d, ∀ μ : Measure (Space d),
      Standard μ → MinDiffusion μ (diffusivity μ j) →
        SmoothRays μ j t B ∧ Rays μ j t ε := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨K,hK,hv⟩ := response_quota hd
  have hb := quota_pos hd hK
  obtain ⟨u,R,h,η,hu,_,hh,hη,htr⟩ := smooth_transfer (d := d) hb hε
  have hi := unrestricted hd hu R hh hη
    (fun _ _ _ _ _ hs ht ht' hw hw' ha z => hc.large E hd hs ht ht' hw hw' ha z h)
    K (fun μ j t a w hs ht ht' hw hm hδ z => by
      have hm' := hv E μ w hw t ht (by linarith)
      exact hc.wide E hd hs ht ht' hm hδ hK hm'.1 hm'.2 j a z h)
  refine ⟨_,hb,?_⟩
  filter_upwards [hi,Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t hi' ht j μ hs hm
  have hg : SmoothRays μ j t (quota d K) := by
    intro a w hw hw'
    have hv' := hv E μ w hw' t ht.1 (ht.2.trans (by norm_num))
    obtain ⟨G,A,ha⟩ := branch_control (E := E) hd hs ht.1 ht.2 hw a hK hv'.1 hv'.2
    exact control_deriv ha
  exact ⟨hg,htr μ j t hg (hi' j μ hs hm)⟩

#print axioms whole_range

end Shift

end
end Landau.Sharp
