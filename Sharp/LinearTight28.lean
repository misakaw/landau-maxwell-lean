module
public import Sharp.WorkCut28
public import Landau.MeasureUniqueness
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

/-- Only a local second-moment bound is used here. The linear laws need
not have the same second moments as the coefficients in their equation. -/
theorem cut_limit (h : LinearLaw M ν) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ht : 0 ≤ t) :
    TendstoUniformlyOn (fun n a => pairing (ν a) (clip n f)) (fun a => pairing (ν a) f)
      atTop (Icc 0 t) := by
  obtain ⟨K,hK⟩ := h.bounded t ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hz : Tendsto (fun n => Velocity.scale n * C * K) atTop (𝓝 0) := by
    simpa using (scale_tendsto.mul_const C).mul_const K
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn a ha
  let _ := h.prob a ha.1
  exact (Work.cut_estimate (h.second a ha.1) n (hK a ha) hf hb).trans_lt hn

theorem bounded_cont (h : LinearLaw M ν) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    ContinuousOn (fun a => pairing (ν a) f) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  have hu := cut_limit h hf hb (show 0 ≤ t+1 by linarith)
  have hc := hu.continuousOn (Eventually.of_forall fun n =>
    (h.cont _ ((smooth_cut n).continuous.mul hf) (clip_compact n f)).mono
      Icc_subset_Ici_self).frequently
  apply (hc t ⟨ht',by linarith⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (by linarith : t < t+1)))

theorem translated_cont (h : LinearLaw M ν) (hf : Translated x r f) :
    ContinuousOn (fun t => pairing (ν t) f) (Ici 0) := by
  obtain ⟨_,_,hb⟩ := hf.bounded
  exact bounded_cont h hf.smooth.continuous hb

theorem backward_cont (h : LinearLaw M ν) (hf : Translated x r f)
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0)) :
    ContinuousOn (fun t => pairing (ν t) (Velocity.backward (M t) f)) (Ici 0) := by
  have h₀ := translated_cont h (hf.backward_test 0)
  have h₁ (i : Fin d) := (hm i).mul (translated_cont h ((hf.partialD i).partialD i))
  refine ((continuousOn_finsetSum Finset.univ fun i _ => h₁ i).add h₀).congr ?_
  intro t ht
  let _ := h.prob t ht
  exact hf.pairing_decompose _ _

#print axioms backward_cont

end CommonLinear

end
end Landau.Sharp
