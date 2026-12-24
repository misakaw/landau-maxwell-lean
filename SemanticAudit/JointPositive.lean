module

public import SemanticAudit.Moving

@[expose] public section

namespace Landau.Velocity.ArticleFlow

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}

/-- Gaussian smoothing with a time dependent scale is jointly smooth in space and continuous
with all spatial derivatives at strictly positive times. -/
theorem scaled_joint_pos (h : LinearLaw M ν) (r : ℝ)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0)) {φ : Space d → ℝ} (hf : GaussTerm φ) :
    Joint (Ioi 0) (fun t => scaledAverage (ν t) r (a t) φ) := by
  intro n
  induction n generalizing φ with
  | zero =>
    refine ⟨fun t ht => ?_, ?_⟩
    · let _ := h.prob t (le_of_lt ht)
      exact (hf.smooth_average _ _).comp
        (show ContDiff ℝ ∞ (fun x : Space d => a t • x) by fun_prop)
    · intro p hp
      have hu : Tendsto (fun z : Phase d => z.1)
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))] p) (𝓝 p.1) :=
        continuous_fst.continuousWithinAt
      have hnonneg : ∀ᶠ z : Phase d in
          𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))] p, 0 ≤ z.1 := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact le_of_lt hz.1
      have hpos : ∀ᶠ z : Phase d in
          𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))] p, z.1 ∈ Ioi (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact hz.1
      have ha' : Tendsto (fun z : Phase d => a z.1)
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))] p) (𝓝 (a p.1)) :=
        (ha p.1 hp.1).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hu, hpos⟩)
      exact average_converges h hf (le_of_lt hp.1) hu hnonneg
        (ha'.mul_const r) (ha'.smul continuous_snd.continuousWithinAt)
  | succ n ih =>
    refine ⟨ih hf, fun i => ((Jet.time n ha).mul (ih (hf.partialD i))).congr ?_⟩
    intro t ht x
    let _ := h.prob t (le_of_lt ht)
    exact (scaled_D hf i r (a t) x).symm

/-- Positive variance suffices for joint smoothness on the open positive time axis; no value or
limit of the variance at time zero is needed. -/
theorem variable_joint_pos {v : ℝ → ℝ} (h : LinearLaw M ν) (r : ℝ)
    (hc : ContinuousOn v (Ioi 0)) (hv : ∀ t, 0 < t → 0 < v t) :
    Joint (Ioi 0) (fun t => mix (ν t) r (v t)) := by
  have hs : ContinuousOn (fun t => Real.sqrt (v t)) (Ioi 0) := hc.sqrt
  have hp : ∀ t, t ∈ Ioi (0 : ℝ) → Real.sqrt (v t) ≠ 0 :=
    fun t ht => (Real.sqrt_pos.mpr (hv t ht)).ne'
  have hu := scaled_joint_pos h r (hs.inv₀ hp) (GaussTerm.normal zero_lt_one)
  have hj := (Joint.time ((hs.pow d).inv₀ (fun t ht => pow_ne_zero _ (hp t ht)))).mul hu
  exact fun n => (hj n).congr fun t ht x =>
    (congrFun (rewrite_mix (ν t) r (hv t ht)) x).symm

/-- A jointly smooth path and continuous time coefficients give joint continuity of its generator
on the positive time axis. -/
theorem generator_joint_pos {U : Path d} (h : Joint (Ioi 0) U)
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ioi 0)) :
    ContinuousOn (Function.uncurry (fun t => generator (fieldWeights M t) (U t)))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) :=
  (h.generator_cont (fieldWeights_cont hm)).cont

end
end Landau.Velocity.ArticleFlow
