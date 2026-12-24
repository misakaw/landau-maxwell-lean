module

public import Landau.LinearMixture
public import Landau.FlowResidual
public import Landau.AtomMatrix

@[expose] public section

/-! Identification after Brownian time rescaling.  The two walks
have meshes in ratio h. The tagged-atom lemma removes the dependence
of a conditional marginal on this choice of mesh. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


theorem rescaled_tick (hh : 0 < h) (n : ℕ) (t : ℝ) :
    grid (mesh h n) (h*t) = tick n t := by
  simp only [grid,tick,mesh,one_mul,mul_div_mul_left _ _ hh.ne']

variable [NeZero d]

def tagLaw (μ : Measure (Space d)) (z : Space d) (h : ℝ) :=
  (physical μ).curve (Measure.dirac z) h

theorem Cloud.tagged_branches {A : Cloud ι d} (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) :
    A.Branches (fun i => tagLaw A.start (A.z i) h) := by
  intro i
  refine ⟨(physical_affine A.start).controlled.linearLaw (dirac_second (A.z i)) hh hd ?_,
    System.curve_zero _ _⟩
  exact fun _ ht _ hφ => maxwell_op hd _ (hs.prescribed_allowed hd ht) hφ

theorem tagLaw_project (E : Experiment d) (hz : Compatible μ z) (hh : 0 < h) (ht : 0 ≤ t) :
    tagLaw μ z h (h*t) = E.P.map (fun w => fromAtom μ z h (E.path (localModel μ z h) t w)) := by
  have hp : IsProbabilityMeasure (tagLaw μ z h (h*t)) :=
    (physical μ).curve_prob (μ := Measure.dirac z) h _
  let Z := localModel μ z h
  have hm := (fromAtom_smooth μ z h).continuous
  have hx : Measurable (fun w => fromAtom μ z h (E.path Z t w)) :=
    hm.measurable.comp (E.path_meas Z t)
  have := Measure.isProbabilityMeasure_map_iff hx.aemeasurable |>.mpr E.prob
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : Continuous (fun x => f x) := f.continuous
  have hc : HasCompactSupport (fun x => f x) := f.2
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hf
  have hu := (physical_affine μ).controlled.test_limit (dirac_second z) hh
    (mul_nonneg hh.le ht) hf hc
  have hv := E.convergence ((Z.cylinder t).comp (hf.comp hm))
    (C := B) (fun r => hb _)
  rw [integral_map hx.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_nhds_unique hu (hv.congr fun n => ?_)
  change (∫ w, f (fromAtom μ z h ((localSystem μ z h).sample
    (mesh 1 n) 0 (tick n t) w)) ∂toss d) = pairing
      ((physical μ).law (Measure.dirac z) (mesh h n) (grid (mesh h n) (h*t))) _
  rw [rescaled_tick hh,← hz.project_law hh,pairing,integral_map hm.aemeasurable
    hf.aestronglyMeasurable,← System.sample_law]
  exact (integral_map (iterate_past _ _ _).meas.aemeasurable
    (hf.comp hm).aestronglyMeasurable).symm

variable {A : Cloud ι d}

theorem Cloud.tagged_scaling (E : Experiment d) (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) (ht : 0 ≤ t) (i : ι) :
    E.P.map (fun w => E.flow (physical_affine A.start) (h*t) (w,A.z i)) =
      E.P.map (fun w => fromAtom A.start (A.z i) h
        (E.path (localModel A.start (A.z i) h) t w)) := by
  have hp := mul_nonneg hh.le ht
  rw [Measure.map_congr (E.flow_section (physical_affine A.start) (h*t) (A.z i)),
    E.path_law _ hp]
  exact ((tagged_branches hs hd zero_lt_one).tagged (tagged_branches hs hd hh)
    hs hd i hp).trans (tagLaw_project E (compatible hs hd i) hh ht)

theorem Cloud.tagged_scaled (E : Experiment d) (hs : Standard A.start)
    (hd : 2 ≤ d) (hh : 0 < h) (ht : 0 ≤ t) (i : ι) :
    E.P.map (fun w => toAtom A.start (A.z i) h
      (E.flow (physical_affine A.start) (h*t) (w,A.z i))) =
      E.P.map (E.path (localModel A.start (A.z i) h) t) := by
  have he := congrArg (Measure.map (toAtom A.start (A.z i) h))
    (tagged_scaling E hs hd hh ht i)
  have hm := (toAtom_cont A.start (A.z i) h).measurable
  have h₁ : Measurable (fun w => E.flow (physical_affine A.start) (h*t) (w,A.z i)) :=
    (E.flow_meas _ _).comp (measurable_id.prodMk measurable_const)
  have h₂ : Measurable (fun w => fromAtom A.start (A.z i) h
      (E.path (localModel A.start (A.z i) h) t w)) :=
    (fromAtom_smooth _ _ _).continuous.measurable.comp (E.path_meas _ _)
  rw [Measure.map_map hm h₁,Measure.map_map hm h₂] at he
  simpa only [Function.comp_def,to_from _ _ hh] using he


end
end Landau.Velocity.Atom
