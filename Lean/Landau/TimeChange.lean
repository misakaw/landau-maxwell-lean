module

public import Landau.DrivingNoise
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section

/-! Brownian scaling as a statement about entire path distributions,
including the change of filtration. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


open scoped NNReal

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F G : Filtration ℝ m} {B C : Axis d → ℝ → Ω → ℝ} {c : ℝ}

abbrev NoisePaths (d : ℕ) := Axis d → ℝ≥0 → ℝ

def traceNoise (B : Axis d → ℝ → Ω → ℝ) (w : Ω) : NoisePaths d :=
  fun a t => B a t w

def accelerated (B : Axis d → ℝ → Ω → ℝ) (c : ℝ) (a : Axis d) (t : ℝ) (w : Ω) :=
  (Real.sqrt c)⁻¹ * B a (c*t) w

def acceleratedInfo (F : Filtration ℝ m) (hc : 0 < c) : Filtration ℝ m where
  seq t := F (c*t)
  mono' := fun _ _ h => F.mono (mul_le_mul_of_nonneg_left h hc.le)
  le' _ := F.le _

theorem StandardDrivers.trace_meas (h : StandardDrivers P F B) :
    Measurable (traceNoise B) :=
  Measurable.of_eval fun a => Measurable.of_eval fun _ => (h.adapted a).measurable

theorem StandardDrivers.trace_law [IsProbabilityMeasure P] (h : StandardDrivers P F B)
    (k : StandardDrivers P G C) : P.map (traceNoise B) = P.map (traceNoise C) := by
  have hh (a : Axis d) : Measurable (fun w => fun t : ℝ≥0 => B a t w) :=
    Measurable.of_eval fun _ => (h.adapted a).measurable
  have hk (a : Axis d) : Measurable (fun w => fun t : ℝ≥0 => C a t w) :=
    Measurable.of_eval fun _ => (k.adapted a).measurable
  unfold traceNoise
  rw [h.independent.map_fun_eq_pi_map (fun i => (hh i).aemeasurable),
    k.independent.map_fun_eq_pi_map (fun i => (hk i).aemeasurable)]
  refine congrArg Measure.pi (funext fun a => ?_)
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (X := fun t : ℝ≥0 => B a t) (Y := fun t : ℝ≥0 => C a t)
    (hh a).aemeasurable (hk a).aemeasurable).mpr
  exact fun I => ((h.standard a).hasLaw I).map_eq.trans ((k.standard a).hasLaw I).map_eq.symm

theorem joint_increments [IsProbabilityMeasure P]
    (ha : ∀ a, Adapted F (B a))
    (hb : ∀ a, IsBrownianReal (fun t : ℝ≥0 => B a t) P)
    (hi : iIndepFun (fun a w => fun t : ℝ≥0 => B a t w) P)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    P.map (brownStep B s t) = Measure.pi (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal) := by
  let u : ℝ≥0 := ⟨s,hs⟩
  let v : ℝ≥0 := ⟨t,hs.trans hst⟩
  have h : iIndepFun (fun a w => B a t w - B a s w) P :=
    hi.comp (fun _ p => p v - p u) fun _ => (measurable_pi_apply v).sub (measurable_pi_apply u)
  have he : nnDist (v:ℝ) (u:ℝ) = (t-s).toNNReal := by
    apply NNReal.eq
    rw [coe_nnDist,Real.dist_eq,Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
    exact abs_of_nonneg (sub_nonneg.mpr hst)
  unfold brownStep
  refine (h.map_fun_eq_pi_map (fun i => ((ha i).measurable.sub (ha i).measurable).aemeasurable)).trans ?_
  refine congrArg Measure.pi (funext fun a => ?_)
  rw [← he]
  exact ((hb a).hasLaw_sub v u).map_eq

theorem StandardDrivers.speed [IsProbabilityMeasure P] (h : StandardDrivers P F B)
    (hc : 0 < c) : StandardDrivers P (acceleratedInfo F hc) (accelerated B c) := by
  let q : ℝ≥0 := ⟨c,hc.le⟩
  have hq : q ≠ 0 := ne_of_gt (show (0:ℝ≥0) < q from hc)
  have ha : ∀ a, Adapted (acceleratedInfo F hc) (accelerated B c a) :=
    fun a t => measurable_const.mul (h.adapted a (c*t))
  have hb (a : Axis d) : IsBrownianReal (fun t : ℝ≥0 => accelerated B c a t) P :=
    (h.standard a).smul hq
  have hi : iIndepFun (fun a w => fun t : ℝ≥0 => accelerated B c a t w) P :=
    h.independent.comp (fun _ p t => (Real.sqrt c)⁻¹ * p (q*t))
      (fun _ => Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply _))
  refine ⟨ha,?_,?_,hb,?_,hi,fun _ _ => joint_increments ha hb hi,?_⟩
  · intro a w
    exact continuousOn_const.mul ((h.paths a w).comp
      (continuousOn_const.mul continuousOn_id) (fun t ht => mul_nonneg hc.le ht))
  · filter_upwards [h.zero] with w hw a
    simp [accelerated,hw]
  · intro u hu
    have he : projection (accelerated B c) u = fun t : ℝ≥0 => fun w =>
        (Real.sqrt c)⁻¹ * projection B u (q*t) w := by
      funext t w
      simp only [projection,accelerated,NNReal.coe_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [he]
    exact (h.directions u hu).smul hq
  · intro s t hs hst
    apply indep_of_indep_of_le_left (h.past (c*s) (c*t) (mul_nonneg hc.le hs)
      (mul_le_mul_of_nonneg_left hst hc.le))
    let f : (Axis d → ℝ) → Axis d → ℝ := fun x a => (Real.sqrt c)⁻¹ * x a
    have hm : Measurable f := Measurable.of_eval fun _ =>
      measurable_const.mul (measurable_pi_apply _)
    have he : brownStep (accelerated B c) s t = f ∘ brownStep B (c*s) (c*t) := by
      funext w a
      simp only [f,Function.comp_apply,brownStep,accelerated,mul_sub]
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le

end
end Landau.Velocity.Walk
