module
public import Sharp.AxialMix29Lower
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace AxialMix
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular Landau.Velocity.Walk
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c v a b x y : ℝ}

def precision (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :=
  ∫ w, normal (V w) x / V w ∂P

theorem Valid.precision_cont (h : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (precision P V) := by
  refine continuous_of_dominated (F:=fun x w => normal (V w) x / V w)
    (bound:=fun _ => bound c/c) ?_ ?_ (integrable_const _) ?_
  · intro x
    have hv := h.meas
    have hm : Measurable (fun w => normal (V w) x / V w) := by
      simp only [normal_eq]
      fun_prop
    exact hm.aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun w => ?_
    rw [norm_div,Real.norm_eq_abs (V w),abs_of_pos (h.positive _)]
    exact div_le_div₀ (show 0 ≤ bound c by unfold bound; positivity)
      (normal_bound h.pos (h.lower w) x) h.pos (h.lower _)
  refine ae_of_all _ fun w => ?_
  simp only [normal_eq]
  fun_prop

theorem numerator_eq (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :
    numerator P V x = -x*precision P V x := by
  unfold numerator precision
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem Valid.score_cont (h : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (score P V) := by
  unfold score
  simp only [numerator_eq]
  exact (continuous_id.neg.mul (h.precision_cont P)).div
    (h.density_cont P) (fun x => (h.density_pos P x).ne')

theorem score_le [IsProbabilityMeasure P] {b : ℝ}
    (hv : Valid c V) (hw : Valid b W) (he : density P V = density P W) (x : ℝ) :
    score P V x ≤ score P W x := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ((hw.score_cont P).tendsto x).comp
    (show Tendsto (fun t : ℝ => x+t) (𝓝[>] 0) (𝓝 x) by
      simpa only [add_zero] using ht.const_add x)
  have hl : Tendsto (fun t : ℝ => score P W (x+t)+t/(2*c)+t/(2*b)) (𝓝[>] 0)
      (𝓝 (score P W x)) := by
    simpa only [Function.comp_def,zero_div,add_zero] using (hh.add (ht.div_const (2*c))).add (ht.div_const (2*b))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have ha := hv.lower_log P x t
  have hb := hw.lower_log P (x+t) (-t)
  rw [he] at ha
  rw [add_neg_cancel_right] at hb
  apply le_of_mul_le_mul_left _ (show 0 < t from h)
  linear_combination ha + hb

theorem score_eq [IsProbabilityMeasure P] {b : ℝ}
    (hv : Valid c V) (hw : Valid b W) (he : density P V = density P W) :
    score P V = score P W :=
  funext fun x => le_antisymm (score_le hv hw he x) (score_le hw hv he.symm x)

#print axioms score_eq

end AxialMix
end
end Landau.Sharp
