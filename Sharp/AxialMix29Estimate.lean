module
public import Sharp.AxialMix29Base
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

variable (h : Valid c V)
include h

theorem Valid.positive (w : Ω) : 0 < V w := h.pos.trans_le (h.lower _)

theorem Valid.component (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    Integrable (fun w => normal (V w) x) P := by
  have hm : Measurable (fun w => normal (V w) x) := by
    have hv := h.meas
    simp only [normal_eq]
    fun_prop
  exact (integrable_const (bound c)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun w => normal_bound h.pos (h.lower w) x)

theorem Valid.density_pos (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    0 < density P V x := by
  have hp (w : Ω) := normal_pos (h.positive w) x
  unfold density
  rw [integral_pos_iff_support_of_nonneg (fun w => (hp w).le) (h.component P x),
    show Function.support (fun w => normal (V w) x) = Set.univ from
      Set.eq_univ_of_forall fun w => (hp w).ne',measure_univ]
  exact one_pos

theorem Valid.term_bound (w : Ω) (x : ℝ) :
    ‖normal (V w) x*(-x/V w)‖ ≤ |x|/c*normal (V w) x := by
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_pos (h.positive _),
    abs_of_pos (normal_pos (h.positive w) x),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (abs_nonneg _) h.pos (h.lower _)) (normal_pos (h.positive _) _).le

theorem Valid.term (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    Integrable (fun w => normal (V w) x*(-x/V w)) P := by
  have hm : Measurable (fun w => normal (V w) x*(-x/V w)) := by
    have hv := h.meas
    simp only [normal_eq]
    fun_prop
  exact ((h.component P x).const_mul (|x|/c)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun w => h.term_bound w x)

theorem Valid.score_bound (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    |score P V x| ≤ |x|/c := by
  rw [score,abs_div,abs_of_pos (h.density_pos P x),div_le_iff₀ (h.density_pos P x)]
  unfold numerator density
  rw [← Real.norm_eq_abs,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (h.term P x).norm ((h.component P x).const_mul (|x|/c))
      (fun w => h.term_bound w x))

theorem Valid.density_cont (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (density P V) := by
  apply continuous_of_dominated (bound:=fun _ => bound c)
  · exact fun x => (h.component P x).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun w => normal_bound h.pos (h.lower w) x
  · exact integrable_const _
  · refine ae_of_all _ fun w => ?_
    simp only [normal_eq]
    fun_prop

#print axioms Valid.score_bound
#print axioms Valid.density_cont

end AxialMix
end
end Landau.Sharp
