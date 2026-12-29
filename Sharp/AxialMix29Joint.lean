module
public import Sharp.AxialMix29Estimate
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

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → Ω → ℝ} {u : X → ℝ}

theorem measurable_density (P : Measure Ω) [SFinite P]
    (hf : Measurable (Function.uncurry F)) (hu : Measurable u) :
    Measurable (fun x => density P (F x) (u x)) := by
  have h₀ : Measurable (fun a : X × Ω => F a.1 a.2) := hf
  have hm : Measurable (fun a : X × Ω => normal (F a.1 a.2) (u a.1)) := by
    simp only [normal_eq]
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_score (P : Measure Ω) [SFinite P]
    (hf : Measurable (Function.uncurry F)) (hu : Measurable u) :
    Measurable (fun x => score P (F x) (u x)) := by
  have h₀ : Measurable (fun a : X × Ω => F a.1 a.2) := hf
  have hm : Measurable (fun a : X × Ω => normal (F a.1 a.2) (u a.1)*(-u a.1/F a.1 a.2)) := by
    simp only [normal_eq]
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div (measurable_density P hf hu)

theorem score_lp (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable (Function.uncurry F)) (hv : ∀ x, Valid c (F x))
    (hu : Measurable u) (hl : MemLp u 2 ν) :
    MemLp (fun x => score P (F x) (u x)) 2 ν := by
  apply (memLp_two_iff_integrable_sq (measurable_score P hf hu).aestronglyMeasurable).mpr
  refine (hl.integrable_sq.div_const (c^2)).mono'
    ((measurable_score P hf hu).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb := (hv x).score_bound P (u x)
  simpa only [div_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

#print axioms measurable_score
#print axioms score_lp

end AxialMix
end
end Landau.Sharp
