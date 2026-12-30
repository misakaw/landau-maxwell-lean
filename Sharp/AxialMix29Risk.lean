module
public import Sharp.AxialMix29Square
public import Sharp.Veil29MeasureRootEndpoint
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
open Veil29 (jointScaleDensity jointScaleScore jointScale_root_score_endpoint_integral_bound)

/-- Score risk for two coupled mixtures of centered Gaussian components.
Only the variance difference needs a finite second moment. -/
theorem component_risk [IsProbabilityMeasure P] (hv : Valid c V) (hw : Valid c W)
    (hi : Integrable (fun o => (W o-V o)^2) P) :
    Integrable (error P V W) volume ∧ (∫ x, error P V W x) ≤
      (423 / 128)/c^3*(∫ o, (W o-V o)^2 ∂P) := by
  have hc := hv.pos
  have hh := root_int hv hw hi
  obtain ⟨hm,he⟩ := jointScale_root_score_endpoint_integral_bound
    (μ:=P) (root V) (root W) c hc (fun o => Real.sqrt_le_sqrt (hv.lower o))
    (fun o => Real.sqrt_le_sqrt (hw.lower o)) hv.meas.sqrt hw.meas.sqrt hh
  let f := fun x => jointScaleDensity P (root V) (root W) 0 x *
    (jointScaleScore P (root V) (root W) 0 x-jointScaleScore P (root W) (root W) 0 x)^2
  have hf : error P V W = f ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    funext x
    change _ = f (embed x)
    rw [error]
    simp only [f,hv.density_zero,hv.score_zero,hw.score_zero]
  rw [hf]
  refine ⟨unique_axis.integrable_comp_of_integrable hm,?_⟩
  rw [Function.comp_def,unique_axis.integral_comp' f]
  refine he.trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((hh.div_const (c^2)).mul_const (423 / 32))
    (hi.const_mul ((423 / 128)/c^3)) fun o => ?_
  calc
    _ ≤ ((W o-V o)^2/(4*c))/c^2*(423 / 32) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (root_bound hv hw o) (sq_nonneg _)) (by norm_num)
    _ = _ := by field_simp; ring

/-- The bound used in the zero-width comparison follows by rounding up. -/
theorem risk [IsProbabilityMeasure P] (hv : Valid c V) (hw : Valid c W)
    (hi : Integrable (fun o => (W o-V o)^2) P) :
    Integrable (error P V W) volume ∧ (∫ x, error P V W x) ≤
      (10/3)/c^3*(∫ o, (W o-V o)^2 ∂P) := by
  obtain ⟨hint, hbound⟩ := component_risk hv hw hi
  have hc := hv.pos
  exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num : (423 / 128 : ℝ) ≤ 10 / 3) (by positivity))
    (integral_nonneg fun _ => sq_nonneg _))⟩

#print axioms component_risk
#print axioms risk

end AxialMix
end
end Landau.Sharp
