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

theorem normal_law (hv : 0 < v) :
    (gaussianReal 0 1).map (fun x => Real.sqrt v*x) = lineLaw (normal v) := by
  have he : (gaussianReal 0 1).map (fun x => Real.sqrt v*x) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq ((Real.sq_sqrt hv.le).trans (Real.coe_toNNReal v hv.le).symm)
  have hn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hh : normal v = gaussianPDFReal 0 v.toNNReal := by
    funext x
    rw [← normal_pdf,Real.coe_toNNReal v hv.le]
  rw [he,gaussianReal_of_var_ne_zero _ hn,hh]
  rfl

theorem Valid.map (h : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P] :
    (P.prod (gaussianReal 0 1)).map (fun u => Real.sqrt (V u.1)*u.2) =
      lineLaw (density P V) := by
  have hm := h.meas
  have hs : Measurable (fun u : Ω × ℝ => Real.sqrt (V u.1)*u.2) := by fun_prop
  have hi : Measurable (fun u : Ω × ℝ => ENNReal.ofReal (normal (V u.1) u.2)) := by
    simp only [normal_eq]
    fun_prop
  refine Measure.ext fun s hset => ?_
  have he (w : Ω) : gaussianReal 0 1 ((fun y => Real.sqrt (V w)*y) ⁻¹' s) =
      ∫⁻ y in s, ENNReal.ofReal (normal (V w) y) := by
    rw [← Measure.map_apply (show Measurable (fun y : ℝ => Real.sqrt (V w)*y) by fun_prop) hset,
      normal_law (h.positive w),lineLaw,withDensity_apply _ hset]
  rw [Measure.map_apply hs hset,Measure.prod_apply (hs hset),lineLaw,withDensity_apply _ hset]
  change (∫⁻ w, gaussianReal 0 1 ((fun y => Real.sqrt (V w)*y) ⁻¹' s) ∂P) = _
  simp_rw [he]
  rw [lintegral_lintegral_swap hi.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (h.component P x)
    (ae_of_all _ fun w => (normal_pos (h.positive w) x).le)).symm

theorem Valid.variance_law (h : Valid c V) [IsProbabilityMeasure P]
    (A : Ω → ℝ) (s : ℝ≥0) (he : ∀ᵐ w ∂P, V w = (s:ℝ)+A w) :
    varianceMix P A s = lineLaw (density P V) := by
  rw [← h.map P]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with u hu
  exact congrArg (fun a : ℝ => Real.sqrt a*u.2) hu.symm

#print axioms Valid.variance_law

end AxialMix
end
end Landau.Sharp
