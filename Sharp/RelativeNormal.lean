module
public import Sharp.RelativeShift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem rel_normal {f : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hf : EntropyDensity f) (hi : Integrable f volume)
    (hu : (∫ x, f x) = 1) (hh : Integrable (fun x => x^2*f x) volume) :
    Integrable (relCell f (gaussianPDFReal 0 v)) volume ∧
    (∫ x, relCell f (gaussianPDFReal 0 v) x) =
      -lineEntropy f + (Real.log (2*Real.pi) + Real.log (v:ℝ))/2 +
        (∫ x, x^2*f x)/(2*v) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let C := (Real.log (2*Real.pi) + Real.log (v:ℝ))/2
  have he : relCell f (gaussianPDFReal 0 v) =
      fun x => lineEnergy f x + f x*C + (x^2*f x)/(2*v) := by
    funext x
    unfold relCell lineEnergy gaussianPDFReal C
    rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_sqrt (by positivity),Real.log_mul (by positivity) hv'.ne',
      Real.log_exp,sub_zero]
    ring
  rw [he]
  have hc := hi.mul_const C
  have hd := hh.div_const (2*(v:ℝ))
  refine ⟨(hf.finite.add hc).add hd,?_⟩
  have hh₁ : Integrable (fun x => lineEnergy f x + f x*C) volume := hf.finite.add hc
  rw [integral_add hh₁ hd, integral_add hf.finite hc, integral_mul_const,
    integral_div,hu,one_mul,lineEntropy,neg_neg]
theorem gain_lower {x u v t H J b : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hx : x ≤ u)
    (h : -J + (b + Real.log (v+t))/2 + (x+t)/(2*(v+t)) ≤
      -H + (b + Real.log v)/2 + x/(2*v)) :
    Real.log (v+t) - Real.log v + (v-u)*(t/(v*(v+t))) ≤ 2*(J-H) := by
  have he : (v-x)*(t/(v*(v+t))) = 2*((x+t)/(2*(v+t))-x/(2*v)) := by
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left hx v)
    (by positivity : 0 ≤ t/(v*(v+t)))
  linarith only [h,he,hh]

end
end Landau.Sharp
