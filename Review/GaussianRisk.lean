module
public import Sharp.AxialMix29Risk
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section

/- Use the spatial derivative of the log density directly. The lower
   bounds on the coupled variances may hold almost surely. -/
namespace Landau.Sharp.AxialMix
open MeasureTheory Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {c : ℝ}

private theorem normal_spatial (v x : ℝ) :
    HasDerivAt (normal v) (normal v x * (-x / v)) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).neg.div_const (2*v)).exp).const_mul
    (Real.sqrt (Real.pi * (2*v)))⁻¹)
  rw [show normal v = fun y => (Real.sqrt (Real.pi * (2*v)))⁻¹ *
      Real.exp (-(y^2)/(2*v)) from funext (normal_eq v)]
  convert hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

/-- Differentiation under the mixing law needs no upper bound on the variances. -/
theorem Valid.density_deriv (hv : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : ℝ) : HasDerivAt (density P V) (numerator P V x) x := by
  let C := (|x| + 1) / c * bound c
  have hc := hv.pos
  have hbound : ∀ᵐ w ∂P, ∀ y ∈ Metric.ball x 1,
      ‖normal (V w) y * (-y / V w)‖ ≤ C := by
    refine ae_of_all _ fun w y hy => (hv.term_bound w y).trans ?_
    have hdist : |y - x| < 1 := by simpa [Real.dist_eq] using hy
    have ha : |y| ≤ |x| + 1 := by
      have h := abs_add_le (y-x) x
      rw [sub_add_cancel] at h
      linarith
    have hn := normal_pos (hv.positive w) y
    have hu := normal_bound hc (hv.lower w) y
    rw [Real.norm_eq_abs, abs_of_pos hn] at hu
    exact mul_le_mul (div_le_div_of_nonneg_right ha hc.le) hu hn.le (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball x 1) (x₀ := x) (Metric.ball_mem_nhds x one_pos)
    (F := fun y w => normal (V w) y)
    (F' := fun y w => normal (V w) y * (-y / V w)) (bound := fun _ => C)
    (Eventually.of_forall fun y => (hv.component P y).aestronglyMeasurable)
    (hv.component P x) (hv.term P x).aestronglyMeasurable hbound
    (integrable_const C) (ae_of_all _ fun w y _ => normal_spatial (V w) y)).2

/-- The posterior formula is the actual spatial log derivative. -/
theorem Valid.log_deriv (hv : Valid c V) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : ℝ) : deriv (fun y => Real.log (density P V y)) x = score P V x :=
  ((hv.density_deriv P x).log (hv.density_pos P x).ne').deriv

/-- The density of a mixture in which each Gaussian component is centered. -/
def gaussianMixture (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ w, (Real.sqrt (2 * Real.pi * V w))⁻¹ * Real.exp (-(x^2) / (2 * V w)) ∂P

private theorem mixture_eq (hv : ∀ᵐ w ∂P, c ≤ V w) :
    gaussianMixture P V = density P (fun w => max (V w) c) := by
  funext x
  unfold gaussianMixture density
  apply integral_congr_ae
  filter_upwards [hv] with w hw
  rw [max_eq_left hw, normal_eq, show 2 * Real.pi * V w = Real.pi * (2 * V w) by ring]

/-- Risk bound stated with the explicit densities and their log derivatives. -/
theorem log_derivative_risk [IsProbabilityMeasure P] (hc : 0 < c)
    (hmV : Measurable V) (hmW : Measurable W)
    (hV : ∀ᵐ w ∂P, c ≤ V w) (hW : ∀ᵐ w ∂P, c ≤ W w)
    (hi : Integrable (fun w => (W w - V w)^2) P) :
    let g₁ := gaussianMixture P V
    let g₂ := gaussianMixture P W
    let I := fun x => g₁ x *
      |deriv (fun y => Real.log (g₁ y)) x - deriv (fun y => Real.log (g₂ y)) x|^2
    Integrable I volume ∧
      (∫ x, I x) ≤ (423 / 128) / c^3 * (∫ w, (W w - V w)^2 ∂P) := by
  let U := fun w => max (V w) c
  let T := fun w => max (W w) c
  have hu : Valid c U := ⟨hc, fun _ => le_max_right _ _, hmV.max measurable_const⟩
  have ht : Valid c T := ⟨hc, fun _ => le_max_right _ _, hmW.max measurable_const⟩
  have he : (fun w => (W w - V w)^2) =ᵐ[P] (fun w => (T w - U w)^2) := by
    filter_upwards [hV, hW] with w hv hw
    simp only [U, T, max_eq_left hv, max_eq_left hw]
  dsimp only
  rw [show gaussianMixture P V = density P U from mixture_eq hV,
    show gaussianMixture P W = density P T from mixture_eq hW, integral_congr_ae he]
  simp only [hu.log_deriv P, ht.log_deriv P, sq_abs]
  exact component_risk hu ht (hi.congr he)

#print axioms Valid.log_deriv
#print axioms log_derivative_risk

end
end Landau.Sharp.AxialMix
