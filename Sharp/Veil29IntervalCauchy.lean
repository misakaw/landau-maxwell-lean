module
public import Sharp.Veil29MixturePointwiseBound
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Cauchy on the unit interval, proved by nonnegativity of the variance. -/
theorem interval_unit_integral_sq_le (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ t in (0:ℝ)..1, g t)^2 ≤ ∫ t in (0:ℝ)..1, (g t)^2 := by
  let m : ℝ := ∫ t in (0:ℝ)..1, g t
  have hgi : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  have hg2 : IntervalIntegrable (fun t => (g t)^2) volume 0 1 := by
    apply (hg.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hvar : 0 ≤ ∫ t in (0:ℝ)..1, (g t - m)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht => sq_nonneg _)
  have hvarEq : (∫ t in (0:ℝ)..1, (g t - m)^2) =
      (∫ t in (0:ℝ)..1, (g t)^2) - m^2 := by
    calc
      (∫ t in (0:ℝ)..1, (g t - m)^2) =
          ∫ t in (0:ℝ)..1, ((g t)^2 - (2*m)*g t + m^2) := by
            apply intervalIntegral.integral_congr
            intro t ht
            ring
      _ = (∫ t in (0:ℝ)..1, (g t)^2) -
          (∫ t in (0:ℝ)..1, (2*m)*g t) +
          ∫ t in (0:ℝ)..1, (fun _ : ℝ => m^2) t := by
            rw [intervalIntegral.integral_add
              (hg2.sub (hgi.const_mul (2*m)))
              (intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1))]
            rw [intervalIntegral.integral_sub hg2 (hgi.const_mul (2*m))]
      _ = (∫ t in (0:ℝ)..1, (g t)^2) - m^2 := by
        simp [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, m]
        ring
  rw [hvarEq] at hvar
  dsimp [m] at hvar
  linarith

/-- FTC followed by unit-interval Cauchy controls an endpoint value by the
square integral of its derivative. -/
theorem interval_endpoint_sq_le_deriv_integral
    (f g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hf1 : f 1 = 0) :
    (f 0)^2 ≤ ∫ t in (0:ℝ)..1, (g t)^2 := by
  have hint : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable_of_Icc (by norm_num)
  have hderiv' : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact hderiv t ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint
  have hC := interval_unit_integral_sq_le g hg
  rw [hFTC, hf1] at hC
  nlinarith

end Veil29
end
end Landau.Sharp
