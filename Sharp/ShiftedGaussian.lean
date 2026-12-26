module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem shifted_gaussian (τ ξ b : ℝ) (ht : 0 ≤ τ) :
    (∫ x : ℝ, Real.exp (-(τ * ξ^2 * (x+b)^2)/2) ∂gaussianReal 0 1) =
      (Real.sqrt (1+τ*ξ^2))⁻¹ *
        Real.exp (b^2 * ((1+τ*ξ^2)⁻¹ - 1)/2) := by
  let q : ℝ := 1 + τ * ξ ^ 2
  let a : ℝ := q / 2
  let d : ℝ := τ * ξ ^ 2 * b / q
  let c : ℝ := b ^ 2 * (q⁻¹ - 1) / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq0 : 0 ≤ q := hq.le
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hmul (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (-(τ * ξ^2 * (x+b)^2)/2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp c *
          Real.exp (-a * (x+d)^2) := by
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
    have hexp : -x^2 / 2 + -(τ * ξ^2 * (x+b)^2) / 2 =
        c + -a * (x+d)^2 := by
      dsimp [a, d, c, q]
      field_simp
      ring_nf
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / 2) *
          Real.exp (-(τ * ξ^2 * (x+b)^2)/2) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-x^2 / 2 + -(τ * ξ^2 * (x+b)^2)/2) := by
              calc
                _ = (Real.sqrt (2 * Real.pi))⁻¹ *
                    (Real.exp (-x^2/2) * Real.exp (-(τ * ξ^2 * (x+b)^2)/2)) := by ring
                _ = _ := congrArg ((Real.sqrt (2 * Real.pi))⁻¹ * ·)
                  (Real.exp_add _ _).symm
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c + -a * (x+d)^2) := by rw [hexp]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp c *
          Real.exp (-a * (x+d)^2) := by
            calc
              _ = (Real.sqrt (2 * Real.pi))⁻¹ *
                  (Real.exp c * Real.exp (-a * (x+d)^2)) :=
                    congrArg ((Real.sqrt (2 * Real.pi))⁻¹ * ·) (Real.exp_add _ _)
              _ = _ := by ring
  simp_rw [hmul]
  rw [integral_const_mul]
  rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-a * x^2)) d,
    integral_gaussian]
  rw [show Real.sqrt (Real.pi / a) = Real.sqrt (2 * Real.pi) / Real.sqrt q by
    dsimp [a]
    rw [show Real.pi / (q / 2) = (2 * Real.pi) / q by field_simp]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    ]
  dsimp [c, q]
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hsq : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  field_simp

end
end Landau.Sharp
