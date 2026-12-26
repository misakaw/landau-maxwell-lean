module
public import Sharp.LineLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped NNReal
open ProbabilityTheory

/-- The characteristic factor of sine mode j = n+1. Here r is the
squared norm of w+2z, and l is the squared norm of w. -/
def sineFactor (q : ℕ) (r l ξ : ℝ) (n : ℕ) : ℂ :=
  ((Real.sqrt (1+bridgeScale n*ξ^2) : ℝ) : ℂ)⁻¹ ^ q *
    Complex.exp ((((if Odd (n+1) then r else l) *
      ((1+bridgeScale n * ξ^2)⁻¹ - 1) / 2 : ℝ) : ℂ))

theorem sine_exp (q : ℕ) (r l ξ : ℝ) (n : ℕ) :
    sineFactor q r l ξ n = Complex.exp
      ((-(q * centralTerm (bridgeScale n) ξ + r * jumpTerm (oddScales n) ξ +
        l * jumpTerm (evenScales n) ξ) : ℝ) : ℂ) := by
  have hp := scales_bridge.nonneg n
  have hne : (1 + bridgeScale n * ξ^2) ≠ 0 := by positivity
  have ha : (1+bridgeScale n * ξ^2)⁻¹ - 1 = -2 * jumpTerm (bridgeScale n) ξ := by
    unfold jumpTerm
    field_simp
    ring
  rw [sineFactor, central_factor hp, ← Complex.exp_natCast_mul, ← Complex.exp_add, ha]
  congr 1
  have hz : jumpTerm 0 ξ = 0 := by simp [jumpTerm]
  unfold oddScales evenScales
  rcases Nat.even_or_odd (n+1) with h | h
  · simp only [ite_eq_right (Nat.not_odd_iff_even.mpr h), ite_eq_left h, hz]
    push_cast
    ring
  · simp only [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h), hz]
    push_cast
    ring

theorem sine_product (q : ℕ) (r l ξ : ℝ) :
    HasProd (sineFactor q r l ξ) (Real.exp (-spectralCost q r l ξ) : ℂ) := by
  have hc := (central_summable scales_bridge ξ).hasSum.mul_left (q:ℝ)
  have ho := (jump_summable scales_odd ξ).hasSum.mul_left r
  have he := (jump_summable scales_even ξ).hasSum.mul_left l
  rw [Complex.ofReal_exp]
  have hp := (Complex.hasSum_ofReal.mpr ((hc.add ho).add he).neg).cexp
  convert hp using 1
  · exact funext (sine_exp q r l ξ)
  · rfl

def spectralDensity (μ : ℝ → ℝ → Measure ℝ) (c : ℝ≥0) :=
  smoothedLine μ (gaussianPDFReal 0 c)

theorem spectral_product {q : ℕ} {μ : ℝ → ℝ → Measure ℝ} (h : SpectralFamily q μ)
    {c : ℝ≥0} (hc : c ≠ 0) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) (ξ : ℝ) :
    charFun (lineLaw (spectralDensity μ c r l)) ξ =
      Complex.exp (-(c:ℂ)*ξ^2/2) * ∏' n, sineFactor q r l ξ n := by
  have := h.prob r l
  unfold spectralDensity smoothedLine
  rw [gaussian_conv hc, charFun_conv, h.formula, max_eq_left hr, max_eq_left hl,
    charFun_gaussianReal, (sine_product q r l ξ).tprod_eq, mul_comm]
  simp [neg_div]


end
end Landau.Sharp
