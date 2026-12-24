module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! Abstract finite-dimensional characteristic-function facts used for vector increments. -/

namespace Landau.Velocity.Walk
open MeasureTheory ProbabilityTheory
open WithLp
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem charFun_gaussian_product {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 ≤ v)
    (u : ι → ℝ) :
    (∏ i, charFun (gaussianReal 0 v.toNNReal) (u i)) =
      (Real.exp (-v/2 * ∑ i, u i ^ 2) : ℂ) := by
  have hcoord (i : ι) : charFun (gaussianReal 0 v.toNNReal) (u i) =
      Complex.exp (-(↑v:ℂ)/2 * (↑(u i):ℂ)^2) := by
    rw [charFun_gaussianReal]
    congr 1
    simp
    rw [max_eq_left hv]
    ring
  have hsum : (∑ i, -(↑v:ℂ)/2 * (↑(u i):ℂ)^2) =
      -(↑v:ℂ)/2 * ∑ i, (↑(u i):ℂ)^2 := by
    rw [Finset.mul_sum]
  have hcast : (↑(-v/2 * ∑ i, u i ^ 2) : ℂ) =
      -(↑v:ℂ)/2 * ∑ i, (↑(u i):ℂ)^2 := by
    norm_cast
  calc
    (∏ i, charFun (gaussianReal 0 v.toNNReal) (u i)) =
        ∏ i, Complex.exp (-(↑v:ℂ)/2 * (↑(u i):ℂ)^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hcoord i
    _ = Complex.exp (∑ i, -(↑v:ℂ)/2 * (↑(u i):ℂ)^2) :=
      (Complex.exp_sum Finset.univ _).symm
    _ = Complex.exp (-(↑v:ℂ)/2 * ∑ i, (↑(u i):ℂ)^2) := congrArg Complex.exp hsum
    _ = (Real.exp (-v/2 * ∑ i, u i ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      exact congrArg Complex.exp hcast.symm

theorem measure_eq_pi_of_charFun {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} {ν : Measure (ι → ℝ)}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ u : PiLp 2 (fun _ : ι => ℝ),
      charFun (ν.map (toLp 2)) u = ∏ i, charFun (μ i) (u i)) :
    ν = Measure.pi μ :=
  (charFun_eq_pi_iff (μ := μ) (ν := ν)).mp h

end
end Landau.Velocity.Walk
