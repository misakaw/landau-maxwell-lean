module
public import Sharp.KernelPair
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι]

/-- A joint Gaussian law from all finite linear tests, without assuming
independence of the components. -/
theorem normal_pi_test {Y : Ω → ι → ℝ} (hm : AEMeasurable Y P)
    (h : ∀ c : ι → ℝ, (∫ ω, unitWave (∑ i, c i * Y ω i) ∂P) =
      (Real.exp (-(∑ i, (c i)^2)/2) : ℂ)) :
    P.map Y = Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply (charFun_eq_pi_iff (E := fun _ : ι => ℝ)).mp
  intro t
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have he (ω : Ω) : inner ℝ (WithLp.toLp 2 (Y ω)) t = ∑ i, t i * Y ω i := by
    rw [PiLp.inner_apply]
    simp [mul_comm]
  simp only [Function.comp_apply, he]
  change (∫ ω, unitWave (∑ i, t i * Y ω i) ∂P) = _
  rw [h (fun i => t i), Complex.ofReal_exp]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp [Finset.sum_div, neg_div]

def timeCoeffs (X : ℝ → Ω → ℝ) (U : ι → ℝ → ℝ) (ω : Ω) (i : ι) :=
  ∫ t in (0:ℝ)..1, U i t * X t ω

theorem process_normal_pi [DecidableEq ι] {X : ℝ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂P) = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s, X t; P] = pinKernel s t)
    {U : ι → ℝ → ℝ} (hu : ∀ i, Continuous (U i))
    (hd : ∀ i j, kernelPair (U i) (U j) = if i = j then 1 else 0) :
    AEMeasurable (timeCoeffs X U) P ∧
    P.map (timeCoeffs X U) = Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have hc : Continuous (Function.uncurry pinKernel) := by
    unfold Function.uncurry pinKernel
    fun_prop
  have hm : AEMeasurable (timeCoeffs X U) P := aemeasurable_pi_iff.mpr fun i =>
    (process_integral hX hx h0 hk hc (hu i)).1
  refine ⟨hm, normal_pi_test hm ?_⟩
  intro c
  let F := fun t => ∑ i, c i * U i t
  have hf : Continuous F := by unfold F; fun_prop
  rw [← show kernelPair F F = _ from kernelPair_diag hu hd c]
  refine Eq.trans ?_ (process_integral hX hx h0 hk hc hf).2
  apply integral_congr_ae
  filter_upwards [hx] with ω hω
  congr 1
  simp only [F, Finset.sum_mul, mul_assoc, timeCoeffs]
  rw [intervalIntegral.integral_finsetSum (f := fun i t => c i * (U i t * X t ω)) (fun i _ =>
    (continuous_const.mul ((hu i).mul hω)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]


end
end Landau.Sharp
