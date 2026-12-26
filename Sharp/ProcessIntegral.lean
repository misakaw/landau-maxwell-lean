module
public import Sharp.TimeQuadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}

def unitWave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem finite_test (hX : IsGaussianProcess X P)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂P) = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s, X t; P] = K s t)
    (f : ℝ → ℝ) (n : ℕ) :
    let Y := fun ω => ∑ t ∈ timeNodes n, timeWeight n t * (f t * X t ω)
    AEMeasurable Y P ∧ (∫ ω, unitWave (Y ω) ∂P) =
      (Real.exp (-(∑ s ∈ timeNodes n, timeWeight n s *
        ∑ t ∈ timeNodes n, timeWeight n t * (f s * f t * K s t)) / 2) : ℂ) := by
  intro Y
  let Z := fun t ω => (timeWeight n t * f t) * X t ω
  have hy : HasGaussianLaw Y P := by
    have h := (hX.smul (fun t => timeWeight n t * f t)).hasGaussianLaw_sum
      (I := timeNodes n)
    convert h using 1
    funext ω
    simp [Y, Finset.sum_apply, mul_assoc]
  have hm : (∫ ω, Y ω ∂P) = 0 := by
    unfold Y
    rw [integral_finsetSum _ (fun t _ => (((hX.hasGaussianLaw_eval t).integrable).const_mul
      (f t)).const_mul (timeWeight n t))]
    exact Finset.sum_eq_zero fun t ht => by
      rw [integral_const_mul, integral_const_mul, h0 t (timeNode_mem ht), mul_zero, mul_zero]
  have hv : Var[Y; P] = ∑ s ∈ timeNodes n, timeWeight n s *
        ∑ t ∈ timeNodes n, timeWeight n t * (f s * f t * K s t) := by
    have hz : ∀ t ∈ timeNodes n, MemLp (Z t) 2 P :=
      fun t _ => (hX.hasGaussianLaw_eval t).memLp_two.const_mul _
    rw [show Y = fun ω => ∑ t ∈ timeNodes n, Z t ω by simp [Y,Z,mul_assoc],
      variance_fun_sum' hz]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold Z
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hk s (timeNode_mem hs) t (timeNode_mem ht)]
    ring
  refine ⟨hy.aemeasurable, ?_⟩
  have hc := hy.charFun_map_eq 1
  rw [charFun_apply_real, integral_map hy.aemeasurable (by fun_prop)] at hc
  simp only [Real.inner_apply, one_mul, Complex.ofReal_one, hm, hv, Complex.ofReal_zero, zero_mul,
    zero_sub] at hc
  rw [Complex.ofReal_exp]
  simpa only [unitWave, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div] using hc

/-- Characteristic functional of a continuous centered Gaussian process.
Only individual evaluations are required to be a.e. measurable. -/
theorem process_integral (hX : IsGaussianProcess X P)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂P) = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s, X t; P] = K s t)
    (hK : Continuous (Function.uncurry K)) {f : ℝ → ℝ} (hf : Continuous f) :
    AEMeasurable (fun ω => ∫ t in (0:ℝ)..1, f t * X t ω) P ∧
    (∫ ω, unitWave (∫ t in (0:ℝ)..1, f t * X t ω) ∂P) =
      (Real.exp (-(∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, f s * f t * K s t) / 2) : ℂ) := by
  let Y := fun n ω => ∑ t ∈ timeNodes n, timeWeight n t * (f t * X t ω)
  have hm : ∀ n, AEMeasurable (Y n) P := fun n => (finite_test hX h0 hk f n).1
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop
      (𝓝 (∫ t in (0:ℝ)..1, f t * X t ω)) := by
    filter_upwards [hx] with ω hω
    exact time_limit _ (hf.mul hω)
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm hl, ?_⟩
  have hc : Continuous unitWave := by unfold unitWave; fun_prop
  have hh : Tendsto (fun n => ∫ ω, unitWave (Y n ω) ∂P) atTop
      (𝓝 (∫ ω, unitWave (∫ t in (0:ℝ)..1, f t * X t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hc.measurable.comp_aemeasurable (hm n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · simp [unitWave, Complex.norm_exp]
    filter_upwards [hl] with ω hω
    exact (hc.tendsto _).comp hω
  apply tendsto_nhds_unique hh
  have hd := time_double_limit (fun s t => f s * f t * K s t)
    (((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul hK)
  exact ((Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
    (hd.neg.div_const 2))).congr (fun n => (finite_test hX h0 hk f n).2.symm)

end
end Landau.Sharp
