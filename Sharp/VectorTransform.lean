module
public import Sharp.StatsIndependence
public import Sharp.VarianceMixture
public import Mathlib.Probability.Independence.Integration
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def totalPin {q : ℕ} {Ω : Type*} (B : Fin q → ℝ≥0 → Ω → ℝ) (z w : Space q) (ω : Ω) :=
  ∑ i, pinEnergy (realPin (B i)) (z i) (w i) ω

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem totalPin_ae (hB : ∀ i, IsBrownianReal (B i) P) (z w : Space q) :
    AEMeasurable (totalPin B z w) P := by
  unfold totalPin
  apply Finset.aemeasurable_fun_sum
  intro i _
  exact (brownian_energy_bound (hB i) _ _).1.aemeasurable

omit [MeasurableSpace Ω] in
theorem totalPin_nonneg (B : Fin q → ℝ≥0 → Ω → ℝ) (z w : Space q) (ω : Ω) :
    0 ≤ totalPin B z w ω := by
  apply Finset.sum_nonneg
  intro i _
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _

omit [IsProbabilityMeasure P] in
theorem pin_indep
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (z w : Space q) :
    iIndepFun (fun i => pinEnergy (realPin (B i)) (z i) (w i)) P := by
  let g := fun i : Fin q => fun p : (ℝ × ℝ) × ℝ => evalStats (w i) p.1
  have he := (stats_pairs hB hi z).comp g (by intro i; unfold g evalStats; fun_prop)
  refine iIndepFun.congr ?_ he
  intro i
  filter_upwards [pin_paths (hB i)] with ω hω
  exact eval_bridgeStats hω (z i) (w i)

theorem brownian_vector_transform
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (z w : Space q) (ξ : ℝ) :
    (∫ ω, Real.exp (-(ξ^2 * totalPin B z w ω)/2) ∂P) =
      Real.exp (-spectralCost q (r2 (w+(2:ℝ) • z)) (r2 w) ξ) := by
  have he (ω : Ω) : Real.exp (-(ξ^2 * totalPin B z w ω)/2) =
      ∏ i, Real.exp (-(ξ^2 * pinEnergy (realPin (B i)) (z i) (w i) ω)/2) := by
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  simp_rw [he]
  rw [(pin_indep hB hi z w).integral_fun_prod_comp
    (f := fun _ x => Real.exp (-(ξ^2 * x)/2))
    (fun i => (brownian_energy_bound (hB i) _ _).1.aemeasurable)
    (by intro i; fun_prop)]
  simp_rw [fun i => brownian_energy_transform (hB i) (z i) (w i) ξ]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  simp [spectralCost, r2, Finset.sum_add_distrib, Finset.sum_mul]

def bridgeMixture (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ) (c : ℝ≥0)
    (z w : Space q) : Measure ℝ := varianceMix P (totalPin B z w) c

theorem bridge_sine_law
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z w : Space q) :
    SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (bridgeMixture P B c z w) := by
  have h := varianceMix_char (totalPin_ae hB z w)
    (ae_of_all _ (totalPin_nonneg B z w)) c
  refine ⟨h.1, fun ξ => ?_⟩
  rw [bridgeMixture, h.2, brownian_vector_transform hB hi, (sine_product _ _ _ _).tprod_eq]

theorem bridge_endpoint_radial
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0)
    {x y : Space q} (hxy : r2 x ≤ r2 y) :
    endpointAverage (bridgeMixture P B c) x ≤ endpointAverage (bridgeMixture P B c) y :=
  endpoint_radial hc (fun z => ae_of_all _ (bridge_sine_law hB hi c z)) hxy

end
end Landau.Sharp
