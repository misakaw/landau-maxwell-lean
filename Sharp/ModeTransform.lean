module
public import Sharp.NormalPower
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ}

def modeTransform (z w ξ : ℝ) (n : ℕ) (x : ℝ) :=
  Real.exp (-(bridgeScale n * ξ^2 * (x+sineShift z w n)^2)/2)

theorem mode_factor (z w ξ : ℝ) (n : ℕ) :
    ((∫ x, modeTransform z w ξ n x ∂gaussianReal 0 1 : ℝ) : ℂ) =
      sineFactor 1 ((w+2*z)^2) (w^2) ξ n := by
  have hb : sineShift z w n ^ 2 = if Odd (n+1) then (w+2*z)^2 else w^2 := by
    unfold sineShift
    split <;> ring
  unfold modeTransform
  rw [shifted_gaussian _ _ _ (scales_bridge.nonneg n), hb, sineFactor, pow_one,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]

omit [IsProbabilityMeasure P] in
theorem finite_mode_transform (hY : NormalCoeffs Y P) (z w ξ : ℝ) (N : ℕ) :
    ((∫ ω, Real.exp (-(ξ^2 * ∑ n ∈ Finset.range N, modePower z w n (Y n ω))/2) ∂P : ℝ) : ℂ) =
      ∏ n ∈ Finset.range N, sineFactor 1 ((w+2*z)^2) (w^2) ξ n := by
  let F := fun v : Fin N → ℝ => ∏ i, modeTransform z w ξ i.val (v i)
  have hm : Measurable F := by unfold F modeTransform; fun_prop
  have hω (ω : Ω) :
      Real.exp (-(ξ^2 * ∑ n ∈ Finset.range N, modePower z w n (Y n ω))/2) =
        F (coeffVector Y N ω) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => modePower z w n (Y n ω)), Finset.mul_sum,
      ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold modePower modeTransform coeffVector
    congr 1
    ring
  simp_rw [hω]
  rw [← integral_map (hY.measurable N) hm.aestronglyMeasurable, hY.law]
  unfold F
  rw [integral_fintype_prod_eq_prod (fun i : Fin N => modeTransform z w ξ i.val),
    Complex.ofReal_prod, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => mode_factor z w ξ i.val

theorem infinite_mode_transform (hY : NormalCoeffs Y P)
    {z w : ℝ} {E : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, HasSum (fun n => modePower z w n (Y n ω)) (E ω)) (ξ : ℝ) :
    (∫ ω, Real.exp (-(ξ^2 * E ω)/2) ∂P) =
      Real.exp (-spectralCost 1 ((w+2*z)^2) (w^2) ξ) := by
  let S := fun N ω => ∑ n ∈ Finset.range N, modePower z w n (Y n ω)
  have hm (N : ℕ) : Integrable (S N) P :=
    integrable_finsetSum _ fun i _ => (mode_mean hY z w i).1
  have ht : Tendsto (fun N => ∫ ω, Real.exp (-(ξ^2 * S N ω)/2) ∂P)
      atTop (𝓝 (∫ ω, Real.exp (-(ξ^2 * E ω)/2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun N => ?_) (integrable_const _) (fun N => ae_of_all _ fun ω => ?_) ?_
    · have hsm := (hm N).aemeasurable
      exact (Real.measurable_exp.comp_aemeasurable
        ((hsm.const_mul (ξ^2)).neg.div_const 2)).aestronglyMeasurable
    · have hs : 0 ≤ S N ω :=
        Finset.sum_nonneg fun n _ => mul_nonneg (scales_bridge.nonneg n) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    · filter_upwards [he] with ω hω
      exact (Real.continuous_exp.tendsto _).comp
        ((hω.tendsto_sum_nat.const_mul (ξ^2)).neg.div_const 2)
  apply Complex.ofReal_injective
  apply tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp ht)
  exact (sine_product 1 ((w+2*z)^2) (w^2) ξ).tendsto_prod_nat.congr
    fun N => (finite_mode_transform hY z w ξ N).symm

end
end Landau.Sharp
