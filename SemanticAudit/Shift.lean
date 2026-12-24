module

public import SemanticAudit.Reserve
public import SemanticAudit.Parameters

@[expose] public section

/-! Uniqueness of bounded smoothed paths and removal of the auxiliary Gaussian. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ν : Curve d} {M : ℝ → Fin d → ℝ}
  {μ : Measure (Space d)} {φ : Space d → ℝ} {x : Space d} {r s t b C : ℝ}


variable {κ : ℝ} {ξ : Curve d}

def shifted (ξ : Curve d) (κ r s : ℝ) (t : ℝ) :=
  mix (ξ t) (r * shrink κ) (spread κ r s t)

theorem bounded (hξ : LinearLaw M ξ) (hk : 0 < κ) (r : ℝ) (hs : 0 < s) :
    BoundedPath (shifted ξ κ r s) := by
  have hv := fun t ht => spread_pos hk r hs (t := t) ht
  refine ⟨variable_joint hξ _ (fun t _ => (spread_deriv κ r s t).continuousAt.continuousWithinAt)
    hv, ?_, ?_, ?_⟩
  · intro u hu x
    let _ := hξ.prob u hu
    exact (mix_pos x _ (ξ u) (hv u hu)).le
  · intro u hu
    let _ := hξ.prob u hu
    exact mean_mix _ _ (hv u hu)
  · let B := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d
    refine ⟨B, fun u hu x => ?_⟩
    let _ := hξ.prob u hu
    refine (integral_mono (integrable_kernel_right x (r*shrink κ) (ξ u) (hv _ hu))
      (integrable_const B) (fun y => (gauss_bound _ (hv _ hu)).trans ?_)).trans_eq (by simp)
    have ha : s ≤ spread κ r s u :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (lost_nonneg hk hu))
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (by gcongr)

theorem generator_sum {N P : Fin d → ℝ} {c : ℝ}
    (he : ∀ i, N i + c * (1/2) = P i) (φ : Space d → ℝ) (x : Space d) :
    generator (weights N (order d)) φ x +
      c * ((1/2 : ℝ) * ∑ i, D i (D i φ) x) =
      generator (weights P (order d)) φ x := by
  have hs : (∑ i, P i * D i (D i φ) x) =
      (∑ i, N i * D i (D i φ) x) + c * ((1/2 : ℝ) * ∑ i, D i (D i φ) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← he]; ring
  rw [generator, generator, laplace_weights, laplace_weights, hs]
  ring

theorem compare_paths (h : MomentFlow ν) (hk : Reserve (ν 0) κ)
    (hξ : LinearLaw (residual (ν 0) κ) ξ) (he : ξ 0 = start (ν 0) κ)
    (hrs : Rescaling r s) (ht : 0 ≤ t)
    (hpde : Evolves (flowCoeff ν r s) (shifted ξ κ r s)) :
    mix (ν t) r s = mix (ξ t) (r * shrink κ) (spread κ r s t) := by
  refine (h.bounded_path r hrs.2.1).unique (bounded hξ hk.pos r hrs.2.1) h.dim
    h.coeff_continuous (h.allowed hrs) (fun x _ hu => h.density_deriv x hrs hu) hpde ?_ ht
  rw [flowDensity, shifted, he]
  simp only [spread, lost, mul_zero, Real.exp_zero, sub_self, add_zero, initial_convolution hk]

theorem law_limit [IsProbabilityMeasure μ] {ρ : Measure (Space d)}
    [IsProbabilityMeasure ρ] {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 s))
    (hpos : ∀ n, 0 < b n) (hs : 0 < s)
    (he : ∀ n, mix μ (regR n) (regS n) = mix ρ (a n) (b n)) :
    μ = densityMeasure (mix ρ r s) := by
  have hi : IsProbabilityMeasure (densityMeasure (mix ρ r s)) := by
    rw [← densityOf_logMix (μ := ρ) r hs]
    exact prob_logMix _ _ hs
  have hl : Tendsto (mixProb μ) atTop (𝓝 (probOf (densityMeasure (mix ρ r s)))) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro ψ
    change Tendsto (fun n => ∫ x, ψ x ∂densityMeasure (mix μ (regR n) (regS n))) atTop
      (𝓝 (∫ x, ψ x ∂densityMeasure (mix ρ r s)))
    simp_rw [he, fun n => pushTest_pair (μ := ρ) ψ (a n) (hpos n),
      pushTest_pair (μ := ρ) ψ r hs]
    have hm := ((Mean.const (μ := ρ) 1).product (mean_gauss d zero_lt_one)).integrable
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (pushTest_integrable (μ := ρ) ψ (a n) (b n)).aestronglyMeasurable)
      (hm.mul_const ‖ψ‖) ?_ ?_
    · intro n
      refine ae_of_all _ fun z => ?_
      dsimp only [pushTest]
      rw [one_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (gauss_pos _ zero_lt_one)]
      exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (gauss_pos _ zero_lt_one).le
    · refine ae_of_all _ fun z => ?_
      have hp : Continuous (fun p : ℝ × ℝ => pushTest ψ p.1 p.2 z) := by
        unfold pushTest
        exact continuous_const.mul (ψ.continuous.comp (by fun_prop))
      exact (hp.tendsto (r,s)).comp (ha.prodMk_nhds hb)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (mixProb_limit μ) hl)

theorem remove_auxiliary (h : MomentFlow ν) (hk : Reserve (ν 0) κ)
    (hξ : LinearLaw (residual (ν 0) κ) ξ) (he : ξ 0 = start (ν 0) κ)
    (ht : 0 < t) (hpde : ∀ (r s : ℝ), Rescaling r s →
      Evolves (flowCoeff ν r s) (shifted ξ κ r s)) :
    ν t = densityMeasure (mix (ξ t) (shrink κ) (lost κ t)) := by
  let _ := (h.normal t ht.le).prob
  let _ := hξ.prob t ht.le
  refine law_limit (a := fun n => regR n * shrink κ)
    (b := fun n => spread κ (regR n) (regS n) t) ?_ ?_
    (fun n => spread_pos hk.pos _ (rescaling_reg n).2.1 ht.le) (lost_pos hk.pos ht)
    (fun n => compare_paths h hk hξ he (rescaling_reg n) ht.le (hpde _ _ (rescaling_reg n)))
  · simpa only [one_mul] using tendsto_regR.mul_const (shrink κ)
  · simpa only [spread, one_pow, one_mul, zero_add] using
      tendsto_regS.add ((tendsto_regR.pow 2).mul_const (lost κ t))

end
end Landau.Velocity.ArticleFlow
