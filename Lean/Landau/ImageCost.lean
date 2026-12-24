module

public import Landau.ImageGradient

@[expose] public section

/-! Exact mass-squared scaling of the closed functionals, also at infinity. -/

namespace Landau.Velocity.Similarity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (P : Similarity d) {k : ℝ} {ρ : Space d → ℝ}

theorem tensor_gradient (hk : 0 < k) (G : VectorField d) (x y : Space d) :
    tensorForm (P.act x - P.act y) (P.gradient k G (P.act x)) =
      (k * P.jac) * tensorForm (x-y) (G x) := by
  rw [P.diff,P.gradient_act,P.tensor_both,div_mul_cancel₀ _ P.pos.ne',
    Real.sq_sqrt (mul_pos hk P.jac_pos).le]

theorem inner_cost_image (hk : 0 < k) (μ : Measure (Space d)) (G : VectorField d) (x : Space d) :
    (∫⁻ z, ENNReal.ofReal (tensorForm (P.act x-z) (P.gradient k G (P.act x))) ∂P.image k μ) =
    ENNReal.ofReal P.jac * (ENNReal.ofReal k)^2 *
      ∫⁻ y, ENNReal.ofReal (tensorForm (x-y) (G x)) ∂μ := by
  rw [P.image_lintegral]
  simp_rw [P.tensor_gradient hk,ENNReal.ofReal_mul (mul_pos hk P.jac_pos).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hk.le]
  ring

theorem cost_image (hk : 0 < k) (μ : Measure (Space d)) (G : VectorField d) :
    gradientCost (P.image k μ) (P.gradient k G) = (ENNReal.ofReal k)^2 * gradientCost μ G := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr P.jac_pos).ne' ENNReal.ofReal_ne_top).mp
  unfold gradientCost
  rw [← P.lintegral_comp]
  simp_rw [P.inner_cost_image hk]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),mul_assoc]

theorem has_gradient_image_iff (hk : 0 < k) (h : Density ρ) :
    (∃ H, WeakGradient (sqrtDensity (P.density k ρ)) H) ↔
    ∃ G, WeakGradient (sqrtDensity ρ) G := by
  constructor
  · rintro ⟨H,hH⟩
    have hi := P.symm.gradient_weak (inv_pos.mpr hk) (P.density_valid hk h) hH
    rw [P.density_symm hk] at hi
    exact ⟨_,hi⟩
  · rintro ⟨G,hG⟩
    exact ⟨_,P.gradient_weak hk h hG⟩

theorem closedF_image (hk : 0 < k) (h : Density ρ) :
    closedF (P.density k ρ) = (ENNReal.ofReal k)^2 * closedF ρ := by
  by_cases hex : ∃ G, WeakGradient (sqrtDensity ρ) G
  · obtain ⟨G,hg⟩ := hex
    rw [(P.gradient_weak hk h hg).closedF_eq,hg.closedF_eq,P.density_image hk,
      P.cost_image hk,mul_left_comm]
  · have hn := mt (P.has_gradient_image_iff hk h).mp hex
    rw [closedF_of_no_gradient hn,closedF_of_no_gradient hex,
      ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hk).ne')]

theorem closedD_image (hk : 0 < k) (h : Density ρ) :
    closedD (P.density k ρ) = (ENNReal.ofReal k)^2 * closedD ρ := by
  rw [closedD,closedD,P.closedF_image hk h,P.density_mass hk,
    ENNReal.mul_sub (fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_pow hk.le,← ENNReal.ofReal_mul (sq_nonneg k)]
  congr 2
  ring

end
end Landau.Velocity.Similarity
