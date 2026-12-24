module

public import Landau.ScoreDensity

@[expose] public section

/-! The score transforms contragrediently under velocity similarities. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


variable {ρ : Space d → ℝ} {G : VectorField d} {k : ℝ}

namespace Similarity
variable (P : Similarity d)

theorem score_act (hk : 0 < k) (ρ : Space d → ℝ) (G : VectorField d) (x : Space d) :
    weakScore (P.density k ρ) (P.gradient k G) (P.act x) =
      (1/P.factor) • P.L (weakScore ρ G x) := by
  rw [weakScore,P.sqrt_density_act hk,P.gradient_act,weakScore,map_smul,smul_smul,smul_smul]
  congr 1
  have ht := (Real.sqrt_pos.mpr (mul_pos hk P.jac_pos)).ne'
  by_cases hx : sqrtDensity ρ x = 0
  · simp [hx]
  field_simp

theorem score_difference (hk : 0 < k) (ρ : Space d → ℝ) (G : VectorField d) (x y : Space d) :
    tensorForm (P.act x - P.act y)
      (weakScore (P.density k ρ) (P.gradient k G) (P.act x) -
       weakScore (P.density k ρ) (P.gradient k G) (P.act y)) =
      tensorForm (x-y) (weakScore ρ G x - weakScore ρ G y) := by
  rw [P.diff,P.score_act hk,P.score_act hk,← smul_sub,← map_sub,P.tensor_both,
    div_mul_cancel₀ _ P.pos.ne',one_pow,one_mul]

theorem score_collision_image (hk : 0 < k) (ρ : Space d → ℝ) (G : VectorField d) :
    collisionProduction (densityMeasure (P.density k ρ))
      (weakScore (P.density k ρ) (P.gradient k G)) =
      (ENNReal.ofReal k)^2 * collisionProduction (densityMeasure ρ) (weakScore ρ G) := by
  rw [P.density_image hk,collisionProduction,P.image_lintegral]
  simp_rw [P.image_lintegral,P.score_difference hk]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← sq]
  rfl

end Similarity

theorem Density.score_vacuum (h : Density ρ) (hm : mass (densityMeasure ρ) = 0)
    (hg : WeakGradient (sqrtDensity ρ) G) :
    collisionProduction (densityMeasure ρ) (weakScore ρ G) = closedD ρ := by
  let _ := h.finite
  have he : densityMeasure ρ = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    exact (ENNReal.toReal_eq_zero_iff _).mp hm |>.resolve_right (measure_ne_top _ _)
  simp [collisionProduction,closedD,hg.closedF_eq,gradientCost,he,mass]


end
end Landau.Velocity
