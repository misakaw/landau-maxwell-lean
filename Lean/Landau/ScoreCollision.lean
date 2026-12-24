module

public import Landau.ScoreImage
public import Landau.Isotropic
public import Landau.ZeroLevel

@[expose] public section

/-! Formula (2) equals the logarithmic-score collision integral whenever the
closed cost is finite, including vacuum and arbitrary positive mass. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


variable {ρ : Space d → ℝ} {G : VectorField d}

theorem Density.score_in_frame (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) (hf : closedF ρ ≠ ⊤) (hg : WeakGradient (sqrtDensity ρ) G) :
    collisionProduction (densityMeasure ρ) (weakScore ρ G) = closedD ρ := by
  have hi : gradientCost (densityMeasure ρ) G ≠ ⊤ :=
    fun he => hf (by rw [hg.closedF_eq,he,ENNReal.mul_top (by norm_num)])
  have hm := hs.component_mem hd (density_ac ρ) hg hi
  exact h.score_standard hs hd hg hm (hg.zero_level h.sqrt_mem
    (fun i => hm (.inl i)) (fun x => Real.sqrt_nonneg _))

theorem Density.collision_eq (h : Density ρ) (hd : 2 ≤ d)
    (h₂ : SecondMoments (densityMeasure ρ)) (hf : closedF ρ ≠ ⊤)
    (hg : WeakGradient (sqrtDensity ρ) G) :
    collisionProduction (densityMeasure ρ) (weakScore ρ G) = closedD ρ := by
  have hn : 0 ≤ mass (densityMeasure ρ) := ENNReal.toReal_nonneg
  rcases hn.eq_or_lt with hz|hm
  · exact h.score_vacuum hz.symm hg
  obtain ⟨P,hs⟩ := h.normalization hd h₂ hm
  have hk := inv_pos.mpr hm
  have hs' : Standard (densityMeasure (P.density (mass (densityMeasure ρ))⁻¹ ρ)) := by
    rwa [P.density_image hk]
  have hf' : closedF (P.density (mass (densityMeasure ρ))⁻¹ ρ) ≠ ⊤ := by
    rw [P.closedF_image hk h]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hf
  have he := (P.density_valid hk h).score_in_frame hs' hd hf' (P.gradient_weak hk h hg)
  rw [P.score_collision_image hk,P.closedD_image hk h] at he
  exact (ENNReal.mul_right_inj (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hk).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp he

theorem Density.classical_collision_eq {u : Space d → ℝ} (h : Density (densityOf u))
    (hd : 2 ≤ d) (h₂ : SecondMoments (law u)) (hu : ContDiff ℝ ∞ u)
    (hf : closedF (densityOf u) ≠ ⊤) :
    collisionProduction (law u) (gradientOf u) = closedD (densityOf u) := by
  have hg : WeakGradient (sqrtDensity (densityOf u)) (rootGradient u) := by
    rw [sqrtDensity_exp]
    exact smooth_weak_gradient (smooth_root hu)
  have he : weakScore (densityOf u) (rootGradient u) = gradientOf u := by
    ext x i
    change (2/sqrtDensity (densityOf u) x) * D i (root u) x = D i u x
    rw [sqrtDensity_exp,D_root hu]
    have hr : 0 < root u x := Real.exp_pos _
    field_simp
  exact he ▸ h.collision_eq hd h₂ hf hg


end
end Landau.Velocity
