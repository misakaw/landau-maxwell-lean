module

public import Landau.TensorCost
public import Landau.Root

@[expose] public section

/-! The cost of a weak gradient as a finite sum of extended L² norms. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {μ : Measure (Space d)} {u : Space d → ℝ} {G : VectorField d}

def squareCost (v : Space d → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ((v x)^2)

theorem squareCost_finite {v : Space d → ℝ} (hm : AEStronglyMeasurable v volume) :
    squareCost v ≠ ⊤ ↔ MemLp v 2 volume := by
  rw [memLp_two_iff_integrable_sq hm]
  have he := hasFiniteIntegral_iff_ofReal
    (ae_of_all (volume : Measure (Space d)) (fun x => sq_nonneg (v x)))
  exact ⟨fun h => ⟨hm.pow 2,he.mpr (lt_top_iff_ne_top.mpr h)⟩,fun h => (he.mp h.2).ne⟩

theorem squareCost_norm {v : Space d → ℝ} (h : MemLp v 2 volume) :
    squareCost v = ENNReal.ofReal (‖h.toLp v‖^2) := by
  rw [toLp_norm_sq,ofReal_integral_eq_lintegral_ofReal h.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  rfl

theorem WeakGradient.component_locally (h : WeakGradient u G) (c : Channel d) :
    LocallyIntegrable (fieldComponent G c) volume := by
  rcases c with i|⟨i,j⟩
  · exact h.locally i
  · exact ((h.locally j).continuous_mul (continuous_apply i)).sub
      ((h.locally i).continuous_mul (continuous_apply j))

theorem Standard.cost_sum (h : Standard μ) (hd : 2 ≤ d) (hg : WeakGradient u G) :
    gradientCost μ G =
    ∑ c, ENNReal.ofReal (weights (diffusivity μ) (order d) c) * squareCost (fieldComponent G c) := by
  let w := weights (diffusivity μ) (order d)
  have hw (c : Channel d) : 0 ≤ w c := by
    rcases c with i|⟨i,j⟩
    · exact h.diffusivity_nonneg hd i
    · exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (order_pos hd).le)
  let F := fun c x => ENNReal.ofReal (w c * (fieldComponent G c x)^2)
  have hf (c : Channel d) : AEMeasurable (F c) volume := by
    have hc := (hg.component_locally c).aestronglyMeasurable.aemeasurable
    exact (aemeasurable_const.mul (hc.pow_const 2)).ennreal_ofReal
  have he (x : Space d) :
      (∫⁻ y, ENNReal.ofReal (tensorForm (x-y) (G x)) ∂μ) = ∑ c, F c x := by
    rw [h.cost_at x (G x) hd,ENNReal.ofReal_sum_of_nonneg
      (fun c _ => mul_nonneg (hw c) (sq_nonneg _))]
    rfl
  unfold gradientCost
  simp_rw [he]
  rw [lintegral_finsetSum' _ (fun c _ => hf c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold F squareCost
  simp_rw [ENNReal.ofReal_mul (hw c)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem Standard.component_mem (h : Standard μ) (hd : 2 ≤ d) (ha : μ ≪ volume)
    (hg : WeakGradient u G) (hi : gradientCost μ G ≠ ⊤) (c : Channel d) :
    MemLp (fieldComponent G c) 2 volume := by
  rw [h.cost_sum hd hg,ENNReal.sum_ne_top] at hi
  apply (squareCost_finite (hg.component_locally c).aestronglyMeasurable).mp
  intro he
  have hp := ENNReal.ofReal_pos.mpr (h.weights_pos hd ha c)
  exact hi c (Finset.mem_univ c) (by rw [he,ENNReal.mul_top hp.ne'])

end
end Landau.Velocity
