module

public import Landau.Backward

@[expose] public section

/-! Integrating out the second particle in the Maxwell kernel. -/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {μ : Measure (Space d)} (i j : Fin d) (v : Space d)

namespace Standard
variable (h : Standard μ)
include h

theorem mean_centered : Mean μ 0 (fun x => x i) := by
  let _ := h.prob
  exact (h.mean_coord i).change_value (h.centered i)

theorem mean_diff : Mean μ (v i) (fun w => v i - w i) := by
  let _ := h.prob
  exact ((Mean.const (v i)).sub (h.mean_centered i)).change_value (sub_zero _)

theorem mean_diff_pair : Mean μ (v i * v j + rawMoment μ i j)
    (fun w => (v i - w i) * (v j - w j)) := by
  let _ := h.prob
  have hm := (((Mean.const (v i * v j)).sub ((h.mean_centered j).scale (v i))).sub
    ((h.mean_centered i).scale (v j))).add (h.mean_raw i j)
  exact (hm.change_value (by ring)).congr fun w => by ring

theorem mean_diff_sq : Mean μ (v i ^ 2 + diagonal μ i)
    (fun w => (v i - w i)^2) := by
  simpa only [pow_two,diagonal] using h.mean_diff_pair i i v

theorem mean_distance : Mean μ (r2 v + (d:ℝ)) (fun w => r2 (v-w)) := by
  have hm := Mean.univ fun i => h.mean_diff_sq i v
  rw [Finset.sum_add_distrib,h.trace] at hm
  exact hm

theorem mean_tensor : Mean μ (tensor v i j + if i = j then diffusivity μ i else 0)
    (fun w => tensor (v-w) i j) := by
  let _ := h.prob
  by_cases he : i = j
  · subst j
    simp only [tensor,ite_true,Pi.sub_apply]
    refine (((h.mean_distance v).sub (h.mean_diff_pair i i v)).div (order d)).change_value ?_
    unfold diffusivity diagonal
    ring
  · simp only [tensor,he,ite_false,Pi.sub_apply]
    refine (((Mean.const 0).sub (h.mean_diff_pair i j v)).div (order d)).change_value ?_
    rw [h.diagonalized i j he]
    ring

theorem mean_collision {φ : Space d → ℝ} (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ) :
    Mean μ (backward (diffusivity μ) φ v) (collisionKernel φ v) := by
  have ht := Mean.univ fun i => Mean.univ fun j =>
    (h.mean_tensor i j v).scale (D i (D j φ) v)
  have he := (Mean.univ fun i => (h.mean_diff i v).scale (D i φ v)).scale 2
  have hm := ht.sub he
  rw [backward_expansion _ v hd hφ]
  refine (hm.change_value ?_).congr ?_
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro w
    unfold collisionKernel
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem collision_eq {φ : Space d → ℝ} (hd : 2 ≤ d) (hφ : ContDiff ℝ ∞ φ)
    (hi : Integrable (fun p => collisionKernel φ p.1 p.2) (μ.prod μ)) :
    collision μ φ = pairing μ (backward (diffusivity μ) φ) := by
  let _ := h.prob
  unfold collision pairing
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => (h.mean_collision x hd hφ).value)

end Standard

/-- The normalized equation derived by testing the two-particle equation. -/
theorem Weak.backward_eq {μ : Curve d} (h : Weak μ)
    (hn : ∀ t, 0 ≤ t → Standard (μ t)) {φ : Space d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    TimeEquation (fun t => pairing (μ t) φ)
      (fun t => pairing (μ t) (backward (diffusivity (μ t)) φ)) := by
  intro η hη
  have he := h.equation φ hφ hk η hη
  have ha : weakIntegrand (fun t => pairing (μ t) φ) (fun t => collision (μ t) φ) η
      =ᵐ[volume.restrict (Ici (0:ℝ))]
      weakIntegrand (fun t => pairing (μ t) φ)
        (fun t => pairing (μ t) (backward (diffusivity (μ t)) φ)) η := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    dsimp only [weakIntegrand]
    rw [(hn t ht).collision_eq h.dim hφ (h.absolute φ hφ hk t ht)]
  exact ⟨he.integrable.congr ha,(integral_congr_ae ha).symm.trans he.value⟩

end
end Landau.Velocity
