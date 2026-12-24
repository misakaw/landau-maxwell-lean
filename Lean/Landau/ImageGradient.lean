module

public import Landau.ImageDensity

@[expose] public section

/-! Chain rule for the weak gradient of the transformed density root. -/

namespace Landau.Velocity.Similarity
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} (P : Similarity d) {k : ℝ} {ρ u φ : Space d → ℝ} {G : VectorField d}

def gradient (k : ℝ) (G : VectorField d) : VectorField d :=
  fun y => (Real.sqrt (k * P.jac) / P.factor) • P.L (G (P.symm.act y))

theorem gradient_act (k : ℝ) (G : VectorField d) (x : Space d) :
    P.gradient k G (P.act x) = (Real.sqrt (k * P.jac) / P.factor) • P.L (G x) := by
  rw [gradient,P.symm_act]

theorem gradient_locally (k : ℝ) (h : WeakGradient u G) (i : Fin d) :
    LocallyIntegrable (fun y => P.gradient k G y i) volume := by
  have hl (j : Fin d) : LocallyIntegrable
      (fun x => P.entry i j * G x j) volume :=
    (h.locally j).continuous_mul continuous_const
  have hv : LocallyIntegrable (fun x => P.L (G x) i) volume := by
    simp_rw [← fun x => P.coord i (G x)]
    exact locallyIntegrable_finsetSum _ fun j _ => hl j
  exact (P.symm.locally_comp hv).continuous_mul continuous_const

theorem directional_parts (hu : LocallyIntegrable u volume) (h : WeakGradient u G)
    (i : Fin d) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, P.L (G x) i * φ (P.act x)) =
      -P.factor * ∫ x, u x * D i φ (P.act x) := by
  let ψ := φ ∘ P.act
  have hψ := hφ.comp P.smooth
  have hK := P.compact hc
  have hi (j : Fin d) : Integrable (fun x => G x j * ψ x) :=
    (h.locally j).integrable_smul_right_of_hasCompactSupport hψ.continuous hK
  have hj (j : Fin d) : Integrable (fun x => u x * D j ψ x) :=
    hu.integrable_smul_right_of_hasCompactSupport (smooth_D j hψ).continuous (hK.fderiv_apply ℝ _)
  have he (x : Space d) : P.L (G x) i * φ (P.act x) =
      ∑ j, P.entry i j * (G x j * ψ x) := by
    simp_rw [← mul_assoc,← Finset.sum_mul,P.coord]
    rfl
  have he' (x : Space d) : P.factor * (u x * D i φ (P.act x)) =
      ∑ j, P.entry i j * (u x * D j ψ x) := by
    simp_rw [mul_left_comm (P.entry i _) (u x),← Finset.mul_sum]
    unfold ψ
    rw [P.D_pull i x hφ,mul_left_comm]
  rw [neg_mul,← integral_const_mul]
  simp_rw [he,he']
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (P.entry i j)),
    integral_finsetSum _ (fun j _ => (hj j).const_mul (P.entry i j))]
  simp_rw [integral_const_mul,fun j => h.parts j ψ hψ hK,mul_neg,Finset.sum_neg_distrib]

theorem gradient_weak (hk : 0 < k) (h : Density ρ) (hg : WeakGradient (sqrtDensity ρ) G) :
    WeakGradient (sqrtDensity (P.density k ρ)) (P.gradient k G) := by
  refine ⟨P.gradient_locally k hg,?_⟩
  intro i ψ hψ hc
  apply mul_left_cancel₀ P.jac_pos.ne'
  rw [mul_neg,← P.integral_comp,← P.integral_comp]
  simp_rw [P.gradient_act,Pi.smul_apply,smul_eq_mul,P.sqrt_density_act hk,mul_assoc]
  rw [integral_const_mul,integral_const_mul,
    P.directional_parts (h.sqrt_mem.locallyIntegrable (by norm_num)) hg i hψ hc]
  have hf := P.pos
  field_simp

end
end Landau.Velocity.Similarity
