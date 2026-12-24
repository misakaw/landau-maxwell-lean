module

public import Landau.Rigidity

@[expose] public section

/-! Isotropic second moments and the link with the classical gradient. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {d : ℕ} {ρ u : Space d → ℝ} {μ : Measure (Space d)}

structure Isotropic (μ : Measure (Space d)) : Prop extends Standard μ where
  unit : ∀ i, diagonal μ i = 1

theorem Isotropic.coeff (h : Isotropic μ) (hd : 2 ≤ d) : diffusivity μ = fun _ => 1 := by
  funext i
  rw [diffusivity,h.unit]
  exact div_self (order_pos hd).ne'

theorem Density.isotropic_of_mean (h : Density ρ) (h₀ : Mean volume 1 ρ)
    (h₁ : ∀ i : Fin d, Mean volume 0 (fun x => x i * ρ x))
    (h₂ : ∀ i j : Fin d, Mean volume (if i = j then 1 else 0) (fun x => x i * x j * ρ x)) :
    Isotropic (densityMeasure ρ) := by
  have hv (i j : Fin d) : rawMoment (densityMeasure ρ) i j = if i = j then 1 else 0 := by
    rw [rawMoment,h.integral_formula]
    exact ((h₂ i j).congr (g := fun x => ρ x * (x i * x j)) fun _ => mul_comm _ _).value
  have hu (i : Fin d) : diagonal (densityMeasure ρ) i = 1 := by simp [diagonal,hv]
  refine ⟨⟨⟨?_⟩,⟨?_⟩,?_,?_,?_⟩,hu⟩
  · intro i
    apply (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr
    apply h.integrable_iff.mpr
    exact (h₂ i i).integrable.congr (ae_of_all _ fun x => by dsimp only; ring)
  · apply (ENNReal.toReal_eq_one_iff _).mp
    exact h.mass_eq.trans h₀.value
  · intro i
    rw [firstMoment,h.integral_formula]
    exact ((h₁ i).congr (g := fun x => ρ x * x i) fun _ => mul_comm _ _).value
  · exact fun i j hij => (hv i j).trans (ite_eq_right hij)
  · simp [hu]

theorem gauss_density (d : ℕ) {s : ℝ} (hs : 0 < s) : Density (gauss (d := d) s) :=
  ⟨integrable_gauss d hs,fun x => (gauss_pos x hs).le⟩

theorem gauss_isotropic (d : ℕ) : Isotropic (densityMeasure (gauss (d := d) 1)) :=
  (gauss_density d zero_lt_one).isotropic_of_mean (mean_gauss d zero_lt_one)
    (fun i => mean_gauss_coord i zero_lt_one) (fun i j => mean_gauss_pair i j zero_lt_one)

def gradientOf (u : Space d → ℝ) : VectorField d := fun x i => D i u x

theorem smooth_weak_gradient (h : ContDiff ℝ ∞ u) : WeakGradient u (gradientOf u) := by
  refine ⟨fun i => (smooth_D i h).continuous.locallyIntegrable,?_⟩
  intro i φ hφ hc
  have hd : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ _
  have hi : Integrable (fun x => D i u x * φ x) :=
    ((smooth_D i h).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := D i u))
  have hj : Integrable (fun x => u x * D i φ x) :=
    (h.continuous.mul (smooth_D i hφ).continuous).integrable_of_hasCompactSupport
      (hd.mul_left (f := u))
  have hk : Integrable (fun x => u x * φ x) :=
    (h.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := u))
  have he : (∫ x, u x * D i φ x) = -∫ x, D i u x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e i) (f := u) (g := φ)
      hi hj hk (fun x _ => h.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  rw [he,neg_neg]
  rfl

theorem root_derivative (h : ContDiff ℝ ∞ ρ) (hp : ∀ x, 0 < ρ x)
    (i : Fin d) (x : Space d) :
    2 * sqrtDensity ρ x * D i (sqrtDensity ρ) x = D i ρ x := by
  have hs : ContDiff ℝ ∞ (sqrtDensity ρ) := h.sqrt fun y => (hp y).ne'
  have he : (fun y => sqrtDensity ρ y * sqrtDensity ρ y) = ρ :=
    funext fun y => Real.mul_self_sqrt (hp y).le
  have hd := D_mul i x hs hs
  rw [he] at hd
  rw [hd]
  ring

theorem root_fisher_integrand (h : ContDiff ℝ ∞ ρ) (hp : ∀ x, 0 < ρ x)
    (i : Fin d) (x : Space d) :
    4 * (D i (sqrtDensity ρ) x)^2 = (D i ρ x)^2 / ρ x := by
  rw [← root_derivative h hp,mul_pow,mul_pow,
    show (sqrtDensity ρ x)^2 = ρ x from Real.sq_sqrt (hp x).le]
  have h0 := hp x
  field_simp
  ring

end
end Landau.Velocity
