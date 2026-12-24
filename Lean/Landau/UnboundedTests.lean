module

public import Landau.WeakProduct

@[expose] public section

/-! Removal of the radial cutoff for weak Cartesian and angular derivatives. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {d : ℕ} {u f : Space d → ℝ} {G : VectorField d}

theorem cut_times_integrable (n : ℕ) (hf : Integrable f) :
    Integrable (fun x => cut n x * f x) :=
  hf.bdd_mul (smooth_cut n).continuous.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
      exact bump.le_one)

theorem X_cut_times_integrable (c : Channel d) (n : ℕ) (hf : Integrable f) :
    Integrable (fun x => X c (cut n) x * f x) := by
  rcases c with i|⟨i,j⟩
  · obtain ⟨C,hC⟩ := D_cut_bound (d := d)
    exact hf.bdd_mul (smooth_D i (smooth_cut n)).continuous.aestronglyMeasurable (c := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC i n x)
  · change Integrable (fun x => rot i j (cut n) x * f x)
    simp only [rot_cut,zero_mul]
    exact integrable_zero _ _ _

theorem X_cut_limit (c : Channel d) (hf : Integrable f) :
    Tendsto (fun n => ∫ x, X c (cut n) x * f x) atTop (𝓝 0) := by
  rcases c with i|⟨i,j⟩
  · obtain ⟨C,hC⟩ := D_cut_bound (d := d)
    have hz : Tendsto (fun n => ∫ x, D i (cut n) x * f x) atTop (𝓝 (∫ _ : Space d, (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => C*‖f x‖) (fun n =>
        (smooth_D i (smooth_cut n)).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (hf.norm.const_mul C) ?_ ?_
      · refine fun n => ae_of_all _ fun x => ?_
        rw [norm_mul,Real.norm_eq_abs (D i (cut n) x)]
        exact mul_le_mul_of_nonneg_right (hC i n x) (norm_nonneg _)
      · exact ae_of_all _ fun x => by simpa using (D_cut_limit i x).mul_const (f x)
    rw [integral_zero] at hz
    exact hz
  · change Tendsto (fun n => ∫ x, rot i j (cut n) x * f x) atTop (𝓝 0)
    simp only [rot_cut,zero_mul,integral_zero]
    exact tendsto_const_nhds

theorem WeakGradient.parts_global (h : WeakGradient u G) (hu : LocallyIntegrable u volume)
    (c : Channel d) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : Integrable (fun x => u x * φ x))
    (h₁ : Integrable (fun x => u x * X c φ x))
    (h₂ : Integrable (fun x => fieldComponent G c x * φ x)) :
    (∫ x, fieldComponent G c x * φ x) = -∫ x, u x * X c φ x := by
  have ht := ((X_cut_limit c h₀).add (truncated_tendsto h₁)).neg
  rw [zero_add] at ht
  apply tendsto_nhds_unique (truncated_tendsto h₂)
  refine ht.congr fun n => ?_
  have he := h.channel_parts hu c _ ((smooth_cut n).mul hφ)
    ((cut_compact n).mul_right (f' := φ))
  change -((∫ x, X c (cut n) x * (u x * φ x)) +
    ∫ x, cut n x * (u x * X c φ x)) = ∫ x, cut n x * (fieldComponent G c x * φ x)
  rw [← integral_add (X_cut_times_integrable c n h₀) (cut_times_integrable n h₁)]
  calc
    _ = -∫ x, u x * X c (fun y => cut n y * φ y) x := by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [X_mul c (smooth_cut n) hφ]; ring)
    _ = _ := he.symm.trans (integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _))

variable {ρ : Space d → ℝ}

theorem Density.weak_square (h : Density ρ) (hg : WeakGradient (sqrtDensity ρ) G)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume) :
    WeakGradient ρ (fun x i => 2 * sqrtDensity ρ x * G x i) := by
  have he : (fun x => (sqrtDensity ρ x)^2) = ρ := funext fun x => Real.sq_sqrt (h.nonneg x)
  have hw := hg.square h.sqrt_mem hm
  rwa [he] at hw

theorem Density.global_parts (h : Density ρ) (hg : WeakGradient (sqrtDensity ρ) G)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume)
    (c : Channel d) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : Integrable (fun x => ρ x * φ x))
    (h₁ : Integrable (fun x => ρ x * X c φ x))
    (h₂ : Integrable (fun x => 2 * sqrtDensity ρ x * fieldComponent G c x * φ x)) :
    (∫ x, 2 * sqrtDensity ρ x * fieldComponent G c x * φ x) =
      -∫ x, ρ x * X c φ x := by
  have he (x : Space d) :
      fieldComponent (fun y j => 2 * sqrtDensity ρ y * G y j) c x =
        2 * sqrtDensity ρ x * fieldComponent G c x := by
    rcases c with i|⟨i,j⟩
    · rfl
    · simp only [fieldComponent,channelField,skewField]
      ring
  simp_rw [← he] at h₂ ⊢
  exact (h.weak_square hg hm).parts_global h.integrable.locallyIntegrable c φ hφ h₀ h₁ h₂

end
end Landau.Velocity
