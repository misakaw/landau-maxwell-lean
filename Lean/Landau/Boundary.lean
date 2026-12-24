module

public import Landau.Slab

@[expose] public section

/-! Dominated convergence for the cutoff multiplier on space-time. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {d : ℕ} {a b : ℝ} {M : ℝ → Fin d → ℝ} {E : Phase d → ℝ}

structure Coefficients (M : ℝ → Fin d → ℝ) (a b : ℝ) : Prop where
  cont : ∀ i, ContinuousOn (fun t => M t i) (Icc a b)
  nonneg : ∀ t ∈ Icc a b, ∀ i, 0 ≤ M t i
  trace : ∀ t ∈ Icc a b, ∑ i, M t i = (d:ℝ)

def boundary (M : ℝ → Fin d → ℝ) (E : Phase d → ℝ) (n : ℕ) (z : Phase d) :=
  multiplier (M z.1) n z.2 * E z

namespace Coefficients
variable (h : Coefficients M a b)
include h

theorem measurable (n : ℕ) :
    AEStronglyMeasurable (fun z : Phase d => multiplier (M z.1) n z.2) (slab a b) := by
  apply window_measurable
  unfold multiplier
  refine ContinuousOn.sub (continuousOn_finsetSum (f := fun i (z : Phase d) => M z.1 i * D i (D i (cut n)) z.2) Finset.univ ?_) ?_
  · intro i _
    exact ((h.cont i).comp (continuous_fst.continuousOn (s := window (d := d) a b)) (fun _ hz => hz.1)).mul
      (((smooth_D i (smooth_D i (smooth_cut n))).continuous.comp continuous_snd).continuousOn)
  · exact ((smooth_euler (smooth_cut n)).continuous.comp continuous_snd).continuousOn

theorem uniform : ∃ C : ℝ, ∀ n, ∀ᵐ z ∂slab (d := d) a b,
    ‖multiplier (M z.1) n z.2‖ ≤ C := by
  obtain ⟨C,hC⟩ := multiplier_bound d
  refine ⟨C,fun n => ae_window.mono fun z hz => ?_⟩
  rw [Real.norm_eq_abs]
  exact hC _ (h.nonneg _ hz.1) (h.trace _ hz.1) n z.2

theorem boundary_integrable (he : Integrable E (slab a b)) (n : ℕ) :
    Integrable (boundary M E n) (slab a b) := by
  obtain ⟨_,hC⟩ := h.uniform
  exact he.bdd_mul (h.measurable n) (hC n)

theorem boundary_limit (he : Integrable E (slab a b)) :
    Tendsto (fun n => ∫ z, boundary M E n z ∂slab a b) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.uniform
  have h₁ : Tendsto (fun n => ∫ z, boundary M E n z ∂slab a b) atTop
      (𝓝 (∫ _ : Phase d, (0:ℝ) ∂slab a b)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C * ‖E z‖)
      (fun n => (h.boundary_integrable he n).aestronglyMeasurable)
      (he.norm.const_mul C) ?_ ?_
    · refine fun n => (hC n).mono fun z hz => ?_
      unfold boundary
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · refine ae_of_all _ fun z => ?_
      simpa [boundary] using (multiplier_limit z.2 (M z.1)).mul_const (E z)
  simpa only [integral_zero] using h₁

theorem restrict_right {s : ℝ} (hs : s ≤ b) : Coefficients M a s :=
  ⟨fun i => (h.cont i).mono (Icc_subset_Icc_right hs),
    fun t ht => h.nonneg t (Icc_subset_Icc_right hs ht),
    fun t ht => h.trace t (Icc_subset_Icc_right hs ht)⟩

end Coefficients

theorem slice_mean_gen {q : ℝ} {H : Phase d → ℝ} (n : ℕ)
    (hm : Coefficients M a b) (he : Integrable E (slab a b))
    (hs : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => E (t,x)))
    (hh : ContinuousOn H (window a b))
    (hid : ∀ t ∈ Icc a b, ∀ x, H (t,x) = generator (weights (M t) q) (fun y => E (t,y)) x) :
    (∫ z, localize n H z ∂slab a b) = ∫ z, boundary M E n z ∂slab a b := by
  rw [integral_prod _ (localized_integrable n hh),integral_prod _ (hm.boundary_integrable he n)]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  change truncated (fun x => H (t,x)) n = ∫ x, multiplier (M t) n x * E (t,x)
  rw [funext (hid t ht),truncated_generator _ _ n (hs t ht)]

end
end Landau.Velocity
