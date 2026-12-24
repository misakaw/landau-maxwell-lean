module

public import Landau.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Integrals on bounded time intervals and the full velocity space
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Phase (d : ℕ) := ℝ × Space d
abbrev slab {d : ℕ} (a b : ℝ) : Measure (Phase d) :=
  (volume.restrict (Icc a b)).prod volume
def window {d : ℕ} (a b : ℝ) : Set (Phase d) := Icc a b ×ˢ univ
def localize {d : ℕ} (n : ℕ) (F : Phase d → ℝ) (z : Phase d) := cut n z.2 * F z

variable {d : ℕ} {a b : ℝ} {F G : Phase d → ℝ} (n : ℕ)

theorem ae_window : ∀ᵐ z ∂slab (d := d) a b, z ∈ window a b := by
  unfold slab window
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

theorem window_measurable (h : ContinuousOn F (window a b)) :
    AEStronglyMeasurable F (slab a b) := by
  unfold slab
  rw [Measure.restrict_prod_eq_prod_univ]
  exact h.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem localized_integrable (hf : ContinuousOn F (window a b)) :
    Integrable (localize n F) (slab a b) := by
  let K := tsupport (cut (d := d) n)
  have hK : IsCompact K := cut_compact n
  have hs : Function.support (localize n F) ⊆ (univ : Set ℝ) ×ˢ K := by
    intro z hz
    refine ⟨mem_univ _,subset_tsupport _ (Function.mem_support.mpr ?_)⟩
    intro h₀
    exact Function.mem_support.mp hz (by simp [localize,h₀])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  unfold IntegrableOn slab
  rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.prod_restrict]
  have hc : ContinuousOn (localize n F) (Icc a b ×ˢ K) :=
    ((smooth_cut n).continuous.comp continuous_snd).continuousOn.mul
      (hf.mono (prod_mono Subset.rfl (subset_univ K)))
  exact hc.integrableOn_compact (isCompact_Icc.prod hK)

theorem localized_converges {μ : Measure (Phase d)} (hi : Integrable F μ) :
    Tendsto (fun n => ∫ z, localize n F z ∂μ) atTop (𝓝 (∫ z, F z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖) (fun n =>
    ((smooth_cut n).continuous.comp continuous_snd).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun z => ?_
    unfold localize
    rw [norm_mul,Real.norm_eq_abs (cut n z.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg bump.nonneg).le.trans bump.le_one)
  · exact ae_of_all _ fun z => by simpa [localize] using (cut_limit z.2).mul_const (F z)

theorem section_continuous (hf : ContinuousOn F (window a b)) (x : Space d) :
    ContinuousOn (fun t => F (t,x)) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem spatial_continuous (hf : ContinuousOn F (window a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    Continuous (fun x => F (s,x)) := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨hs,mem_univ _⟩)

/-- Fubini and the fundamental theorem of calculus on a compactly supported test. -/
theorem local_time_integral (hab : a ≤ b)
    (hf : ContinuousOn F (window a b)) (hg : ContinuousOn G (window a b))
    (hd : ∀ x t, t ∈ Ioo a b → HasDerivAt (fun r => F (r,x)) (G (t,x)) t) :
    (∫ z, localize n G z ∂slab a b) =
      truncated (fun x => F (b,x)) n - truncated (fun x => F (a,x)) n := by
  rw [integral_prod_symm _ (localized_integrable n hg)]
  unfold truncated
  rw [← integral_sub (cut_integrable n (spatial_continuous hf (right_mem_Icc.mpr hab)))
    (cut_integrable n (spatial_continuous hf (left_mem_Icc.mpr hab)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h₀ := (section_continuous hg x).intervalIntegrable_of_Icc (μ := volume) hab
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (section_continuous hf x) (fun t ht => hd x t ht) h₀
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h₁
  change (∫ t in Icc a b, cut n x*G (t,x)) = _
  rw [integral_const_mul,h₁,mul_sub]

end
end Landau.Velocity
