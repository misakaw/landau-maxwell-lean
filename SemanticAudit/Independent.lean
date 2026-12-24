module

public import SemanticAudit.Moving
public import SemanticAudit.Interfaces

@[expose] public section

/-! Recover a density solution from measure well-posedness by Gaussian
smoothing alone, independently of every entropy production estimate. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {d : ℕ} {ν : Curve d} {ρ : Space d → ℝ} {t : ℝ}

/-- At positive times normalize the law and undo the change after recovering a density. -/
theorem density_from_flow (h : JQHL.Slice ρ) (hm : 0 < ∫ v, ρ v) (hw : Weak ν)
    (he : ν 0 = densityMeasure ρ) (ht : 0 ≤ t) :
    Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have hh := hw.ballDensity_of_eq le_rfl h.representative (he.trans (JQHL.rep_measure ρ).symm)
    exact ⟨hh.1,hh.2.1⟩
  let m := mass (densityMeasure ρ)
  have hp : 0 < m := by unfold m; rw [h.mass_eq]; exact hm
  have hk := inv_pos.mpr hp
  have hr := h.representative
  have h₂ := h.second
  have hr₂ : SecondMoments (densityMeasure (JQHL.rep ρ)) := by
    rw [JQHL.rep_measure]
    exact h₂
  have hp' : 0 < mass (densityMeasure (JQHL.rep ρ)) := by
    rw [JQHL.rep_measure]
    exact hp
  obtain ⟨P,hP⟩ := hr.normalization hw.dim hr₂ hp'
  rw [JQHL.rep_measure] at hP
  have hx : P.path m⁻¹ ν 0 = P.image m⁻¹ (densityMeasure ρ) := by rw [P.path_zero, he]
  have h₀ : Standard (P.path m⁻¹ ν 0) := hx.symm ▸ hP
  have ha : P.path m⁻¹ ν 0 ≪ volume := by
    rw [hx,← P.density_image hk]
    exact density_ac _
  obtain ⟨k, hk', heq,_⟩ := normalized_smooth ((hw.image_path P hk).momentFlow h₀)
    ha (mul_pos hp ht)
  rw [Similarity.path,inv_mul_cancel_left₀ hp.ne'] at heq
  have hi := P.symm.density_valid (inv_pos.mpr hk) hk'
  have hj : ν t = densityMeasure (P.symm.density m⁻¹⁻¹ k) := by
    rw [P.symm.density_image (inv_pos.mpr hk),← heq,P.image_symm hk]
  have hh := hw.ballDensity_of_eq ht.le hi hj
  exact ⟨hh.1,hh.2.1⟩

theorem positive_from_flow (h : JQHL.Slice ρ) (hd : 2 ≤ d) (hm : 0 < ∫ v, ρ v) :
    ∃ f, JQHL.InitialValue f ρ ∧
      ∀ g, JQHL.InitialValue g ρ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t := by
  obtain ⟨ν,hw,he,hu⟩ := h.wellPosed hd hm
  have hr := fun t ht => density_from_flow h hm hw he (t := t) ht
  have hs : JQHL.Solution (ballDensity ν) :=
    JQHL.Solution.of_path hw (fun t ht => (hr t ht).1) (fun t ht => (hr t ht).2)
  have h₀ := (hs.slices 0 le_rfl).ae_unique h ((hr 0 le_rfl).2.symm.trans he)
  refine ⟨_,⟨hs,h₀,hw.measurable_density.aemeasurable⟩,?_⟩
  intro g hg t ht
  have hh := hu _ hg.weak (densityMeasure_congr hg.initial) (show t ∈ Ici (0:ℝ) from ht)
  exact (hs.slices t ht).ae_unique (hg.slices t ht) ((hr t ht).2.symm.trans hh)

end
end Landau.Velocity.ArticleFlow

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- All inputs, including zero. No invocation of the bundled decay theorem. -/
theorem well_posed_from_flow (hd : 2 ≤ d) (h₀ : Admissible f₀) :
    ∃ f, Weak f f₀ ∧ ∀ g, Weak g f₀ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t := by
  have hm : 0 ≤ mass f₀ := integral_nonneg_of_ae h₀.1
  rcases hm.eq_or_lt with hz | hp
  · refine ⟨fun _ => 0, ?_, fun _ hw _ ht => (hw.vacuum hd hz.symm ht).1.symm⟩
    refine ⟨(zero_of_zero_mass h₀ hz.symm).symm, fun _ _ => zero_admissible, ?_,
      fun T _ => ?_, ?_, ?_, ?_⟩
    · exact aemeasurable_const
    · refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      simp [energy]
    · exact fun _ _ _ => continuousOn_const
    · intro φ _ _ t _
      have hz : integrand 0 φ = 0 := by funext p; simp [integrand]
      rw [hz]
      exact integrable_zero _ _ _
    · intro φ _ _ η _
      have he : timeIntegrand (fun _ => 0) φ η = 0 := by
        funext t
        simp [timeIntegrand, pairing, B, integrand]
      rw [he]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  obtain ⟨f,hw,hu⟩ := Velocity.ArticleFlow.positive_from_flow (slice h₀) hd hp
  exact ⟨f, weak_iff.mpr ((Paper.solution_iff hd).mpr hw),
    fun g hg => hu g ((Paper.solution_iff hd).mp (weak_iff.mp hg))⟩

end
end Article
