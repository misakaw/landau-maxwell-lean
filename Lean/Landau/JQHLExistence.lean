module

public import Landau.JQHL
public import Landau.JointDensity

@[expose] public section

/-! Existence of a jointly Borel representative solving the density equation,
and uniqueness at each time modulo velocity null sets. -/

namespace Landau.Velocity.JQHL
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {f : ℝ → Space d → ℝ}

variable {ν : Curve d} {t : ℝ}

theorem Slice.ae_unique (h : Slice ρ) (g : Slice σ)
    (he : densityMeasure ρ = densityMeasure σ) : ρ =ᵐ[volume] σ := by
  have hm := h.representative.ae_unique g.representative (by rw [rep_measure,rep_measure,he])
  exact h.ae.symm.trans (hm.trans g.ae)

theorem Slice.wellPosed (h : Slice ρ) (hd : 2 ≤ d) (hm : 0 < ∫ v, ρ v) :
    WellPosed (densityMeasure ρ) := by
  let _ := h.finite
  have hp : 0 < mass (densityMeasure ρ) := h.mass_eq.symm ▸ hm
  exact h.second.wellPosed hd hp (Principal.spread_pos _ h.second hd (density_ac ρ) hp)

theorem Solution.of_path (h : Weak ν) (hf : ∀ t, 0 ≤ t → Density (f t))
    (he : ∀ t, 0 ≤ t → ν t = densityMeasure (f t)) : Solution f := by
  have hs (t : ℝ) (ht : 0 ≤ t) : Slice (f t) := by
    refine ⟨ae_of_all _ (hf t ht).nonneg,(hf t ht).integrable,?_⟩
    rw [← (hf t ht).integrable_iff,← he t ht]
    exact (h.second t ht).total.integrable
  have hp (φ : Space d → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      pairing (ν t) φ = ∫ v, f t v * φ v := by
    rw [pairing,he t ht,(hs t ht).integral]
  refine ⟨h.dim,hs,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨C,hC⟩ := h.bounded b hb
    exact ⟨C,fun t ht => (hp r2 t ht.1).symm.trans_le (hC t ht)⟩
  · intro φ hc hk
    exact (h.cont φ hc hk).congr fun t ht => (hp φ t ht).symm
  · intro φ hφ hc t ht
    rw [← (hs t ht).collision_integrable,← he t ht]
    exact h.absolute φ hφ hc t ht
  intro φ hφ hc
  have he' : TimeEquation (fun t => ∫ v, f t v * φ v) (fun t => ∫ p, integrand (f t) φ p) := by
    refine (h.equation φ hφ hc).congr_on (hp φ) (fun t ht => ?_)
    rw [he t ht,(hs t ht).collision_eq]
  exact he'

theorem of_density (h : DensitySolution f) : Solution f :=
  Solution.of_path h.weakEq h.slices (fun _ _ => rfl)

theorem joint_version (h : DensitySolution f) :
    InitialValue (ballDensity (densityPath f)) (f 0) ∧
      ∀ t, 0 ≤ t → ballDensity (densityPath f) t =ᵐ[volume] f t := by
  have hh := fun t ht => h.weakEq.ballDensity_of_eq ht (h.slices t ht) rfl
  exact ⟨⟨Solution.of_path h.weakEq (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2.1),(hh 0 le_rfl).2.2,h.weakEq.measurable_density.aemeasurable⟩,
    fun t ht => (hh t ht).2.2⟩

theorem Slice.regular_path (h : Slice ρ) (hm : 0 < ∫ v, ρ v) (hw : Weak ν)
    (he : ν 0 = densityMeasure ρ) (hS : StaticEstimate d) (ht : 0 ≤ t) :
    Density (ballDensity ν t) ∧ ν t = densityMeasure (ballDensity ν t) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    have hh := hw.ballDensity_of_eq le_rfl h.representative (he.trans (rep_measure ρ).symm)
    exact ⟨hh.1,hh.2.1⟩
  have _ := hw.finite 0 le_rfl
  have hp : 0 < mass (ν 0) := by rw [he,h.mass_eq]; exact hm
  have ha : ν 0 ≪ volume := by rw [he]; exact density_ac ρ
  obtain ⟨hf,he'⟩ := hw.regular_measure hS ht hp
    (Principal.spread_pos _ (hw.second 0 le_rfl) hw.dim ha hp)
  have hh := hw.ballDensity_of_eq ht.le hf he'
  exact ⟨hh.1,hh.2.1⟩

theorem Slice.solution_of_static (h : Slice ρ) (hd : 2 ≤ d) (hm : 0 < ∫ v, ρ v)
    (hS : StaticEstimate d) :
    ∃ f, InitialValue f ρ ∧ Measurable (Function.uncurry f) ∧ SharpDecay f ∧
      ∀ g, InitialValue g ρ → ∀ t, 0 ≤ t → f t =ᵐ[volume] g t := by
  obtain ⟨ν,hw,he,hu⟩ := h.wellPosed hd hm
  have hr := fun t ht => h.regular_path hm hw he hS (t := t) ht
  have hs : Solution (ballDensity ν) :=
    Solution.of_path hw (fun t ht => (hr t ht).1) (fun t ht => (hr t ht).2)
  have h₀ := (hs.slices 0 le_rfl).ae_unique h ((hr 0 le_rfl).2.symm.trans he)
  have hp : 0 < ∫ v, ballDensity ν 0 v := by rw [integral_congr_ae h₀]; exact hm
  refine ⟨ballDensity ν,⟨hs,h₀,hw.measurable_density.aemeasurable⟩,hw.measurable_density,
    hs.sharp_of_static hp hS,?_⟩
  intro g hg t ht
  have hh := hu _ hg.weak (densityMeasure_congr hg.initial) (show t ∈ Ici (0:ℝ) from ht)
  exact (hs.slices t ht).ae_unique (hg.slices t ht) ((hr t ht).2.symm.trans hh)

end
end Landau.Velocity.JQHL
