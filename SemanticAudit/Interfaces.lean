module

public import SemanticAudit.TimeTests
public import SemanticAudit.Decay

@[expose] public section

/-! Extra equivalences for time tests, the two integration measures and normalization (5). -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The integral identity really is unchanged for every test on the open interval. -/
theorem open_equation_iff (f : ℝ → V d → ℝ) (φ : V d → ℝ) :
    (∀ η, TimeTest η → IntegrableOn (timeIntegrand f φ η) (Ici 0) ∧
      (∫ t in Ici 0, timeIntegrand f φ η t) = 0) ↔
    (∀ η, OpenTimeTest η → IntegrableOn (timeIntegrand f φ η) (Ici 0) ∧
      (∫ t in Ici 0, timeIntegrand f φ η t) = 0) := by
  constructor
  · intro h η hη
    have he : timeIntegrand f φ (zeroExtend η) =ᵐ[volume.restrict (Ici 0)]
        timeIntegrand f φ η := by
      rw [← restrict_Ioi_eq_restrict_Ici]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [timeIntegrand,timeIntegrand,zeroExtend_of_pos ht,zeroExtend_deriv_of_pos ht]
    obtain ⟨hi,hv⟩ := h _ (openTimeTest_zeroExtend hη)
    exact ⟨hi.congr he, (integral_congr_ae he).symm.trans hv⟩
  · exact fun h η hη => h η (timeTest_restrict_open hη)

/-- Explicitly display both base measures. Only the second integration uses the density. -/
theorem cost_measures (hh : Admissible h) (hg : Gradient h g) :
    cost h g =
      ∫⁻ v, ∫⁻ w, ENNReal.ofReal (Velocity.tensorForm (v-w) (g v))
        ∂Velocity.densityMeasure h ∂volume :=
  (cost_eq hh hg).trans (Paper.cost_eq (admissible_iff.mp hh) g)

theorem slice (hh : Admissible h) : Velocity.JQHL.Slice h :=
  Paper.admissible_iff.mp (admissible_iff.mp hh)

/-- In particular no extra unit-temperature assumption is hidden in Standard. -/
theorem normalized_iff (hh : Admissible h) :
    Normalized h ↔ Velocity.Standard (Velocity.densityMeasure h) := by
  have hρ := slice hh
  have hm : Velocity.mass (Velocity.densityMeasure h) = mass h := hρ.mass_eq
  have h1 (i : Fin d) : Velocity.firstMoment (Velocity.densityMeasure h) i =
      ∫ v, v i * h v := by
    rw [Velocity.firstMoment, hρ.integral]
    simp_rw [mul_comm (h _)]
  have h2 (i j : Fin d) : Velocity.rawMoment (Velocity.densityMeasure h) i j =
      ∫ v, v i * v j * h v := by
    rw [Velocity.rawMoment, hρ.integral]
    simp_rw [mul_comm (h _)]
  constructor
  · rintro ⟨hunit,hcenter,T,hsum,hT⟩
    have hm' := hm.trans hunit
    let _ := hρ.finite
    refine ⟨hρ.second, ⟨?_⟩, fun i => (h1 i).trans (hcenter i), ?_, ?_⟩
    · change (Velocity.densityMeasure h Set.univ).toReal = 1 at hm'
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Velocity.densityMeasure h) Set.univ),
        hm', ENNReal.ofReal_one]
    · intro i j hij
      simp [h2,hT,hij]
    · simp only [Velocity.diagonal,h2,hT,ite_true]
      exact hsum
  · intro hs
    refine ⟨hm.symm.trans hs.normalized.mass_one, fun i => (h1 i).symm.trans (hs.centered i),
      Velocity.diagonal (Velocity.densityMeasure h), hs.trace, ?_⟩
    intro i j
    rw [← h2]
    split
    · subst j
      rfl
    · exact hs.diagonalized i j ‹_›

theorem normalized_energy (hh : Admissible h) (hn : Normalized h) : energy h = d := by
  have he := ((normalized_iff hh).mp hn).normalized.energy
  rw [(slice hh).integral] at he
  rw [energy_eq]
  exact he

theorem normalized_positive_directions (hd : 2 ≤ d) (hh : Admissible h)
    (hn : Normalized h) (i : Fin d) :
    0 < Velocity.diagonal (Velocity.densityMeasure h) i ∧
    0 < Velocity.diffusivity (Velocity.densityMeasure h) i := by
  have hs := (normalized_iff hh).mp hn
  exact ⟨hs.diagonal_pos i (Velocity.density_ac h),
    hs.diffusivity_pos i hd (Velocity.density_ac h)⟩

end
end Article
