module

public import SemanticAudit.Decay
public import SemanticAudit.Tests

@[expose] public section

/-! Concrete normalized data and sharp counterexamples to every smaller multiplier. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {ρ : Landau.Velocity.Space d → ℝ}

/-- A standard density satisfies every moment condition in Tabary's normalization (5).
The witness temperatures are its diagonal second moments. -/
theorem standard_normalized_density (hρ : Landau.Velocity.Density ρ)
    (hs : Landau.Velocity.Standard (Landau.Velocity.densityMeasure ρ)) :
    Normalized ρ := by
  have hmμ : Landau.Velocity.mass (Landau.Velocity.densityMeasure ρ) = 1 :=
    hs.normalized.mass_one
  let T : Fin d → ℝ := fun i => Landau.Velocity.diagonal (Landau.Velocity.densityMeasure ρ) i
  refine ⟨?_, ?_, ⟨T, ?_, ?_⟩⟩
  · change (∫ x, ρ x) = 1
    rw [← hρ.mass_eq]
    exact hmμ
  · intro i
    calc
      (∫ x, x i * ρ x) = ∫ x, ρ x * x i := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = Landau.Velocity.firstMoment (Landau.Velocity.densityMeasure ρ) i := by
        exact (hρ.integral_formula (fun x => x i)).symm
      _ = 0 := hs.centered i
  · exact hs.trace
  · intro i j
    calc
      (∫ x, x i * x j * ρ x) = ∫ x, ρ x * (x i * x j) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = Landau.Velocity.rawMoment (Landau.Velocity.densityMeasure ρ) i j := by
        exact (hρ.integral_formula (fun x => x i * x j)).symm
      _ = if i = j then T i else 0 := by
        by_cases hij : i = j
        · subst j
          simp [T, Landau.Velocity.diagonal]
        · simp [hij, hs.diagonalized i j hij]

/-- Isotropy is a concrete special case of the standard moment normalization. -/
theorem isotropic_normalized_density (hρ : Landau.Velocity.Density ρ)
    (hs : Landau.Velocity.Isotropic (Landau.Velocity.densityMeasure ρ)) :
    Normalized ρ :=
  standard_normalized_density hρ hs.toStandard

variable {t c : ℝ}

/-- For every strictly smaller exponential factor, there are admissible normalized
data and a genuine weak solution that violate it, with finite positive production
at the initial time and finite production at the chosen positive time. -/
theorem sharp_normalized_example (hd : 2 ≤ d) (ht : 0 < t)
    (hc : c < Real.exp (-2*t)) :
    ∃ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ),
      Admissible f₀ ∧ Normalized f₀ ∧ Weak f f₀ ∧
      0 < Dcl f₀ ∧ Dcl f₀ ≠ ⊤ ∧
      ENNReal.ofReal c * Dcl f₀ < Dcl (f t) ∧ Dcl (f t) ≠ ⊤ ∧
      ContDiff ℝ ∞ f₀ ∧ ∀ x, 0 < f₀ x := by
  have hc' : c < Real.exp (-2*(t-0)) := by simpa using hc
  obtain ⟨g,hg,hreg,hiso,hpos,hlt⟩ :=
    Landau.Velocity.sharp_normalized (d := d) (s := 0) (t := t) (c := c)
      hd le_rfl ht hc'
  let f : ℝ → V d → ℝ := fun u =>
    Landau.Velocity.ballDensity (Landau.Velocity.densityPath g) u
  have hj := Landau.Velocity.JQHL.joint_version hg
  have hinit : Landau.Velocity.JQHL.InitialValue f (g 0) := by
    simpa only [f] using hj.1
  have hae : ∀ u, 0 ≤ u → f u =ᵐ[volume] g u := by
    simpa only [f] using hj.2
  have hw : Weak f (g 0) :=
    weak_iff.mpr ((Landau.Paper.solution_iff hd).mpr hinit)
  have hρ : Landau.Velocity.Density (g 0) := hg.slices 0 le_rfl
  have hstd : Landau.Velocity.Standard (Landau.Velocity.densityMeasure (g 0)) :=
    (hiso 0 le_rfl).toStandard
  have hn : Normalized (g 0) := standard_normalized_density hρ hstd
  have hsl : Landau.Velocity.JQHL.Slice (g 0) := by
    refine ⟨ae_of_all _ (fun x => hρ.nonneg x), hρ.integrable, ?_⟩
    exact hρ.integrable_iff.mp hstd.toSecondMoments.total.integrable
  have hadm : Admissible (g 0) := by
    exact admissible_iff.mpr (Landau.Paper.admissible_iff.mpr hsl)
  have hD0 : Dcl (g 0) = Landau.Velocity.closedD (g 0) := Dcl_eq_closed hadm
  have hAt : Admissible (f t) := hw.slices t ht.le
  have hDt : Dcl (f t) = Landau.Velocity.closedD (g t) := by
    calc
      Dcl (f t) = Landau.Velocity.closedD (f t) := Dcl_eq_closed hAt
      _ = Landau.Velocity.closedD (g t) := Landau.Velocity.closedD_congr (hae t ht.le)
  refine ⟨g 0, f, hadm, hn, hw, ?_, ?_, ?_, ?_,
    hreg.smooth 0 le_rfl, hreg.pos 0 le_rfl⟩
  · rw [hD0]
    exact hpos
  · rw [hD0]
    exact hreg.finite 0 le_rfl
  · rw [hD0,hDt]
    simpa [mul_comm] using hlt
  · rw [hDt]
    exact hreg.finite t ht.le

end
end Article
