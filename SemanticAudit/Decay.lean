module

public import SemanticAudit.Dissipation
public import Landau.Paper
public import Landau.InfiniteStart

@[expose] public section

/-! Testing the exact quantifiers of the cited estimate. The zero-mass case is explicit. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

theorem Dcl_eq_closed (hh : Admissible h) : Dcl h = Velocity.closedD h :=
  (Dcl_eq hh).trans (Paper.production_eq (admissible_iff.mp hh))

theorem F_eq_closed (hh : Admissible h) : F h = Velocity.closedF h :=
  (F_eq hh).trans (Paper.fisher_eq (admissible_iff.mp hh))

theorem Dcl_congr (hh : Admissible h) (hk : Admissible k) (he : h =ᵐ[volume] k) :
    Dcl h = Dcl k := by
  rw [Dcl_eq_closed hh, Dcl_eq_closed hk, Velocity.closedD_congr he]

/-- Truncated subtraction in the nonnegative extended reals loses no information. -/
theorem no_truncation (hd : 2 ≤ d) (hh : Admissible h) :
    F h = Dcl h + ENNReal.ofReal (d * (mass h)^2) := by
  rw [F_eq hh, Dcl_eq hh]
  exact Paper.energy_split hd (admissible_iff.mp hh)

theorem Weak.mass_at (hw : Weak f f₀) (hd : 2 ≤ d) (ht : 0 ≤ t) :
    mass (f t) = mass f₀ := by
  have hw' := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  exact (hw'.toSolution.mass_eq ht).trans (integral_congr_ae hw.initial)

theorem Weak.mass_nonneg (hw : Weak f f₀) : 0 ≤ mass f₀ := integral_nonneg_of_ae hw.input.1

theorem Weak.initial_value (hw : Weak f f₀) : Dcl (f 0) = Dcl f₀ :=
  Dcl_congr (hw.slices _ le_rfl) hw.input hw.initial

theorem zero_of_zero_mass (hh : Admissible h) (hm : mass h = 0) : h =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hh.1 hh.2.1).mp hm

theorem zero_admissible : Admissible (0 : V d → ℝ) := by
  simp [Admissible]

theorem Weak.vacuum (hw : Weak f f₀) (hd : 2 ≤ d) (hm : mass f₀ = 0) (ht : 0 ≤ t) :
    f t =ᵐ[volume] 0 ∧ Dcl (f t) = 0 := by
  have hh := hw.slices _ ht
  have hz := zero_of_zero_mass hh ((hw.mass_at hd ht).trans hm)
  exact ⟨hz, (Dcl_congr hh zero_admissible hz).trans Dcl_zero⟩

/-- The full interval, all masses, including zero. No normalization. -/
theorem all_masses : AllMasses := by
  intro d hd f₀ f hw s t hs hst
  rcases hw.mass_nonneg.eq_or_lt with hz | hm
  · rw [(hw.vacuum hd hz.symm (hs.trans hst)).2]
    exact zero_le
  · rw [Dcl_eq (hw.slices _ (hs.trans hst)), Dcl_eq (hw.slices _ hs), mul_comm (Paper.production _)]
    exact Paper.no_wait hd (weak_iff.mp hw) hm rfl hs hst

theorem Weak.from_input (hw : Weak f f₀) (hd : 2 ≤ d) (ht : 0 ≤ t) :
    Dcl (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-2 * mass f₀ * t)) := by
  simpa only [hw.initial_value, sub_zero] using all_masses d hd f₀ f hw 0 t le_rfl ht

/-- Only unit mass is needed, even at α = 2. -/
theorem Weak.unit_rate (hw : Weak f f₀) (hd : 2 ≤ d) (hm : mass f₀ = 1)
    {α : ℝ} (hα : α ≤ 2) (ht : 0 ≤ t) :
    Dcl (f t) ≤ Dcl f₀ * ENNReal.ofReal (Real.exp (-α * t)) := by
  refine (hw.from_input hd ht).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
  rw [hm, mul_one]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hα) ht

/-- The literal no-wait specialization of Tabary 1.3 in the closed convention. -/
theorem answer : Question := by
  intro d hd f₀ _ hnormal f hw α _ hα t ht
  exact hw.unit_rate hd hnormal.1 hα.le ht

theorem Weak.finite_positive (hw : Weak f f₀) (hd : 2 ≤ d) (ht : 0 < t) :
    Dcl (f t) ≠ ⊤ := by
  rcases hw.mass_nonneg.eq_or_lt with hz | hm
  · rw [(hw.vacuum hd hz.symm ht.le).2]
    exact ENNReal.zero_ne_top
  rw [Dcl_eq (hw.slices _ ht.le)]
  exact Paper.positive_time hd (weak_iff.mp hw) hm rfl ht

/-- The ordinary real inequality when the right side is finite. -/
theorem Weak.real_rate (hw : Weak f f₀) (hd : 2 ≤ d) (hm : mass f₀ = 1)
    (hf : Dcl f₀ ≠ ⊤) {α : ℝ} (hα : α ≤ 2) (ht : 0 ≤ t) :
    (Dcl (f t)).toReal ≤ (Dcl f₀).toReal * Real.exp (-α * t) := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)
    (hw.unit_rate hd hm hα ht)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle

/-- A genuine solution with infinite production at time zero and finite production later. -/
theorem infinite_example (hd : 2 ≤ d) (hm : 0 < m) :
    ∃ (f₀ : V d → ℝ) (f : ℝ → V d → ℝ), Weak f f₀ ∧ mass f₀ = m ∧ Dcl f₀ = ⊤ ∧
      ∀ t, 0 < t → Dcl (f t) ≠ ⊤ := by
  obtain ⟨f,hw,hm',h₀,_⟩ := Paper.infinite_start hd hm
  have hw' := weak_iff.mpr hw
  refine ⟨_, f, hw', (hw'.mass_at hd le_rfl).symm.trans hm', ?_,
    fun _ ht => hw'.finite_positive hd ht⟩
  rw [← hw'.initial_value, Dcl_eq (hw'.slices _ le_rfl)]
  exact h₀

/-- Nonvacuity for each input, including the possible zero a.e. -/
theorem well_posed (hd : 2 ≤ d) (h₀ : Admissible f₀) :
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
  obtain ⟨f,hw,hu⟩ := Paper.well_posed hd (admissible_iff.mp h₀) hp
  exact ⟨f, weak_iff.mpr hw, fun g hg => hu g (weak_iff.mp hg)⟩

end
end Article
