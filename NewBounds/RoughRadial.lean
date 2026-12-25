module

public import NewBounds.Profile
public import Landau.Paper

@[expose] public section

/-! The constrained radial supremum for admissible initial densities.
The initial density need only agree almost everywhere with a radial function.
Only the lower bound uses the subclass of smooth, strictly positive data. -/

namespace Landau.Velocity.Round
open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {t : ℝ} {f : ℝ → Space d → ℝ}

/-- All weak density paths from normalized radial data. Equality with a radial
representative is only required almost everywhere. No smoothness assumption. -/
def roughRadial (f : ℝ → Space d → ℝ) : Prop :=
  Paper.Solution f (f 0) ∧ (∫ v, f 0 v) = 1 ∧
  (∀ i, (∫ v, f 0 v * v i) = 0) ∧ (∫ v, f 0 v * r2 v) = d ∧
  ∃ g : Space d → ℝ, f 0 =ᵐ[volume] g ∧ ∀ v w, r2 v = r2 w → g v = g w

def roughSup (d : ℕ) (t : ℝ) (E : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : ℝ → Space d → ℝ) (_ : roughRadial f)
     (_ : Paper.production (f 0) ≤ E), Paper.production (f t)

theorem rough_upper (hd : 2 ≤ d) (h : roughRadial f) (ht : 0 < t) :
    Paper.production (f t) ≤ Dynamics.extendedDecayProfile d t (Paper.production (f 0)) := by
  obtain ⟨hw,hm,hc,he,g,ha,hg⟩ := h
  have hi := (Paper.solution_iff hd).mp hw
  have hz := hi.slices 0 le_rfl
  have ht' := hi.slices t ht.le
  have hn : Normalized (densityPath f 0) := by
    change Normalized (densityMeasure (f 0))
    refine ⟨hz.second,⟨?_⟩,?_,?_⟩
    · exact (ENNReal.toReal_eq_one_iff _).mp (hz.mass_eq.trans hm)
    · intro i
      rw [firstMoment,hz.integral,hc]
    rw [hz.integral,he]
  have hr : Round.Invariant (densityPath f 0) := by
    rw [densityPath,densityMeasure_congr ha]
    exact Round.of_radial hg
  have hc' := hr.comparison hi.toSolution.weak hn le_rfl ht hz.representative ht'.representative
    (JQHL.rep_measure _).symm (JQHL.rep_measure _).symm
  rw [closedD_congr hz.ae,closedD_congr ht'.ae,sub_zero] at hc'
  rw [Paper.production_eq (hw.slices t ht.le), Paper.production_eq (hw.slices 0 le_rfl)]
  exact hc'

/-- The sharp profile holds for every cap, including zero and infinity. -/
theorem rough_optimal (hd : 2 ≤ d) (ht : 0 < t) (E : ℝ≥0∞) :
    roughSup d t E = Dynamics.extendedDecayProfile d t E := by
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun h => iSup_le fun hE => ?_
    have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact (rough_upper hd h ht).trans (Round.monotone hp ht hE)
  rw [← Round.optimal hd ht E]
  refine iSup_le fun f => iSup_le fun h => iSup_le fun hr => iSup_le fun hE => ?_
  have hw := (Paper.solution_iff hd).mpr h.toInitialValue
  have hc : roughRadial f := ⟨hw,h.unit,h.centered,h.energy,f 0,.rfl,hr⟩
  rw [← Paper.production_eq (hw.slices _ le_rfl)] at hE
  rw [← Paper.production_eq (hw.slices t ht.le)]
  exact le_iSup_of_le f (le_iSup_of_le hc (le_iSup_of_le hE le_rfl))

/-- At cap zero there is an actual witness in the smooth subclass.
This avoids relying on the convention for an empty supremum in ENNReal. -/
theorem zero_attained (hd : 2 ≤ d) :
    ∃ f : ℝ → Space d → ℝ, JQHL.SmoothInitial f ∧ f 0 = gauss 1 ∧
      (∀ v w, r2 v = r2 w → f 0 v = f 0 w) ∧
      ∀ t, 0 ≤ t → Paper.production (f t) = 0 := by
  have hb : Radial.Blend (1/2) 1 1 := by constructor <;> norm_num
  have h : SmoothDatum (Radial.path (d := d) (1/2) 1 1) := hb.datum hd
  have hj := JQHL.from_smooth h
  have he := (h.slices _ le_rfl).ballDensity_eq
    (ν := densityPath (Radial.path (d := d) (1/2) 1 1)) rfl le_rfl h.smooth.continuous
  have h0 : ballDensity (densityPath (Radial.path (d := d) (1/2) 1 1)) 0 = gauss 1 := by
    rw [he]
    funext x
    simp only [Radial.path,Radial.variance,sub_self,mul_zero,add_zero,Radial.two]
    ring
  refine ⟨_,hj,h0,?_,?_⟩
  · intro v w hv
    rw [h0]
    simp only [gauss,hv]
  intro u hu
  have hw := (Paper.solution_iff hd).mpr hj.toInitialValue
  have hm : Maxwellian (gauss (d := d) 1) := by
    refine ⟨1,1,0,zero_lt_one,zero_lt_one,?_⟩
    simp
  have hup := Paper.no_wait hd hw zero_lt_one hj.unit le_rfl hu
  rw [Paper.production_eq (hw.slices 0 le_rfl),h0,hm.zero hd,mul_zero] at hup
  exact le_antisymm hup bot_le

/-- Enlarging the class of initial densities leaves the supremum unchanged. -/
theorem rough_eq_smooth (hd : 2 ≤ d) (ht : 0 < t) (E : ℝ≥0∞) :
    roughSup d t E = constrained d t E :=
  (rough_optimal hd ht E).trans (optimal hd ht E).symm

#print axioms rough_upper
#print axioms rough_optimal
#print axioms zero_attained
#print axioms rough_eq_smooth

end
end Landau.Velocity.Round
