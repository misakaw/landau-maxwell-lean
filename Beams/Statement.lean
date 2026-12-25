module

public import Beams.Results

@[expose] public section

/- Independent statement audit. All suprema here are computed in the
extended nonnegative reals using just the physical formulation. -/

namespace Landau.Paper.TwoBeamAudit
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {f : ℝ → V d → ℝ}

def testData (f : ℝ → V d → ℝ) : Prop :=
  Solution f (f 0) ∧ ContDiff ℝ ∞ (f 0) ∧ (∀ v, 0 < f 0 v) ∧
  (∫ v, f 0 v) = 1 ∧ (∀ i, (∫ v, f 0 v * v i) = 0) ∧
  (∫ v, f 0 v * radiusSq v) = d

def atTime (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → V d → ℝ) (_ : testData f), production (f t)

def allTimes (d : ℕ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (Real.exp (2*t)-1) * atTime d t

theorem same_class (hd : 2 ≤ d) : testData f ↔ Velocity.JQHL.SmoothInitial f := by
  constructor
  · rintro ⟨h,hs,hp,hu,hc,ht⟩
    exact ⟨(solution_iff hd).mp h,hs,hp,hu,hc,ht⟩
  intro h
  exact ⟨(solution_iff hd).mpr h.toInitialValue,h.smooth,h.pos,h.unit,h.centered,h.energy⟩

theorem same_production (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    atTime d t = Velocity.JQHL.supremum d t := by
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun h => ?_
    rw [production_eq (h.1.slices t ht.le)]
    exact le_iSup_of_le f (le_iSup_of_le ((same_class hd).mp h) le_rfl)
  refine iSup_le fun f => iSup_le fun h => ?_
  have he := (same_class hd).mpr h
  rw [← production_eq (he.1.slices t ht.le)]
  exact le_iSup_of_le f (le_iSup_of_le he le_rfl)

theorem same_constant (hd : 2 ≤ d) :
    allTimes d = ENNReal.ofReal (Velocity.Twin.bestConstant d) := by
  have hb : BddAbove (Velocity.scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Velocity.Improved.bound d, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Velocity.Improved.all_times hd hu
  have he (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (Velocity.scaledSupremum d t) =
      ENNReal.ofReal (Real.exp (2*t)-1) * atTime d t := by
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
    have hf := (Velocity.fixed_time_bounds (Velocity.static_estimate hd) hd ht).1
    rw [Velocity.scaledSupremum,same_production hd ht,ENNReal.ofReal_mul hp.le,
      ENNReal.ofReal_toReal hf]
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [← he t ht]
    exact ENNReal.ofReal_le_ofReal (le_csSup hb ⟨t,ht,rfl⟩)
  by_cases hinf : allTimes d = ⊤
  · rw [hinf]
    exact le_top
  have hbound : Velocity.Twin.bestConstant d ≤ (allTimes d).toReal := by
    unfold Velocity.Twin.bestConstant
    refine csSup_le ⟨_, (1:ℝ), mem_Ioi.mpr zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t at ht
    have h : ENNReal.ofReal (Velocity.scaledSupremum d t) ≤ allTimes d := by
      rw [he t ht]
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
    have hn : 0 ≤ Velocity.scaledSupremum d t := mul_nonneg hp.le ENNReal.toReal_nonneg
    simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono hinf h
  exact (ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_toReal hinf)

/-- Equation (7) and Proposition 8 with extended suprema throughout. -/
theorem extended_bounds (hd : 2 ≤ d) :
    (d:ℝ≥0∞) + 1 ≤ allTimes d ∧
      allTimes d ≤ ENNReal.ofReal (Velocity.Improved.bound d) ∧ allTimes d ≠ ⊤ := by
  rw [same_constant hd]
  obtain ⟨l,u⟩ := Velocity.Twin.proposition_eight hd
  refine ⟨?_, ENNReal.ofReal_le_ofReal u, ENNReal.ofReal_ne_top⟩
  simpa only [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal l

#print axioms same_class
#print axioms same_production
#print axioms same_constant
#print axioms extended_bounds

end
end Landau.Paper.TwoBeamAudit
