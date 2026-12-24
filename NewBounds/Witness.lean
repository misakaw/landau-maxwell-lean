module

public import NewBounds.Finite

@[expose] public section

namespace Landau.Velocity.Escape
open MeasureTheory Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {t A : ℝ}

theorem smooth_witness (hd : 2 ≤ d) (ht : 0 < t) (hA : 0 < A)
    (hu : A < scaledSupremum d t) :
    ∃ (n : ℕ) (f : ℝ → Space d → ℝ), JQHL.SmoothInitial f ∧
      closedD (f 0) ≤ n ∧ ENNReal.ofReal (decayCap A t) < closedD (f t) := by
  by_contra! h
  have hl : JQHL.supremum d t ≤ ENNReal.ofReal (decayCap A t) := by
    rw [← exhaust hd ht.le]
    exact iSup_le fun n => iSup_le fun f => iSup_le fun hf => iSup_le fun hb => h n f hf hb
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rw [decayCap, ENNReal.toReal_ofReal (by positivity)] at hb
  exact hu.not_ge (by rw [scaledSupremum, mul_comm]; exact (le_div_iff₀ he).mp hb)

theorem beats_radial (hd : 2 ≤ d) (ht : 0 < t) (ha : (d:ℝ) < A)
    (hu : A < scaledSupremum d t) :
    ∃ (n : ℕ) (f : ℝ → Space d → ℝ), JQHL.SmoothInitial f ∧
      closedD (f 0) ≤ n ∧
      ¬ (∀ v w, r2 v = r2 w → f 0 v = f 0 w) ∧
      Round.constrained d t ⊤ < ENNReal.ofReal (decayCap A t) ∧
      ENNReal.ofReal (decayCap A t) < closedD (f t) ∧
      ∀ B : ℝ≥0∞, n ≤ B → closedD (f t) ≤ capped d t B := by
  have hp := lt_of_le_of_lt (Nat.cast_nonneg _) ha
  obtain ⟨n,f,hf,hb,hl⟩ := smooth_witness hd ht hp hu
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hr : Round.constrained d t ⊤ < ENNReal.ofReal (decayCap A t) := by
    rw [Round.optimal hd ht, extendedDecayProfile_top ht, decayCap, decayCap]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (div_lt_div_of_pos_right ha he)
  refine ⟨n,f,hf,hb,?_,hr,hl,fun B hB =>
    le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le (hb.trans hB) le_rfl))⟩
  intro hrad
  exact (hr.trans hl).not_ge (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le hrad (le_iSup_of_le le_top le_rfl))))

end
end Landau.Velocity.Escape
