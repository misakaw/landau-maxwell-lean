module
public import Beams.Statement

@[expose] public section
namespace Landau.Sharp
open Landau.Paper Landau.Paper.TwoBeamAudit Landau.Velocity
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
variable {d : ℕ}

/-- The exact pointwise upper bound on the original class of initial densities.
No restrictions on covariance, moments above order two, or the time interval. -/
def Cap (d : ℕ) : Prop :=
  ∀ (f : ℝ → V d → ℝ), testData f → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ (d : ℝ≥0∞) + 1

/-- Equality in the extended formulation is equivalent to the individual bounds.
The reverse direction includes the two-beam lower bound. -/
theorem extended_iff (hd : 2 ≤ d) :
    allTimes d = (d : ℝ≥0∞) + 1 ↔ Cap d := by
  constructor
  · intro h f hf t ht
    have ha : Paper.production (f t) ≤ atTime d t :=
      le_iSup_of_le f (le_iSup_of_le hf le_rfl)
    have hb : ENNReal.ofReal (Real.exp (2*t)-1) * atTime d t ≤ allTimes d :=
      le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    exact (mul_le_mul_right ha _).trans (hb.trans_eq h)
  intro h
  refine le_antisymm ?_ (extended_bounds hd).1
  refine iSup_le fun t => iSup_le fun ht => ?_
  unfold atTime
  rw [ENNReal.mul_iSup]
  exact iSup_le fun f => by
    rw [ENNReal.mul_iSup]
    exact iSup_le fun hf => h f hf t ht

/-- Bridge from the published real supremum to the extended formulation. -/
theorem real_iff_extended (hd : 2 ≤ d) :
    Twin.bestConstant d = (d : ℝ) + 1 ↔ allTimes d = (d : ℝ≥0∞) + 1 := by
  rw [same_constant hd]
  have hn : 0 ≤ (d : ℝ) + 1 := by positivity
  have hb := hn.trans (Twin.proposition_eight hd).1
  have he : ENNReal.ofReal ((d:ℝ)+1) = (d : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [← he]
  exact (ENNReal.ofReal_eq_ofReal_iff hb hn).symm

theorem real_iff (hd : 2 ≤ d) : Twin.bestConstant d = (d : ℝ) + 1 ↔ Cap d :=
  (real_iff_extended hd).trans (extended_iff hd)

/-- If the proposed value fails, a single admissible smooth positive datum
and a strictly positive time give a strict violation. -/
theorem counterexample_iff (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d : ℝ) + 1 ↔
    ∃ (f : ℝ → V d → ℝ), testData f ∧ ∃ t : ℝ, 0 < t ∧
      (d : ℝ≥0∞) + 1 < ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) := by
  rw [Ne, real_iff hd, Cap]
  push Not
  rfl

#print axioms real_iff
#print axioms counterexample_iff
end
end Landau.Sharp
