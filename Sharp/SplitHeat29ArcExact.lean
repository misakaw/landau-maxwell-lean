module
public import Sharp.SplitHeat29ArcFull
public import Sharp.SplitHeat29BandExact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit

/-- The full fixed-time supremum for all times from a dimension-free cutoff. -/
theorem fixed (hd : 2 ≤ d) (ht : 0 < t)
    (hy : 1/10 ≤ scale t) :
    scaledSupremum d t ≤ (d:ℝ)+1 := by
  rcases hd.eq_or_lt with h|h
  · subst d
    norm_num
    exact Planar.fixed ht
  rcases (show 3 ≤ d from h).eq_or_lt with h'|h'
  · subst d
    norm_num
    exact Spatial.fixed ht
  exact (fixed_bound_iff hd ht).mpr (fun _ hw hn => weak_bound h' hw hn ht hy)

/-- All normalized weak initial measures, including singular measures. -/
theorem all_weak (hd : 2 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hy : 1/10 ≤ scale t) : ScaledD ν t ≤ (d:ℝ)+1 :=
  (fixed_bound_iff hd ht).mp (fixed hd ht hy) _ hw hn

/-- Same test data and extended-real production as in the question. -/
theorem physical_bound (hd : 2 ≤ d) (ht : 0 < t)
    (hy : 1/10 ≤ scale t)
    {f : ℝ → Space d → ℝ} (hf : testData f) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  have hu := ENNReal.ofReal_le_ofReal (fixed hd ht hy)
  rw [← Tangent.slice hd ht,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hu
  have ha : Paper.production (f t) ≤ atTime d t := le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  exact (mul_le_mul_right ha _).trans hu

theorem interval (ht : Real.log (10/9)/2 ≤ t) :
    0 < t ∧ 1/10 ≤ scale t := by
  have hl := Real.log_pos (show (1:ℝ)<10/9 by norm_num)
  have he : Real.exp (-2*t) ≤ Real.exp (-Real.log (10/9)) :=
    Real.exp_le_exp.mpr (by linarith only [ht])
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<10/9)] at he
  refine ⟨by linarith only [hl,ht],?_⟩
  unfold scale
  linarith only [he]

theorem late (hd : 2 ≤ d) (ht : Real.log (10/9)/2 ≤ t) :
    scaledSupremum d t ≤ (d:ℝ)+1 :=
  fixed hd (interval ht).1 (interval ht).2

#print axioms fixed
#print axioms all_weak
#print axioms physical_bound
#print axioms late

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
