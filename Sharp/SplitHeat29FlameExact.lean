module
public import Sharp.SplitHeat29FlameWeak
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle Landau.Paper Landau.Paper.TwoBeamAudit
variable {t : ℝ}

/-- The full fixed-time supremum for all times from a dimension-free cutoff. -/
theorem fixed (hd : 2 ≤ d) (ht : 0 < t)
    (hy : 1 ≤ 10*scale t+scale t^2) :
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
    (hy : 1 ≤ 10*scale t+scale t^2) : ScaledD ν t ≤ (d:ℝ)+1 :=
  (fixed_bound_iff hd ht).mp (fixed hd ht hy) _ hw hn

/-- Same test data and extended-real production as in the question. -/
theorem physical_bound (hd : 2 ≤ d) (ht : 0 < t)
    (hy : 1 ≤ 10*scale t+scale t^2)
    {f : ℝ → Space d → ℝ} (hf : testData f) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  have hu := ENNReal.ofReal_le_ofReal (fixed hd ht hy)
  rw [← Tangent.slice hd ht,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hu
  have ha : Paper.production (f t) ≤ atTime d t := le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  exact (mul_le_mul_right ha _).trans hu

theorem after_root (hd : 2 ≤ d) (ht : 0 < t)
    (hy : Real.sqrt 26-5 ≤ scale t) :
    scaledSupremum d t ≤ (d:ℝ)+1 := by
  apply fixed hd ht
  have he : Real.sqrt 26 ≤ 5 + scale t := by linarith only [hy]
  linarith only [(Real.sqrt_le_iff.mp he).2]

theorem physical_tube (hd : 4 ≤ d) (ht : 0 < t)
    {f : ℝ → Space d → ℝ} (hf : testData f) {w : Space d} (hw : r2 w = 1)
    (he : 8*Thin.transverse (densityMeasure (f 0)) w ≤ (d:ℝ)*scale t^3) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨ξ,hv,hn,h₀,hx⟩ := Peak.Fixed.physical hd' hf ht
  have h := tube hd hv hn ht hw (by rw [h₀]; exact he)
  rw [hx] at h
  have hu := ENNReal.ofReal_le_ofReal h
  rw [Thin.actual_eq hd' hf ht,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hu
  exact hu

/-- The same line witnesses all bounds at once. Every line has
strictly more than the explicit lower limit on transverse energy. -/
theorem failure (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ t, 0 < t → (d:ℝ)+1 < ScaledD ξ t →
        10*scale t+scale t^2 < 1 ∧
        (∀ w : Space d, r2 w = 1 → (d:ℝ)*scale t^3 < 8*Thin.transverse (ξ 0) w) ∧
        ∃ w : Space d, r2 w = 1 ∧ Arc.thinSpot d b t (Thin.transverse (ξ 0) w) := by
  obtain ⟨b,hb,h⟩ := Arc.failure hd
  refine ⟨b,hb,?_⟩
  intro ξ hv hn t ht hx
  refine ⟨lt_of_not_ge fun hy => hx.not_ge (weak_bound hd hv hn ht hy),?_,
    h ξ hv hn t ht hx⟩
  exact fun _ hw => lt_of_not_ge fun he => hx.not_ge (tube hd hv hn ht hw he)

#print axioms fixed
#print axioms after_root
#print axioms all_weak
#print axioms physical_bound
#print axioms physical_tube
#print axioms failure

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
