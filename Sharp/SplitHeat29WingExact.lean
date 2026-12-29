module
public import Sharp.SplitHeat29WingWeak
public import Sharp.SplitHeat29BandExact
public import Sharp.Peak29FixedCombined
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

open Landau.Paper Landau.Paper.TwoBeamAudit

/-- Eight times the mean squared distance from each line must dominate
a parabola in the terminal clock. -/
def wide (μ : Measure (Space d)) (t : ℝ) : Prop :=
  ∀ w : Space d, r2 w = 1 → (d:ℝ)*scale t*(1-10*scale t) ≤ 8*Thin.transverse μ w

theorem from_uniform (h : ∀ w : Space d, r2 w = 1 →
    (d:ℝ)/320 ≤ Thin.transverse μ w) : wide μ t := by
  intro w hw
  linarith only [h w hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (20*scale t-1))]

theorem all_weak (hd : 2 ≤ d) (hv : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (hy : scale t ≤ 1/3) (ha : wide (ν 0) t) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  rcases le_total (1/10:ℝ) (scale t) with h|h
  · exact Band.all_weak hd hv hn ht ⟨h,hy⟩
  rcases hd.eq_or_lt with h'|h'
  · subst d
    exact (fixed_bound_iff hd ht).mp (by norm_num;exact Planar.fixed ht) _ hv hn
  rcases (show 3 ≤ d from h').eq_or_lt with h''|h''
  · subst d
    exact (fixed_bound_iff hd ht).mp (by norm_num;exact Spatial.fixed ht) _ hv hn
  exact weak_bound h'' hv hn ht h ha

theorem physical_bound (hd : 2 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/3)
    {f : ℝ → Space d → ℝ} (hf : testData f) (ha : wide (densityMeasure (f 0)) t) :
    ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  obtain ⟨ξ,hv,hn,h₀,hx⟩ := Peak.Fixed.physical hd hf ht
  have h := all_weak hd hv hn ht hy (by rw [h₀];exact ha)
  rw [hx] at h
  have hu := ENNReal.ofReal_le_ofReal h
  rw [Thin.actual_eq hd hf ht,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hu
  exact hu

/-- A violation requires one and the same direction to have small
transverse energy and to satisfy the strict clock-dependent test. -/
theorem failure (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ t ∈ Ioc (0:ℝ) (1/5), (d:ℝ)+1 < ScaledD ξ t →
        scale t < 1/10 ∧ ∃ w : Space d, r2 w = 1 ∧
          b < Thin.transverse (ξ 0) w ∧ Thin.transverse (ξ 0) w < (d:ℝ)/320 ∧
          8*Thin.transverse (ξ 0) w < (d:ℝ)*scale t*(1-10*scale t) := by
  obtain ⟨b,hb,h⟩ := Peak.Fixed.close hd
  refine ⟨b,hb,?_⟩
  intro ξ hv hn t ht hu
  have hy := one_fifth ht.2
  have hp := positive ht.1
  have ha : ¬ wide (ξ 0) t := fun hw => hu.not_ge (all_weak hv.dim hv hn ht.1 hy hw)
  unfold wide at ha
  push Not at ha
  obtain ⟨w,hw,hh⟩ := ha
  refine ⟨lt_of_not_ge (fun h' => hu.not_ge (Band.all_weak hv.dim hv hn ht.1 ⟨h',hy⟩)),
    w,hw,?_,?_,hh⟩
  · by_contra! hn'
    linarith only [h ξ hv hn w hw hn' t ht,hu,hp]
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (20*scale t-1))]

#print axioms from_uniform
#print axioms all_weak
#print axioms physical_bound
#print axioms failure

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
