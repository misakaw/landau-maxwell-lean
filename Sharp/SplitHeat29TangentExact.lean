module
public import Sharp.SplitHeat29TangentInterval
public import Sharp.SplitHeat29TangentDefect
public import Sharp.Spin29UniformClose
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

open Landau.Paper Landau.Paper.TwoBeamAudit

/-- The dimension-dependent interval is uniform over every normalized
weak solution. The deficit also controls distance to a line. -/
theorem quantitative (hd : 3 ≤ d) :
    ∃ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
        ∃ w : Space d, r2 w = 1 ∧ ScaledD ξ t + t/4 +
          min ε (1/32*(Thin.transverse (ξ 0) w / order d / t)) ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  exact weak_of_spin hd (spin hd)

/-- Strict improvement for the full fixed-time supremum in d ≥ 3. -/
theorem fixed (hd : 3 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t + t/4 ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  exact fixed_of_spin hd (spin hd)

theorem fixed_cap (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ (d:ℝ)+1 := by
  rcases hd.eq_or_lt with h|h
  · subst d
    filter_upwards [self_mem_nhdsWithin] with t ht
    norm_num
    exact Planar.fixed ht
  filter_upwards [self_mem_nhdsWithin,fixed h] with t ht hh
  have hp : 0 < t := ht
  linarith only [hh,hp]

theorem weak_bound (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ScaledD ξ t ≤ (d:ℝ)+1 := by
  filter_upwards [self_mem_nhdsWithin,fixed_cap hd] with t ht hh
  exact (fixed_bound_iff hd ht).mp hh

/-- No restrictions on test data beyond the original definition. -/
theorem physical_bound (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ (d:ℝ≥0∞)+1 := by
  filter_upwards [self_mem_nhdsWithin,fixed_cap hd] with t ht hh
  intro f hf
  have hu := ENNReal.ofReal_le_ofReal hh
  rw [← slice hd ht,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hu
  have ha : Paper.production (f t) ≤ atTime d t := le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  exact (mul_le_mul_right ha _).trans hu

/-- Sharp physical constant on every sufficiently short initial interval,
with the same interval for all admissible data. -/
theorem sharp (hd : 2 ≤ d) :
    ∃ a > (0:ℝ), ∀ b ∈ Ioc 0 a, shortSup d b = (d:ℝ≥0∞)+1 :=
  initial_of_bound hd (fixed_cap hd)

theorem stability (hd : 3 ≤ d) :
    ∃ a > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      ∃ w : Space d, r2 w = 1 ∧ ∀ t ∈ Ioc 0 a,
        Thin.actual f t + t/4 +
          min ε (1/32*(Thin.transverse (densityMeasure (f 0)) w / order d / t)) ≤
            (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  exact stability_of_spin hd (spin hd)

theorem defect (hd : 3 ≤ d) :
    ∃ a > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℝ → Space d → ℝ, testData f →
      ∃ w : Space d, r2 w = 1 ∧ ∀ t ∈ Ioc 0 a,
        (d:ℝ)+1-Thin.actual f t ≤ ε →
          Thin.transverse (densityMeasure (f 0)) w ≤
            32*order d*t*((d:ℝ)+1-Thin.actual f t-t/4) := by
  let : NeZero d := ⟨by omega⟩
  exact defect_of_spin hd (spin hd)

#print axioms quantitative
#print axioms fixed
#print axioms fixed_cap
#print axioms weak_bound
#print axioms physical_bound
#print axioms sharp
#print axioms stability
#print axioms defect

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
