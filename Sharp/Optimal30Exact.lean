module
public import Sharp.Optimal30Class
public import Sharp.Finish30Positive
public import Sharp.Planar28Exact
public import Sharp.Spatial29Exact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Optimal
variable {d : ℕ}

open Landau.Velocity.Walk Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit
variable {ν : Curve d} {t C : ℝ} {f : ℝ → V d → ℝ}

/-- The supremum over all times and all admissible initial densities. -/
theorem exact_value (hd : 2 ≤ d) : allTimes d = (d:ℝ≥0∞)+1 := by
  rcases show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega with rfl | rfl | h
  · norm_num [Planar.exact_value]
  · norm_num [Spatial.exact_value]
  exact Closure.higher h

/-- The original real-valued best constant. -/
theorem sharp (hd : 2 ≤ d) : Twin.bestConstant d = (d:ℝ)+1 :=
  (real_iff_extended hd).mpr (exact_value hd)

theorem bound (hd : 2 ≤ d) (hf : testData f) (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ (d:ℝ≥0∞)+1 :=
  (extended_iff hd).mp (exact_value hd) f hf t ht

/-- Every nonempty initial interval has the same least upper constant. -/
theorem least_on_every_interval (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    IsLeast (upperConstants d T) ((d:ℝ)+1) :=
  interval_of_cap hd ((extended_iff hd).mp (exact_value hd)) hT

/-- The least constant also holds for normalized weak solutions,
including singular initial measures. -/
theorem least_weak (hd : 2 ≤ d) :
    IsLeast {C : ℝ | ∀ μ : Curve d, Weak μ → Normalized (μ 0) →
      ∀ s, 0 < s → ScaledD μ s ≤ C} ((d:ℝ)+1) :=
  weak_of_sharp hd (sharp hd)

theorem weak_bound (hd : 2 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t) :
    ScaledD ν t ≤ (d:ℝ)+1 :=
  (least_weak hd).1 ν hw hn t ht

theorem fixed (hd : 2 ≤ d) (ht : 0 < t) :
    scaledSupremum d t ≤ (d:ℝ)+1 :=
  (fixed_bound_iff hd ht).mpr fun _ hw hn => weak_bound hd hw hn ht

#print axioms exact_value
#print axioms sharp
#print axioms bound
#print axioms least_on_every_interval
#print axioms least_weak
#print axioms weak_bound
#print axioms fixed

end Optimal
end
end Landau.Sharp
