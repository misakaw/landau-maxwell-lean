module
public import Sharp.Pulse28Conclusion
public import Sharp.Target
public import Sharp.Supremum
public import Sharp.SharpStatement28
public import Sharp.FixedBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Planar

open Landau.Dynamics Landau.Paper Landau.Paper.TwoBeamAudit

/-- The unrestricted all-time planar constant. -/
theorem sharp : Twin.bestConstant 2 = 3 := Pulse.planar

/-- The upper bound holds even for weak solutions with normalized
measure data. No smoothness or ellipticity at time zero is required. -/
theorem weak_bound {ξ : Curve 2} (hw : Weak ξ) (hn : Normalized (ξ 0)) (ht : 0 < t) :
    ScaledD ξ t ≤ 3 :=
  unframe_bound ((supremum_iff (d:=2) le_rfl).mp sharp.le) hw hn ht

theorem fixed (ht : 0 < t) : scaledSupremum 2 t ≤ 3 :=
  (fixed_bound_iff le_rfl ht).mpr fun _ hw hn => weak_bound hw hn ht

/-- Every positive time and all six original conditions on the density. -/
theorem bound {f : ℝ → V 2 → ℝ} (hf : testData f) (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 3 := by
  have hc : Cap 2 := (real_iff le_rfl).mp (by norm_num [sharp])
  have hu := hc f hf t ht
  norm_num at hu
  exact hu

/-- Smooth admissible witnesses at every sufficiently small positive time. -/
theorem approach {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f : ℝ → V 2 → ℝ, testData f ∧
      3-ε < (Real.exp (2*t)-1) * (Paper.production (f t)).toReal := by
  have hu := smooth_near_sharp (d:=2) le_rfl hε
  norm_num at hu
  exact hu

/-- The same sharp constant for the original supremum in extended reals. -/
theorem exact_value : allTimes 2 = 3 := by
  have h := (real_iff_extended (d:=2) le_rfl).mp (by norm_num [sharp])
  norm_num at h
  exact h

#print axioms sharp
#print axioms weak_bound
#print axioms fixed
#print axioms bound
#print axioms approach
#print axioms exact_value

end Planar

end
end Landau.Sharp
