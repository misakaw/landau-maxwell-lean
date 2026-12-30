module
public import Sharp.Optimal30Exact
public import Sharp.Optimal30Mass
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
variable {f₀ : V d → ℝ} {m s : ℝ}

/-- A sharp cap at arbitrary positive mass, allowing infinite initial
production. The numerator is independent of the initial energy. -/
theorem physical (hd : 2 ≤ d) (h : Paper.Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) (hs : 0 ≤ s) (hst : s < t) :
    Paper.scaled m (f t) ≤
      ENNReal.ofReal (((d:ℝ)+1)/(Real.exp (2*m*(t-s))-1)) :=
  physical_of_weak hd (least_weak hd).1 (by positivity) h hm hmass hs hst

/-- Uniform optimality over all masses and observation intervals. -/
theorem least_physical (hd : 2 ≤ d) :
    IsLeast (physicalConstants d) ((d:ℝ)+1) :=
  ⟨fun _ _ _ _ _ h hm hmass hs hst => physical hd h hm hmass hs hst,
    fun _ h => physical_lower hd h⟩

/-- Exact range of admissible physical cap constants. -/
theorem physical_iff (hd : 2 ≤ d) :
    C ∈ physicalConstants d ↔ (d:ℝ)+1 ≤ C := by
  refine ⟨physical_lower hd, ?_⟩
  intro hC g g₀ a r u h ha hm hr hu
  have hp : 0 < Real.exp (2*a*(u-r))-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (sub_pos.mpr hu)))
  exact (physical hd h ha hm hr hu).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC hp.le))

#print axioms physical
#print axioms least_physical
#print axioms physical_iff

end Optimal
end
end Landau.Sharp
