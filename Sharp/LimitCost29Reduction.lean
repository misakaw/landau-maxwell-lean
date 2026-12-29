module
public import Sharp.LimitCost29Two
public import Sharp.ScoreChart29Limit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Vista (Strip)
open Landau.Paper Landau.Paper.TwoBeamAudit
open Landau.Dynamics Landau.Angular Landau.Velocity.Walk
open Dual.SplitHeat

theorem zero (hd : 4 ≤ d) (k : Fin d) (T δ v : ℝ) (hu : Strip d T δ v) (x : Space d) :
    Beryl.Limit k x T δ := by
  cases d with
  | zero => omega
  | succ q => exact ScoreChart.limit_strip hu k x

/-- Only a positive-width estimate is needed, for the fixed drift
pair (2/5, 0). Both parameters are independent of the velocity law
and of the horizon. -/
theorem of_positive [NeZero d] (hd : 4 ≤ d)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v →
      ∀ i, i ≠ k → ∀ ξ ∈ Ioc 0 (scale T), amountAt k i T δ ξ (2/5) 0 ≤ 2) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  exact of_two hd (zero hd) fun k T δ v hu => ⟨2/5,0,by norm_num,hp k T δ v hu⟩

#print axioms zero
#print axioms of_positive

end LimitCost
end
end Landau.Sharp
