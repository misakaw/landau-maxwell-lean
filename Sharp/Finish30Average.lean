module
public import Sharp.Finish30Box
public import Sharp.Delta29Charge
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Closure
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Basin (z c0)
open Rill (frame)
open Delta (At)
open Ledger (quoteAt)

open Sill (Frame State cost hotScale coldScale restore)
open Quarry (bill Param meanParts covParts)
open Splice (moments book)
open LimitCost (meanCost covCost)
open LatticeFlow (avg)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : Fin (q+1)}
  {p : ℝ → Frame} {z₀ : Param}

/-- Linearity only. No positivity of either signed weight system
is used in converting pointwise identities to moment identities. -/
theorem count_mean (a c : ℝ) (P : ι → State q) (W : ℝ → ι → ℝ)
    (hm : ∀ x : State q, meanCost k T δ (2/5) 0 ξ (restore p k c 1 x) =
      c^2 * bill z₀ (Quarry.read a x) meanParts) :
    avg P W 1 (fun x => meanCost k T δ (2/5) 0 ξ (restore p k c 1 x)) =
      c^2 * bill z₀ (moments P W a book 1) meanParts := by
  rw [← Quarry.average_bill]
  unfold LatticeFlow.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hm]
  ring

theorem count_cov (c : ℝ) (P : ι → State q) (W : ℝ → ι → ℝ)
    (hc : ∀ x : State q, covCost k T δ (2/5) 0 ξ (restore p k c 1 x) =
      bill z₀ (Quarry.read 1 x) covParts/2) :
    avg P W 1 (fun x => covCost k T δ (2/5) 0 ξ (restore p k c 1 x)) =
      bill z₀ (moments P W 1 book 1) covParts/2 := by
  rw [← Quarry.average_bill]
  unfold LatticeFlow.avg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [hc,mul_div_assoc]

#print axioms count_mean
#print axioms count_cov

end Closure
end
end Landau.Sharp
