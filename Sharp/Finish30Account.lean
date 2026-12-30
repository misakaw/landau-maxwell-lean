module
public import Sharp.Finish30Average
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

/-- The true positive-width expectation is bounded by the certified
terminal expression, once the pointwise matrix expansions are supplied. -/
theorem account (hu : Strip (q+1) T δ v) (hξ : ξ ∈ Ioc 0 (scale T))
    (k : Fin (q+1)) (i : Fin q)
    (hp : Market.Within z₀ (6*beta (q+1)-1))
    (hm : ∀ a c (x : State q),
      meanCost k T δ (2/5) 0 ξ (restore (frame (q+1) (δ/scale T) ξ) k c 1 x) =
        c^2 * bill z₀ (Quarry.read a x) meanParts)
    (hc : ∀ c (x : State q),
      covCost k T δ (2/5) 0 ξ (restore (frame (q+1) (δ/scale T) ξ) k c 1 x) =
        bill z₀ (Quarry.read 1 x) covParts/2) :
    LimitCost.amountAt k (k.succAbove i) T δ ξ (2/5) 0 ≤ 2 := by
  obtain ⟨ι,κ,hι,hκ,P,W,Q,V,hP,hQ,he⟩ := Rill.realize hu hξ k i
  rw [he]
  simp only [Sill.cost]
  rw [count_mean 1 _ P W (hm 1 _),count_mean 0 _ Q V (hm 0 _),count_cov _ P W (hc _)]
  simpa only [mul_assoc] using Delta.charge hu hξ hp hP hQ

#print axioms account

end Closure
end
end Landau.Sharp
