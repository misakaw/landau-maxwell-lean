module
public import Sharp.Delta29Quote
public import Sharp.Delta29Basin
public import Sharp.Delta29Local
public import Sharp.Facet29Checked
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

/-- Lift the scalar estimates to every coefficient of the terminal
matrices on the actual time strip. -/
theorem covered (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T))
    (ha : At (beta d) (z (beta d)) (c0 (beta d)) (Intrinsic.width d ξ)) :
    Market.Within (quoteAt (frame d (δ/scale T) ξ 1)) (6*beta d-1) ∧
      (frame d (δ/scale T) ξ 1).l = 0 := by
  have hr := Delta.linked hu hξ (Delta.basin hu.dim) ha
  rw [hr.quote]
  exact ⟨Delta.controlled hu hξ Facet.checked ha hr,hr.tangent⟩

#print axioms covered

end Closure
end
end Landau.Sharp
