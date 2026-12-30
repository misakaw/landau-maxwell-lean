module
public import Sharp.Finish30Region
public import Sharp.Finish30Dynamic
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

/-- All thirteen enclosures for the physical frame, including the
terminal width. There are no coefficient assumptions on the input. -/
theorem parameters (hu : Strip d T δ v) (hξ : ξ ∈ Ioc 0 (scale T)) :
    Market.Within (quoteAt (frame d (δ/scale T) ξ 1)) (6*beta d-1) ∧
      (frame d (δ/scale T) ξ 1).l = 0 := by
  have hj := Ioc_subset_Icc_self (Rectangle.small hu.dim)
  have hs := (Facet.rectangle hu hξ).1
  have hsys := norm_system (beta d) hj.1 hj.2
  exact covered hu hξ (scalar hsys hj hs
    (fun _ h => Basin.normE_eq_z h) (fun _ h => Basin.normF_eq_c0 hj.1 h))

#print axioms parameters

end Closure
end
end Landau.Sharp
