module
public import Sharp.Quoted30Blocks
public import Sharp.Ledger30Cost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quoted
variable {d : ℕ}

open Sill (Frame State restore)
open Quarry (bill read meanParts covParts pk pv pa pg pw pt pz pj arr)
open SingleAxis (block join)
open Ledger (quoteAt)
open LimitCost (meanCost covCost)
open scoped Matrix
variable {q : ℕ} [NeZero q] {p : ℝ → Frame} {k : Fin (q+1)} {T δ ξ : ℝ}

variable (hp : ∀ x : State q,
  Hinge.precision k T δ ξ ((p 1).main k 1 x) =
    block k ((1-(p 1).S*(p 1).N*Sill.tr x.C)/(p 1).m)
      (fun i => -((p 1).N/(p 1).m)*x.R i)
      (fun i j => Sill.diag i j+((p 1).N*(p 1).B/(p 1).m)*x.C i j))

include hp
theorem adjusted (a c : ℝ) (x : State q) :
    meanCost k T δ (2/5) 0 ξ (restore p k c 1 x) =
      c^2 * bill (quoteAt (p 1)) (read a x) meanParts := by
  rw [meanCost,Ledger.restore_cov_eq_main,Ledger.restore_adjusted_mean_eq_join,
    hp,precision,shifted]
  exact Quarry.matrix_mean _ _ _ _ _

theorem variance (hl : (p 1).l = 0) (c : ℝ) (x : State q) :
    covCost k T δ (2/5) 0 ξ (restore p k c 1 x) =
      bill (quoteAt (p 1)) (read 1 x) covParts/2 := by
  rw [covCost,Ledger.restore_cov_eq_main,Ledger.restore_rate_eq_tangent,
    hp,precision,tangent _ _ _ hl]
  exact Quarry.matrix_cov _ _ _ _

#print axioms adjusted
#print axioms variance

end Quoted
end
end Landau.Sharp
