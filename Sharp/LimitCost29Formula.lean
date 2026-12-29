module
public import Sharp.LimitCost29Product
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

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}
open Moment (Series Read Test Computes combine)
open Recursion (Index State mean velocity cov rate)

open March (Grid)
open Branch (Word)
open Roll (Pair Sign)
variable {G : ℕ → Grid T} {C : ∀ n, Word (G n).size (Pair d)}
    {u : ℕ → ℝ} {D : Space d} {g : Grid T}

def meanCost (k : Fin d) (T δ a b t : ℝ) (X : State d) :=
  Keel.sq (precision k T δ t (cov X)) (adjusted k a b (mean X) (velocity X))

def covCost (k : Fin d) (T δ a b t : ℝ) (X : State d) :=
  let R := corrected k a b (cov X) (rate X)
  let K := precision k T δ t (cov X)
  Matrix.trace (R*K*R*K)/2

def meanFormula (k : Fin d) (T δ ξ a b : ℝ) : Price d :=
  let z := vel k a b
  pair z (applyVec (kernel k T δ ξ) z)

def covFormula (k : Fin d) (T δ ξ a b : ℝ) : Price d :=
  let R := residual k a b
  let K := kernel k T δ ξ
  fun V => trace (times (times (times R K) R) K) V / 2

variable (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
  (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
include hd hT hδ hξ hy

theorem kernel_reads (k : Fin d) :
    MatReads ξ (fun t X => precision k T δ t (cov X)) (kernel k T δ ξ) :=
  kernel_read hd hT hδ hξ hy k

theorem mean_computes (k : Fin d) (a b : ℝ) :
    Computes ξ (meanCost k T δ a b) (meanFormula k T δ ξ a b) := by
  have hz : VecReads ξ (fun _ X => adjusted k a b (mean X) (velocity X))
      (vel k a b) := vel_read ξ k a b
  exact hz.pair ((kernel_reads hd hT hδ hξ hy k).applyVec hz)

theorem cov_computes (k : Fin d) (a b : ℝ) :
    Computes ξ (covCost k T δ a b) (covFormula k T δ ξ a b) := by
  have hr : MatReads ξ (fun _ X => corrected k a b (cov X) (rate X))
      (residual k a b) := residual_read ξ k a b
  have hk := kernel_reads hd hT hδ hξ hy k
  exact (((hr.mul hk).mul hr).mul hk).trace.div 2

#print axioms mean_computes
#print axioms cov_computes

end LimitCost
end
end Landau.Sharp
