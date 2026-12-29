module
public import Sharp.LimitCost29Formula
public import Sharp.Moment29Degree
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
open Moment (Degree)
variable {m n : ℕ} {P Q : MatPrice d} {z w : VecPrice d}

theorem deg_times (hp : ∀ i j, Degree m (P i j)) (hq : ∀ i j, Degree n (Q i j))
    (i j : Fin d) : Degree (m+n) (times P Q i j) :=
  Degree.sum (F:=fun l => combine (P i l) (Q l j)) _ (fun l => (hp i l).mul (hq l j))

theorem deg_applyVec (hp : ∀ i j, Degree m (P i j)) (hz : ∀ i, Degree n (z i))
    (i : Fin d) : Degree (m+n) (applyVec P z i) :=
  Degree.sum (F:=fun l => combine (P i l) (z l)) _ (fun l => (hp i l).mul (hz l))

theorem deg_pair (hz : ∀ i, Degree m (z i)) (hw : ∀ i, Degree n (w i)) :
    Degree (m+n) (pair z w) :=
  Degree.sum (F:=fun i => combine (z i) (w i)) _ (fun i => (hz i).mul (hw i))

theorem deg_trace (hp : ∀ i j, Degree m (P i j)) : Degree m (trace P) :=
  Degree.sum (F:=fun i => P i i) _ (fun i => hp i i)

theorem deg_vel (k : Fin d) (a b : ℝ) (i : Fin d) : Degree 1 (vel k a b i) :=
  (Degree.coord (Index.vel i)).minus ((Degree.coord (Index.pos i)).left (split k a b i))

theorem deg_residual (k : Fin d) (a b : ℝ) (i j : Fin d) :
    Degree 1 (residual k a b i j) :=
  (Degree.coord (Index.rate i j)).minus
    ((Degree.coord (Index.cov i j)).left (split k a b i + split k a b j))

theorem deg_kernel (k : Fin d) (T δ ξ : ℝ) (i j : Fin d) :
    Degree 1 (kernel k T δ ξ i j) :=
  (((Degree.one (Index d)).mono (Nat.zero_le 1)).left (intercept k T δ ξ i j)).minus
    ((Degree.coord (Index.cov i j)).left (slope k T δ ξ i j))

theorem deg_mean (k : Fin d) (T δ ξ a b : ℝ) :
    Degree 3 (meanFormula k T δ ξ a b) :=
  deg_pair (deg_vel k a b) (deg_applyVec (deg_kernel k T δ ξ) (deg_vel k a b))

theorem deg_cov (k : Fin d) (T δ ξ a b : ℝ) :
    Degree 4 (covFormula k T δ ξ a b) := by
  have hr := deg_residual k a b
  have hk := deg_kernel k T δ ξ
  exact (deg_trace (deg_times (deg_times (deg_times hr hk) hr) hk)).div 2

#print axioms deg_mean
#print axioms deg_cov

end LimitCost
end
end Landau.Sharp
