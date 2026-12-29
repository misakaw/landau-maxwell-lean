module
public import Sharp.LimitCost29Formula
public import Sharp.Moment29Paths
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
open Moment (terminal lastJet)
open Keel (vertex)
open Hinge (cost average)

/-- The two means are read on separate input labels. The covariance
term does not involve that label and is read on the first one. -/
def corner (k i : Fin d) (T δ ξ a b : ℝ) :=
  ((d:ℝ)-order d*δ)*meanFormula k T δ ξ a b (terminal k (Keel.unit k) T δ ξ) +
  (order d*δ)*meanFormula k T δ ξ a b (terminal k (Keel.unit i) T δ ξ) +
  covFormula k T δ ξ a b (terminal k (Keel.unit k) T δ ξ)

theorem corner_path (k i : Fin d) (hi : i ≠ k) (g : Grid T) (δ t a b : ℝ)
    (c : Word g.size (Pair d)) (σ : Word g.size (Sign d)) :
    cost k g δ t a b (vertex k δ i) c σ =
      ((d:ℝ)-order d*δ)*meanCost k T δ a b t (lastJet k g c (Keel.unit k) δ t σ) +
      (order d*δ)*meanCost k T δ a b t (lastJet k g c (Keel.unit i) δ t σ) +
      covCost k T δ a b t (lastJet k g c (Keel.unit k) δ t σ) := by
  simp only [Hinge.cost,Hinge.price,Hinge.vertex_sum k i hi]
  rfl

theorem corner_average (k i : Fin d) (hi : i ≠ k) (g : Grid T) (δ t a b : ℝ)
    (c : Word g.size (Pair d)) :
    average k g δ t a b (vertex k δ i) c =
      ((d:ℝ)-order d*δ)*(𝔼 σ, meanCost k T δ a b t (lastJet k g c (Keel.unit k) δ t σ)) +
      (order d*δ)*(𝔼 σ, meanCost k T δ a b t (lastJet k g c (Keel.unit i) δ t σ)) +
      𝔼 σ, covCost k T δ a b t (lastJet k g c (Keel.unit k) δ t σ) := by
  simp only [Hinge.average,corner_path k i hi,Finset.expect_add_distrib,← Finset.mul_expect]

theorem corner_limit (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10) (hg : March.Fine G)
    (ha : Tendsto u atTop (𝓝 ξ)) (k i : Fin d) (hi : i ≠ k) (a b : ℝ)
    (C : ∀ n, Word (G n).size (Pair d)) :
    Tendsto (fun n => average k (G n) δ (u n) a b (vertex k δ i) (C n))
      atTop (𝓝 (corner k i T δ ξ a b)) := by
  have hm := (mean_computes hd hT hδ hξ hy k a b).ordinary hd hT hδ hg hξ ha k C
  have hc := (cov_computes hd hT hδ hξ hy k a b).ordinary hd hT hδ hg hξ ha k C
  simp only [corner_average k i hi,corner]
  exact (((hm (Keel.unit k)).const_mul _).add
    ((hm (Keel.unit i)).const_mul _)).add (hc (Keel.unit k))

#print axioms corner_path
#print axioms corner_limit

end LimitCost
end
end Landau.Sharp
