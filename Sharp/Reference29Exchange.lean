module
public import Sharp.Reference29Match
public import Sharp.Moment29Paths
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Reference
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Roll (Sign Pair)
open Branch (Word)
open March (Grid)
open Vista (hotAt coldAt)
open Flex (Mat)
open Hinge (node root course)
open Intrinsic (initial)
open Recursion (Index State mean cov pack shadow model tilt)
open Matrix (vecMulVec)
open BeamModel (beta)
open scoped BigOperators Matrix
variable {T δ l b r θ : ℝ} {k i j : Fin d} {x u z : Space d}
    {g : Grid T} {σ : Word g.size (Sign d)} {n : ℕ} {w : ℕ → Space d}
open Recursion (leading trailing fixed front back sample Paths pathStep beginAt
  uniform moments euler Data MeshData)
open Loom (Slots atWord)
variable {φ I : ℕ → ℕ} {G : ℕ → Grid T} {W : ℕ → ℕ → Space d}
open Moment (Integral Tracks prior_linear Test Regular)

theorem Approaches.compare (hw : Approaches G W z) (hd : 4 ≤ d) (hT : 0 < T)
    (hg : March.Fine G) (k : Fin d) (x : Space d) (δ : ℝ) (n : ℕ) :
    Tendsto (fun m => moments n (shadow k (G m) x δ (W m)) (G m).size -
      moments n (shadow k (G m) x δ (fun _ => z)) (G m).size) atTop (𝓝 0) := by
  have hm := hw.matching hd hT k (hotAt δ T k x) δ
  have hp := shadow_paths hd hT k G x δ W
  have hq := shadow_paths hd hT k G x δ (fun _ _ => z)
  refine hm.moments (Intrinsic.fine hd hT hg) (n:=n)
    (X:=fun m => moments n (shadow k (G m) x δ (W m)))
    (Y:=fun m => moments n (shadow k (G m) x δ (fun _ => z)))
    (z:=atWord n (beginAt (coldAt δ T k x))) ?_ ?_ ?_
  · exact Eventually.of_forall fun m => (hp m).propagation
      (fun _ _ => Recursion.front_aligned _ _ _ _ _) n
  · exact Eventually.of_forall fun m => (hq m).propagation
      (fun _ _ => Recursion.front_aligned _ _ _ _ _) n
  exact Eventually.of_forall fun m => ⟨(hp m).init n,(hq m).init n⟩

def difference (k : Fin d) (g : Grid T) (x : Space d)
    (δ : ℝ) (w : ℕ → Space d) (z : Space d) : Integral (Index d) :=
  fun f => (𝔼 σ, f (shadow k g x δ w σ g.size)) -
    𝔼 σ, f (shadow k g x δ (fun _ => z) σ g.size)

theorem difference_linear (k : Fin d) (g : Grid T) (x : Space d)
    (δ : ℝ) (w : ℕ → Space d) (z : Space d) : Recursion.Linear (difference k g x δ w z) :=
  (prior_linear (fun σ => shadow k g x δ w σ g.size)).minus
    (prior_linear (fun σ => shadow k g x δ (fun _ => z) σ g.size))

theorem Approaches.exchange (hw : Approaches G W z) (hd : 4 ≤ d) (hT : 0 < T)
    (hg : March.Fine G) (k : Fin d) (x : Space d) (δ : ℝ)
    {D : Test (Index d)} (hf : Regular 0 D) :
    Tendsto (fun m => difference k (G m) x δ (W m) z (D 0)) atTop (𝓝 0) := by
  have ht : Tracks (fun m => difference k (G m) x δ (W m) z) 0 :=
    fun n s => tendsto_pi_nhds.mp (hw.compare hd hT hg k x δ n) s
  exact hf.diff (fun m => difference_linear k (G m) x δ (W m) z) ht tendsto_const_nhds

#print axioms Approaches.compare
#print axioms Approaches.exchange

end Reference
end
end Landau.Sharp
