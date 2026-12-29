module
public import Sharp.Recursion29Stage
public import Sharp.Recursion29Continuous
public import Sharp.Recursion29Zero
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Flex (Mat)
open Roll (Sign)
open Hinge (Fixed pull)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ}
open March (Grid)
open Branch (Word)
open Roll (Pair)
open Hinge (course course_fixed node root)
variable {T r : ℝ} {G : ℕ → Grid T}
    {C : ∀ n, Word (G n).size (Pair d)}
    {φ i₀ : ℕ → ℕ}
variable {ξ δ : ℝ} {a : ℕ → ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Hinge (Coefs atStep stepSlope gain relative_mem)
open Intrinsic (entries variation initial)
variable {v : ℝ} {z : Space d} {θ : ℝ}
open Vista (hotAt coldAt)
open Hinge (direction position covariance dotPosition dotCovariance signal signalStep
    moves dotMoves shifts dotShifts heats dotHeats pushed)
variable {g : Grid T} {c : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
    {D : MeshData d} {L : EdgeData d} {b : ℝ} {n i₁ : ℕ}

theorem Tends.front {D : MeshData d} (h : Tends k G C D L) (b : ℝ) :
    Near k G C (front k b D) (fun r O => leading k b (L r O)) :=
  h.near (F:=leading k b) (leading_cont k b)

theorem Tends.back {D : MeshData d} (h : Tends k G C D L) (b : ℝ) :
    Near k G C (back k b D) (fun r O => trailing k b (L r O)) :=
  h.near (F:=trailing k b) (trailing_cont k b)

theorem agree (hd : 4 ≤ d) (hT : 0 < T)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (hg : March.Fine G)
    (ha : Tendsto a atTop (𝓝 0)) (k : Fin d)
    (C : ∀ n, Word (G n).size (Pair d)) (x : Space d) (b : ℝ) :
    Loom.Matching (fun n => Intrinsic.grid hd hT (G n))
      (uniform (Sign d)) (left k G C b (endpoint k G C x δ a))
      (right k G C b (endpoint k G C x δ a))
      (uniform (Sign d)) (fixed k (front k b (reference k G C x δ)))
      (fixed k (back k b (reference k G C x δ))) := by
  have hm := endpoint_tends hd hT hδ hg ha k C x
  have hr := reference_tends hd hT k C x δ
  exact matching hd hT (hm.front b) (hm.back b) (hr.front b) (hr.back b)
    (fun _ _ _ _ => leading_linear _ _ _) (fun _ _ _ _ =>
      trailing_stable (by omega) k b rfl)

#print axioms agree

end Recursion
end
end Landau.Sharp
