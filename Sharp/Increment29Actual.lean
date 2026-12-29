module
public import Sharp.Increment29Driver
public import Sharp.Quadrature29Covariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Increment
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Flex (Mat)
open BeamModel (beta)
open Loom (Row Table Slots atWord applyTo)
open Recursion (Linear basis)
open scoped Matrix BigOperators
variable {k i j : Fin d} {n m : ℕ} {r l b h θ : ℝ}
    {x u z : Space d} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
open Quadrature (Node weight)
open Roll (Sign)
variable {w : Ω → ℝ} {G : Ω → Noise d} {g : Grid (1:ℝ)}

def actual (k : Fin d) (n : ℕ) (a : Node (size d) n) :=
  drivers k a.val

theorem balanced_actual (hd : 2 ≤ d) (k : Fin d) (n : ℕ) :
    Balanced k (weight (size d) n) (actual k n) := by
  refine ⟨Quadrature.mass _ _,fun i => ?_,fun i j => ?_⟩
  · exact Quadrature.linear_mean n (row k i)
  exact (Quadrature.bilinear n (row k i) (row k j)).trans (row_gram hd k i j)

#print axioms balanced_actual

end Increment
end
end Landau.Sharp
