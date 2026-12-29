module
public import Sharp.Hinge29Path
public import Sharp.Arch29Shape
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
open Arch (time amount)

def physical (k : Fin d) (g : Grid T) (δ ξ : ℝ) (n : ℕ) :=
  let a := Arch.τ d g ξ n
  let b := Arch.τ d g ξ (n+1)
  split k (weight (time ξ) a b -(1-amount T δ ξ)*drift (beta d) (time ξ) a b)
    (weight (time ξ) a b +beta d*(1-amount T δ ξ)*drift (beta d) (time ξ) a b)

theorem physical_eq (m : Mesh d T) (k : Fin d) (δ ξ : ℝ) (n : Fin m.grid.size) :
    physical k m.grid δ ξ n = Arch.heat m k δ ξ n := by
  funext i
  simp only [physical,split,Arch.heat,Trace29.physicalStepVariance,zero_mul,add_zero]
  rfl

theorem heat_step (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ico (0:ℝ) 1) (hn : n < g.size) (k : Fin d) (c : Word g.size (Pair d)) :
    carry (bases k g c δ ξ (n+1)) (heats k g δ ξ n) =
      Matrix.diagonal (physical k g δ ξ n) := by
  have hh := deposit_eq hd (relative_mem hT hδ) (node_valid hd hT hn hξ)
    (course_fixed k g c (n+1)) (time ξ)
  dsimp only at hh
  rw [node_shift hd hT hn] at hh
  exact hh

theorem raw_sum (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) :
    Arch.raw m k w δ ξ = sumAt (Arch.turns m k w ξ) (physical k m.grid δ ξ) m.grid.size := by
  rw [sumAt_fin,Arch.raw,show (fun i : Fin m.grid.size => physical k m.grid δ ξ i)
    = Arch.heat m k δ ξ from funext (physical_eq _ _ _ _)]
  rfl

/-- Pathwise identification of the original sum of terminally damped
rotated heat increments with the intrinsic forward covariance. -/
theorem raw_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ico (0:ℝ) 1) (m : Mesh d T) (k : Fin d)
    (c : Word m.grid.size (Pair d)) (σ : Word m.grid.size (Sign d)) :
    Arch.raw m k (zip d _ (c,σ)) δ ξ =
      carry (bases k m.grid c δ ξ m.grid.size)
        (accumulate (moves k m.grid c σ δ ξ) (heats k m.grid δ ξ) m.grid.size) := by
  rw [raw_sum]
  exact sumAt_transport (Arch.turns_orth _ _ _ (by omega) _)
    (fun _ hi => motion_step (m:=m) hd hT hξ hi _ _ _ _)
    (fun _ hi => heat_step hd hT hδ hξ hi _ _)

#print axioms physical_eq
#print axioms heat_step
#print axioms raw_eq

end Hinge
end
end Landau.Sharp
