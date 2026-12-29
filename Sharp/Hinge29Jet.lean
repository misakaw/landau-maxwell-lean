module
public import Sharp.Hinge29Trace
public import Sharp.Hinge29Tangent
public import Sharp.Hinge29Differential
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
open Vista (hotAt coldAt normFactor)
open Flex (HasMatDerivAt HasPointDerivAt)
def stepSlope (d : ℕ) (g : Grid T) (δ ξ : ℝ) (n : ℕ) :=
  variation d (δ/scale T) ξ (node d g n) (root d g n)

def dotMoves (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ : ℝ) (n : ℕ) :=
  tangent k (direction k g c σ n) (atStep d g δ ξ n) (stepSlope d g δ ξ n) (root d g n)

def dotShifts (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ a : ℝ) (n : ℕ) :=
  shift k (direction k g c σ n) (stepSlope d g δ ξ n) (root d g n) a

def dotHeats (k : Fin d) (g : Grid T) (δ ξ : ℝ) (n : ℕ) :=
  deposit k (stepSlope d g δ ξ n) (root d g n)

def dotPosition (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (x : Space d) (δ ξ : ℝ) :=
  evolveDot (moves k g c σ δ ξ) (dotMoves k g c σ δ ξ)
    (shifts k g c σ δ ξ (hotAt δ T k x)) (dotShifts k g c σ δ ξ (hotAt δ T k x))
    (coldAt δ T k x)

def dotCovariance (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ : ℝ) :=
  accumulateDot (moves k g c σ δ ξ) (dotMoves k g c σ δ ξ)
    (heats k g δ ξ) (dotHeats k g δ ξ)

variable (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1)
include hd hT hδ hξ

theorem atStep_deriv (hn : n < g.size) (j : Term) :
    HasDerivAt (fun s => atStep d g δ s n j) (stepSlope d g δ ξ n j) ξ :=
  entries_deriv hd (relative_mem hT hδ) (node_valid hd hT hn ⟨hξ.1.le,hξ.2⟩) hξ.1 j

theorem moves_deriv (k : Fin d) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (hn : n < g.size) :
    HasMatDerivAt (fun s => moves k g c σ δ s n) (dotMoves k g c σ δ ξ n) ξ :=
  motion_deriv (p:=fun s => atStep d g δ s n) (atStep_deriv hd hT hδ hξ hn)
    k (direction k g c σ n) _

theorem shifts_deriv (k : Fin d) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (hn : n < g.size) (a : ℝ) :
    HasPointDerivAt (fun s => shifts k g c σ δ s a n) (dotShifts k g c σ δ ξ a n) ξ :=
  shift_deriv (p:=fun s => atStep d g δ s n) (atStep_deriv hd hT hδ hξ hn)
    k (direction k g c σ n) _ _

theorem heats_deriv (k : Fin d) (hn : n < g.size) :
    HasMatDerivAt (fun s => heats k g δ s n) (dotHeats k g δ ξ n) ξ :=
  deposit_deriv (p:=fun s => atStep d g δ s n) (atStep_deriv hd hT hδ hξ hn) k _

theorem position_deriv (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (x : Space d) :
    HasPointDerivAt (fun s => position k g c σ x δ s g.size)
      (dotPosition k g c σ x δ ξ g.size) ξ :=
  evolve_deriv (M:=moves k g c σ δ) (b₀:=fun s => shifts k g c σ δ s (hotAt δ T k x))
    (D:=dotMoves k g c σ δ ξ) (f:=dotShifts k g c σ δ ξ (hotAt δ T k x))
    (N:=g.size) (fun _ h => moves_deriv hd hT hδ hξ k c σ h)
    (fun _ h => shifts_deriv hd hT hδ hξ k c σ h _) _

theorem covariance_deriv (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) :
    HasMatDerivAt (fun s => covariance k g c σ δ s g.size)
      (dotCovariance k g c σ δ ξ g.size) ξ :=
  accumulate_deriv (M:=moves k g c σ δ) (J:=heats k g δ)
    (D:=dotMoves k g c σ δ ξ) (H:=dotHeats k g δ ξ)
    (N:=g.size) (fun _ h => moves_deriv hd hT hδ hξ k c σ h)
    (fun _ h => heats_deriv hd hT hδ hξ k h)

theorem point_deriv (m : Mesh d T) (k : Fin d) (c : Word m.grid.size (Pair d))
    (σ : Word m.grid.size (Sign d)) (x : Space d) :
    HasPointDerivAt (fun s => Arch.point m k (zip d _ (c,σ)) x δ s)
      (course k m.grid c m.grid.size *ᵥ dotPosition k m.grid c σ x δ ξ m.grid.size) ξ := by
  intro i
  apply (fixed_image_deriv (course k m.grid c m.grid.size)
    (position_deriv hd hT hδ hξ k m.grid c σ x) i).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hξ] with s hs
  exact congrFun (point_eq m k c σ hd hT hδ hs x) i

theorem spread_deriv (m : Mesh d T) (k : Fin d) (c : Word m.grid.size (Pair d))
    (σ : Word m.grid.size (Sign d)) :
    HasMatDerivAt (fun s => Arch.spread m k (zip d _ (c,σ)) δ s)
      (carry (course k m.grid c m.grid.size) (dotCovariance k m.grid c σ δ ξ m.grid.size)) ξ := by
  intro i j
  apply (fixed_carry_deriv (course k m.grid c m.grid.size)
    (covariance_deriv hd hT hδ hξ k m.grid c σ) i j).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hξ] with s hs
  exact congrArg (fun A : Mat d => A i j) (spread_eq m k c σ hd hT hδ hs)

#print axioms position_deriv
#print axioms covariance_deriv
#print axioms point_deriv
#print axioms spread_deriv

end Hinge
end
end Landau.Sharp
