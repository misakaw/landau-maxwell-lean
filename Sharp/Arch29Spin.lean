module
public import Sharp.Arch29Warp
public import Sharp.Rim29Heat
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)

/-- The cold angle remains fixed. Only the hot angle follows the
comparison clock, so neither the word nor its signed motion is redrawn. -/
def rotate (k : Fin d) (h h' : ℝ) (p : Draw d) : Mat d :=
  turn (hot k p.2) (hotAngle h') * turn (cold k p.1.1 p.1.2) (coldAngle d h)

theorem rotate_orth (hd : 2 ≤ d) (k : Fin d) (h h' : ℝ) (p : Draw d) :
    Orth (rotate k h h' p) :=
  Orth.mul ((hot_simple hd k p.2).orthogonal' _) ((cold_simple k p.1.1 p.1.2).orthogonal' _)

def τ (d : ℕ) (g : Grid T) (ξ : ℝ) (i : ℕ) := warp d T ξ (g.time i)
def step (d : ℕ) (g : Grid T) (ξ : ℝ) (i : ℕ) :=
  τ d g ξ (i+1) - τ d g ξ i

theorem step_pos (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hi : i < g.size) (hh : 0 < g.dt i) : 0 < step d g ξ i :=
  warped_dt_pos hd hT hξ hi hh

theorem step_self (hd : 4 ≤ d) (hT : 0 < T) (g : Grid T) (i : ℕ) :
    step d g (scale T) i = g.dt i := by
  rw [step,τ,τ,warp_self hd hT,warp_self hd hT]
  rfl

variable (m : Mesh d T) (k : Fin d) (w : m.Words)

def turns (ξ : ℝ) (i : ℕ) : Mat d :=
  if hi : i < m.grid.size then
    rotate k (m.grid.dt i) (step d m.grid ξ i) (w ⟨i,hi⟩)
  else 1

def tail (ξ : ℝ) (i : Fin m.grid.size) :=
  later (turns m k w ξ) m.grid.size i

theorem turns_orth (hd : 2 ≤ d) (ξ : ℝ) (i : ℕ) :
    Orth (turns m k w ξ i) := by
  unfold turns
  split
  · exact rotate_orth hd _ _ _ _
  simp [Orth]

theorem tail_orth (hd : 2 ≤ d) (ξ : ℝ) (i : Fin m.grid.size) :
    Orth (tail m k w ξ i) := Rim.later_orth _ (turns_orth m k w hd ξ) _ _

theorem turns_self (hd : 4 ≤ d) (hT : 0 < T) :
    turns m k w (scale T) = Rim.Path.turns m k w := by
  funext i
  simp only [turns,Rim.Path.turns,step_self hd hT]
  rfl

theorem tail_self (hd : 4 ≤ d) (hT : 0 < T) :
    tail m k w (scale T) = Rim.Path.O m k w := by
  funext i
  rw [tail,turns_self m k w hd hT]
  rfl

#print axioms tail_orth
#print axioms tail_self

end Arch
end
end Landau.Sharp
