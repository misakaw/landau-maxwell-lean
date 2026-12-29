module
public import Sharp.Hinge29Mass
public import Sharp.Hinge29Ends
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
open Arch (start subtract unitStart scaleAt units stretch)

/-- Input-dependent part of one update. No inverse width occurs. -/
def shifts (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ a : ℝ) (n : ℕ) :=
  shift k (direction k g c σ n) (atStep d g δ ξ n) (root d g n) a

def position (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (x : Space d) (δ ξ : ℝ) :=
  evolve (moves k g c σ δ ξ) (shifts k g c σ δ ξ (hotAt δ T k x)) (coldAt δ T k x)

def covariance (k : Fin d) (g : Grid T) (c : Word g.size (Pair d))
    (σ : Word g.size (Sign d)) (δ ξ : ℝ) :=
  accumulate (moves k g c σ δ ξ) (heats k g δ ξ)

theorem shift_path (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d)
    (g : Grid T) (c : Word g.size (Pair d)) (σ : Word g.size (Sign d))
    (x : Space d) (δ : ℝ) (n : ℕ) :
    let z := offsetVec k (hotAt δ T k x) (Intrinsic.width d ξ)
    orbit (moves k g c σ δ ξ) n *ᵥ (coldAt δ T k x + z) =
      position k g c σ x δ ξ n + z := by
  refine recenter (b:=shifts k g c σ δ ξ (hotAt δ T k x)) (fun i _ => ?_) _
  exact shift_eq (w:=atStep d g δ ξ i) (direction_cold _ _ _ _ _)
    (width_pos hd hξ).ne' (root d g i) _

variable (m : Mesh d T) (k : Fin d) (c : Word m.grid.size (Pair d))
    (σ : Word m.grid.size (Sign d))

theorem output_eq (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1) (x : Space d) (δ : ℝ) :
    Arch.output m k (zip d _ (c,σ)) x δ ξ =
      bases k m.grid c δ ξ m.grid.size *ᵥ
       (position k m.grid c σ x δ ξ m.grid.size +
        offsetVec k (hotAt δ T k x) (Intrinsic.width d ξ)) := by
  have hs := orbit_transport (N:=m.grid.size)
    (fun _ hi => motion_step (m:=m) hd hT ⟨hξ.1.le,hξ.2⟩ hi k c σ δ)
  rw [Arch.output,← Matrix.mulVec_smul,← frame_first hd hT hξ k m.grid c x δ,
    Matrix.mulVec_mulVec,hs,← Matrix.mulVec_mulVec,shift_path hd hξ]

/-- Exact equality of the centered mean on *each* word, before taking
expectations or passing to a limiting mesh. -/
theorem point_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (x : Space d) :
    Arch.point m k (zip d _ (c,σ)) x δ ξ =
      course k m.grid c m.grid.size *ᵥ position k m.grid c σ x δ ξ m.grid.size := by
  rw [Arch.point,output_eq m k c σ hd hT hξ,Sway.changeVec,Matrix.mulVec_mulVec,
    frame_last hd hT hδ hξ,subtract_eq,Matrix.mulVec_add,offsetVec,Matrix.mulVec_smul,
    (course_fixed _ _ _ _).axis,add_neg_cancel_right]

theorem spread_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    Arch.spread m k (zip d _ (c,σ)) δ ξ =
      carry (course k m.grid c m.grid.size) (covariance k m.grid c σ δ ξ m.grid.size) := by
  have he (L : Space d) (Q : Mat d) :
      Sway.changeCov L Q = carry (Matrix.diagonal L) Q := by
    rw [Sway.changeCov,carry,Matrix.diagonal_transpose]
  rw [Arch.spread,he,raw_eq hd hT hδ ⟨hξ.1.le,hξ.2⟩,← carry_mul,
    frame_last hd hT hδ hξ]
  rfl

#print axioms shift_path
#print axioms output_eq
#print axioms point_eq
#print axioms spread_eq

end Hinge
end
end Landau.Sharp
