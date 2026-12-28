module
public import Sharp.Arc28Physical
public import Sharp.Arc28Dot
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix TiltMixed

def Sym.logSpeed (P B : Sym) (Y m X : Point2) :=
  let S := P.score Y X
  dot2 m S+(B.form (S 0) (S 1)-B.tracePair P.prec)/2

def cross (N : ℕ) (a r : ℝ) (i : Fin (count N)) := crosswise a r (sample N r i)

def crossDot (N : ℕ) (a r : ℝ) (i : Fin (count N)) :=
  deriv (fun t => cross N a t i) r

def pathMean (N : ℕ) (a l u r : ℝ) := warpedY N a r l u

def pathMeanDot (N : ℕ) (a l u r : ℝ) (i : Fin (count N)) :=
  deriv (fun t => pathMean N a l u t i) r

def pathShapeDot (N : ℕ) (y a r : ℝ) (i : Fin (count N)) :=
  tensorDot (fun t => warpedP N y a t i) r

def pathDensity (N : ℕ) (y a l u r : ℝ) (i : Fin (count N)) :=
  (warpedP N y a r i).normal (pathMean N a l u r i)

def pathScore (N : ℕ) (y a l u r : ℝ) (i : Fin (count N)) :=
  (warpedP N y a r i).score (pathMean N a l u r i)

def pathTime (N : ℕ) (y a l u r : ℝ) (i : Fin (count N)) :=
  (warpedP N y a r i).logSpeed (pathShapeDot N y a r i)
    (pathMean N a l u r i) (pathMeanDot N a l u r i)

variable {N : ℕ}

theorem crossDot_eq (hx : x ∈ Ioc (0:ℝ) (3/25)) (hn : 0 < N) (i : Fin (count N)) :
    crossDot N x x i = sideSpeed x (sample N x i) := by
  have h := root_range hx (show (0:ℝ) ∈ Icc 0 (3/5) by constructor <;> norm_num)
  have hd : HasDerivAt (fun r => cross N x r i) (sideSpeed x (sample N x i)) x :=
    hasDerivAt_pi.mpr ((sample_velocities h hn i).crosswise hx h.speed.ne')
  exact hd.deriv

theorem pathMeanDot_eq (hx : x ∈ Ioc (0:ℝ) (3/25)) (hn : 0 < N)
    (l u : ℝ) (i : Fin (count N)) :
    pathMeanDot N x l u x i = meanSpeed x l u (sample N x i) := by
  have h := root_range hx (show (0:ℝ) ∈ Icc 0 (3/5) by constructor <;> norm_num)
  have hd : HasDerivAt (fun r => pathMean N x l u r i) (meanSpeed x l u (sample N x i)) x :=
    hasDerivAt_pi.mpr ((sample_velocities h hn i).mean_deriv hx h.speed.ne' l u)
  exact hd.deriv

theorem pathShapeDot_eq (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (i : Fin (count N)) :
    pathShapeDot N y x x i = shapeSpeed x y (sample N x i) := by
  have h := root_range hx hy
  exact ((sample_velocities h hn i).tensor hx h.speed.ne' y).dot

theorem path_rotation (hx : x ∈ Ioc (0:ℝ) (3/25)) (hn : 0 < N) (y : ℝ) :
    RotationData (readings N y x) (cross N x) (crossDot N x) x := by
  have h := rotation_data hx N y
  exact ⟨h.firstV,h.secondV,fun i => by rw [crossDot_eq hx hn]; exact h.firstW i,
    fun i => by rw [crossDot_eq hx hn]; exact h.secondW i⟩

theorem path_statistics (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) (l b z : ℝ) (i : Fin (count N)) :
    gaussianValues (warpedP N y x x i) (pathShapeDot N y x x i)
      (pathMean N x l (b*z) x i) (pathMeanDot N x l (b*z) x i) =
      (readings N y x i).component x b l z := by
  rw [pathShapeDot_eq hx hy hn,pathMeanDot_eq hx hn]
  exact gaussian_match hx hy (sample_bounded (root_range hx hy) hn i) l b z

#print axioms path_rotation
#print axioms path_statistics

end Arc

end
end Landau.Sharp
