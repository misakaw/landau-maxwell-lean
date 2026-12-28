module
public import Sharp.Arc28Matching
public import Sharp.Arc28Entropy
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


open AngleMix

def rotate (Y : Point2) (w : State) : Point2 :=
  ![Y 0*w .zr-Y 1*w .zi,Y 0*w .zi+Y 1*w .zr]

def center (x l u : ℝ) : Point2 := ![(1-x)*l,(1-x)*(u*Real.sqrt x)]

theorem reframe_mean (a x l u : ℝ) (w : State) :
    reframe (axialFactor a x) (sideFactor a x) (center x l u)
      (rotate ![l,u*Real.sqrt x] w) = meanAt a x l u w := by
  funext i
  fin_cases i <;> simp [reframe,center,rotate,meanAt,lengthwise,crosswise,offset] <;> ring

def physicalP (N : ℕ) (y x : ℝ) (i : Fin (count N)) :=
  spread x y (sample N x i)

def physicalY (N : ℕ) (x : ℝ) (Y : Point2) (i : Fin (count N)) :=
  rotate Y (sample N x i)

def physicalDensity (N : ℕ) (y x : ℝ) (Y : Point2) :=
  ensemble (weight N) (physicalP N y x) (physicalY N x Y)

def physicalEntropy (N : ℕ) (y x : ℝ) (Y : Point2) :=
  entropy (weight N) (physicalP N y x) (physicalY N x Y)

def warpedP (N : ℕ) (y a x : ℝ) (i : Fin (count N)) := shape a x y (sample N x i)
def warpedY (N : ℕ) (a x l u : ℝ) (i : Fin (count N)) := meanAt a x l u (sample N x i)
def warpedEntropy (N : ℕ) (y a x l u : ℝ) :=
  entropy (weight N) (warpedP N y a x) (warpedY N a x l u)

variable {N : ℕ}

theorem physical_proper (hx : x ∈ Ioc (0:ℝ) (3/25)) (hy : y ∈ Icc (0:ℝ) (3/5))
    (hn : 0 < N) : Proper (weight N) (physicalP N y x) := by
  refine ⟨fun i => (weight_pos N i).le,weight_sum N,fun i => ?_⟩
  rw [physicalP,spread_eq hx.2]
  have h := root_range hx hy
  have hw := sample_bounded h hn i
  exact ⟨(hw.diagonal h).1,h.det_pos.trans_le (hw.determinant _)⟩

theorem factors_pos (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : 0 < x) :
    0 < axialFactor a x ∧ 0 < sideFactor a x :=
  ⟨div_pos (by linarith [ha.2]) hx,div_pos (by linarith [ha.2]) (Real.sqrt_pos.mpr hx)⟩

theorem warp_proper (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) : Proper (weight N) (warpedP N y a x) :=
  (physical_proper hx hy hn).stretch (factors_pos ha hx.1).1 (factors_pos ha hx.1).2

theorem physical_relation (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) :
    warpedEntropy N y a x l u = physicalEntropy N y x ![l,u*Real.sqrt x] -
      Real.log (axialFactor a x*sideFactor a x) := by
  have hp := factors_pos ha hx.1
  have hh := (physical_proper hx hy hn).entropy_reframe hp.1 hp.2
    (center x l u) (physicalY N x ![l,u*Real.sqrt x])
  simp only [physicalY,reframe_mean] at hh
  exact hh

#print axioms physical_proper
#print axioms physical_relation

end Arc

end
end Landau.Sharp
