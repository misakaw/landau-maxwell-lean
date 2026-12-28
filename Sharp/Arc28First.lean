module
public import Sharp.Arc28Action
public import Sharp.Arc28Calculus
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

variable {N : ℕ}

def baseMean (N : ℕ) (a x l : ℝ) (i : Fin (count N)) :=
  l • lengthwise a x (sample N x i)

theorem warped_line (N : ℕ) (a x l u : ℝ) :
    Slide.move (baseMean N a x l) (cross N a x) u = warpedY N a x l u := rfl

theorem work_action (N : ℕ) (y a x l u : ℝ) :
    work N y a l u x =
      Slide.action (weight N) (warpedP N y a x) (warpedY N a x l u) (cross N a x) := rfl

theorem entropy_line (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N)
    (hx : x ∈ Ioo (0:ℝ) (3/25)) (ha : a ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    HasDerivAt (warpedEntropy N y a x l) (work N y a l u x) u :=
  Slide.derivative (warp_proper (Ioo_subset_Ioc_self ha) (Ioo_subset_Ioc_self hx) hy hn)
    (baseMean N a x l) (cross N a x) u

theorem entropy_horizontal (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N)
    (hx : x ∈ Ioo (0:ℝ) (3/25)) (ha : a ∈ Ioo (0:ℝ) (3/25)) (l u : ℝ) :
    HasDerivAt (rawValue N y x l) (work N y a l u x) u := by
  apply ((entropy_line hy hn hx ha l u).add_const (Real.log (axialFactor a x*sideFactor a x))).congr_of_eventuallyEq
  filter_upwards [] with v
  rw [physical_relation (Ioo_subset_Ioc_self ha) (Ioo_subset_Ioc_self hx) hy hn,sub_add_cancel]
  rfl

theorem path_smooth (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N)
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (a l u : ℝ) (i : Fin (count N)) :
    TensorSmooth x (fun r => warpedP N y a r i) ∧
    ContDiffAt ℝ ∞ (fun r => pathMean N a l u r i) x ∧
    ContDiffAt ℝ ∞ (fun r => cross N a r i) x := by
  have hh := smooth_sample (root_range hx hy) hn i
  exact ⟨smooth_shape hx.1 hh a y,smooth_mean hx.1 hh a l u,smooth_crosswise hx.1 hh a⟩

#print axioms entropy_line
#print axioms entropy_horizontal
#print axioms path_smooth

end Arc

end
end Landau.Sharp
