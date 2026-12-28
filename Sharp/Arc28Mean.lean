module
public import Sharp.Arc28Warp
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

def offset (x : ℝ) (w : State) := w .zr-(1-x)

def lengthwise (a x : ℝ) (w : State) : Point2 :=
  ![axialFactor a x*offset x w,sideFactor a x*w .zi]

def crosswise (a x : ℝ) (w : State) : Point2 :=
  ![axialFactor a x*Real.sqrt x*(-w .zi),sideFactor a x*Real.sqrt x*offset x w]

def meanAt (a x l u : ℝ) (w : State) : Point2 :=
  l • lengthwise a x w + u • crosswise a x w

def axialSpeed (x : ℝ) (w : State) : Point2 :=
  ![f₁ (rootQ x) w/(x^2*omega (rootQ x)),f₂ (rootQ x) w/(x*omega (rootQ x)*Real.sqrt x)]

def sideSpeed (x : ℝ) (w : State) : Point2 :=
  ![g₁ (rootQ x) w/(x*omega (rootQ x)*Real.sqrt x),g₂ (rootQ x) w/(x*omega (rootQ x))]

def meanSpeed (x l u : ℝ) (w : State) : Point2 :=
  l • axialSpeed x w + u • sideSpeed x w

variable {W : ℝ → State}

theorem Velocities.offset (hw : Velocities x z W) (hz : z ≠ 0) :
    Speed x z (fun r => Arc.offset r (W r)) (W x .dzr+z) :=
  (hw.zr.sub ((Speed.const 1).sub (Speed.self hz))).change (by ring)

theorem Velocities.lengthwise (hw : Velocities x (omega (rootQ x)) W)
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : omega (rootQ x) ≠ 0) (j : Fin 2) :
    HasDerivAt (fun r => Arc.lengthwise x r (W r) j) (axialSpeed x (W x) j) x := by
  fin_cases j
  · have hd := (axial_varies hx hz).mul (hw.offset hz)
    change HasDerivAt _ (f₁ (rootQ x) (W x)/(x^2*omega (rootQ x))) _
    unfold Speed at hd
    convert! hd using 1
    rw [axial_at,f₁,loss_root hx.2,rootQ_sq hx.2,Arc.offset]
    have hp := hx.1
    field_simp
    ring
  have hd := (side_varies hx hz).mul hw.zi
  change HasDerivAt _ (f₂ (rootQ x) (W x)/(x*omega (rootQ x)*Real.sqrt x)) _
  unfold Speed at hd
  convert! hd using 1
  rw [side_at,f₂,loss_root hx.2]
  have hp := hx.1
  field_simp
  ring

theorem Velocities.crosswise (hw : Velocities x (omega (rootQ x)) W)
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : omega (rootQ x) ≠ 0) (j : Fin 2) :
    HasDerivAt (fun r => Arc.crosswise x r (W r) j) (sideSpeed x (W x) j) x := by
  have hp := hx.1
  fin_cases j
  · have hd := (axial_acts hx hz).mul hw.zi.neg
    change HasDerivAt _ (g₁ (rootQ x) (W x)/(x*omega (rootQ x)*Real.sqrt x)) _
    unfold Speed at hd
    convert! hd using 1
    rw [axial_sqrt hp,g₁,loss_root hx.2]
    field_simp
    ring
  have hd := (side_acts hx hz).mul (hw.offset hz)
  change HasDerivAt _ (g₂ (rootQ x) (W x)/(x*omega (rootQ x))) _
  unfold Speed at hd
  convert! hd using 1
  rw [side_sqrt hp,g₂,loss_root hx.2,rootQ_sq hx.2,Arc.offset]
  field_simp
  ring

theorem Velocities.mean_deriv (hw : Velocities x (omega (rootQ x)) W)
    (hx : x ∈ Ioc (0:ℝ) (3/25)) (hz : omega (rootQ x) ≠ 0) (l u : ℝ) (j : Fin 2) :
    HasDerivAt (fun r => meanAt x r l u (W r) j) (meanSpeed x l u (W x) j) x :=
  ((hw.lengthwise hx hz j).const_mul l).add ((hw.crosswise hx hz j).const_mul u)

theorem rotation_data (hx : x ∈ Ioc (0:ℝ) (3/25)) (N : ℕ) (y : ℝ) :
    RotationData (readings N y x) (fun r i => crosswise x r (sample N r i))
      (fun r i => sideSpeed r (sample N r i)) x := by
  constructor <;> intro i <;>
    simp only [crosswise,sideSpeed,readings,data,Matrix.cons_val_zero,Matrix.cons_val_one,
      axial_sqrt hx.1,side_sqrt hx.1,loss_root hx.2,rootQ_sq hx.2,offset]
  all_goals
    have hp := hx.1
    field_simp

#print axioms Velocities.mean_deriv
#print axioms rotation_data

end Arc

end
end Landau.Sharp
