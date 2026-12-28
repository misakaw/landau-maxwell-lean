module
public import Sharp.Arc28Bounded
public import Sharp.TiltMixed28Path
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


open PlaneBox PlaneHeat TiltMixed

def loss (q : ℝ) := 1-q^2
def omega (q : ℝ) := 2*q^2*(1-q)
def lowerDet (q y : ℝ) := (loss q)^2-amp (loss q) y ^2*(radius q)^2
def covariance (q y : ℝ) (w : State) := mat (loss q) (loss q*y) w

structure Range (q y : ℝ) : Prop where
  nonneg : 0 ≤ q
  lt : q < 1
  bound : loss q ≤ 3/25
  side : y ∈ Icc (0:ℝ) (3/5)

theorem Range.floor (h : Range q y) : 15/16 ≤ q := by
  have hl := h.bound
  unfold loss at hl
  by_contra! hq
  nlinarith only [hl,hq,h.nonneg,sq_lt_sq' (show -(15/16:ℝ) < q by linarith [h.nonneg]) hq]

theorem Range.x_pos (h : Range q y) : 0 < loss q := by
  unfold loss
  nlinarith only [h.lt,h.nonneg]

theorem Range.speed (h : Range q y) : 0 < omega q :=
  mul_pos (mul_pos (by norm_num) (pow_pos (by linarith [h.floor]) 2)) (sub_pos.mpr h.lt)

theorem Range.strip (h : Range q y) : Strip (q^2) (loss q) y :=
  ⟨by unfold loss;ring,⟨h.x_pos.le,h.bound⟩,h.side⟩

theorem Range.amp_pos (h : Range q y) : 0 < amp (loss q) y := by
  unfold amp
  linarith only [mul_le_mul h.bound h.side.2 h.side.1 (by norm_num)]

theorem Range.radius (h : Range q y) : 0 ≤ Arc.radius q := radius_nonneg ⟨h.nonneg,h.lt.le⟩

theorem radius_factor (q : ℝ) : radius q = loss q*band (q^2) := by
  unfold radius loss band
  ring

theorem lower_factor (q y : ℝ) :
    loss q-amp (loss q) y*radius q=(loss q)^2*floorH (q^2) y := by
  unfold floorH band loss amp radius
  ring

theorem lower_det (q y : ℝ) :
    lowerDet q y = (loss q)^3*chordD (q^2) (loss q) y := by
  unfold lowerDet chordD band loss amp radius
  ring

theorem Range.det_pos (h : Range q y) : 0 < lowerDet q y := by
  rw [lower_det]
  exact mul_pos (pow_pos h.x_pos _) (signs h.strip).2.2.2

variable {w : State}

theorem bounded.real (hw : bounded q w) (h : Range q y) : |w .lr| ≤ radius q :=
  sq_le_sq.mp (show (w .lr)^2 ≤ (radius q)^2 from
    (le_add_of_nonneg_right (sq_nonneg (w .li))).trans hw) |>.trans_eq (abs_of_nonneg h.radius)

theorem bounded.diagonal (hw : bounded q w) (h : Range q y) :
    0 < (covariance q y w).a ∧ 0 < (covariance q y w).c ∧
    (covariance q y w).c ≤ loss q*(1+amp (loss q) y*band (q^2)) := by
  have ht := abs_le.mp (hw.real h)
  have hp : 0 < loss q-amp (loss q) y*radius q := by
    rw [lower_factor]
    exact mul_pos (pow_pos h.x_pos _) (signs h.strip).2.1
  have hl := mul_le_mul_of_nonneg_left ht.1 h.amp_pos.le
  have hu := mul_le_mul_of_nonneg_left ht.2 h.amp_pos.le
  change 0 < loss q-amp (loss q) y*w .lr ∧ 0 < loss q+amp (loss q) y*w .lr ∧
    loss q+amp (loss q) y*w .lr ≤ _
  refine ⟨by linarith only [hp,hu],by linarith only [hp,hl],?_⟩
  rw [radius_factor] at hu
  linarith only [hu]

theorem bounded.determinant (hw : bounded q w) (y : ℝ) :
    lowerDet q y ≤ (covariance q y w).det := hw.det _ _

#print axioms bounded.diagonal
#print axioms bounded.determinant

end Arc

end
end Landau.Sharp
