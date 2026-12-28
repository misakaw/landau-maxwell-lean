module
public import Sharp.TriMoment28Correction
public import Sharp.TriMoment28Trace
public import Sharp.TriMoment28Chord
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open Estimates (velocity lower upper scaleFactor)
open TriGauss (squareTrace)
open Landau.Velocity (vdot)

def pen (q : ℝ) (w : State) := chord q (sigma q w)
def movement (q : ℝ) (w : State) := corrected q (sigma q w) (flowSigma q w)
def offset (q : ℝ) (w : State) := deltaChart (Estimates.width q) (sigma q w)

theorem pen_eq (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    toMat (given q w).chord4 =
      (4*(lower q * upper q)) • rescale (Estimates.width q) (pen q w) := by
  have hd := mul_pos (lower_pos hq) (upper_pos hq)
  rw [chord_eq,pen,chord,rescale_lift (width_pos hq),smul_smul,mul_assoc,
    mul_inv_cancel₀ hd.ne',mul_one]

theorem movement_eq (hw : 0 < Estimates.width q) (hv : 0 < velocity q) (w : State) :
    toMat (given q w).gamma =
      scaleFactor q • liftCov (Estimates.width q) (movement q w) := by
  rw [gamma_eq hw hv,movement,corrected,lift_rescale hw]

theorem speed_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < velocity q := by
  have hh : 0 < q := by linarith only [hq.1]
  exact mul_pos (by positivity) (sub_pos.mpr hq.2)

theorem den_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < scaleFactor q * lower q * upper q := by
  have hu := width_pos hq
  have hv := speed_pos hq
  have hl := lower_pos hq
  have hh := upper_pos hq
  unfold scaleFactor
  positivity

theorem product_formula (hq : q ∈ Ico (1/2:ℝ) 1) (w : State)
    (B C : ℕ → ℕ → ℝ) (P R : TriGauss.Mat)
    (hb : toMat B = scaleFactor q • liftCov (Estimates.width q) P)
    (hc : toMat C = scaleFactor q • liftCov (Estimates.width q) R) :
    (given q w).product B C = 16*((scaleFactor q * lower q * upper q)^2) *
      Matrix.trace (P * pen q w * R * pen q w) := by
  rw [product_eq,hb,hc,pen_eq hq,alternate_scaled (width_pos hq)]
  ring

theorem gamma_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).gammaSq / (32*((scaleFactor q * lower q * upper q)^2)) =
      squareTrace (movement q w) (pen q w) / 2 := by
  have hp := movement_eq (width_pos hq) (speed_pos hq) w
  have hd := den_pos hq
  rw [Input.gammaSq,product_formula hq w _ _ _ _ hp hp,squareTrace,div_eq_iff (by positivity)]
  ring

theorem cross_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).cross / (16*((scaleFactor q * lower q * upper q)^2)) =
      Matrix.trace (movement q w * pen q w * offset q w * pen q w) := by
  have hp := movement_eq (width_pos hq) (speed_pos hq) w
  have hr := difference_eq (width_pos hq) w
  have hd := den_pos hq
  rw [Input.cross,product_formula hq w _ _ (movement q w) (offset q w) hp hr,
    div_eq_iff (by positivity)]
  ring

theorem difference_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).diffSq / (32*((scaleFactor q * lower q * upper q)^2)) =
      squareTrace (offset q w) (pen q w) / 2 := by
  have hr := difference_eq (width_pos hq) w
  have hd := den_pos hq
  rw [Input.diffSq,product_formula hq w _ _ (offset q w) (offset q w) hr hr,squareTrace,
    div_eq_iff (by positivity)]
  ring

end Rotation

#print axioms Rotation.gamma_price
#print axioms Rotation.cross_price
#print axioms Rotation.difference_price

end
end Landau.Sharp.TriMoment
