module
public import Sharp.TriMoment28RawCosts
public import Sharp.TriMoment28Columns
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

open Estimates (scaleFactor lower upper velocity)
open Landau.Velocity (vdot)
open scoped Matrix

def bill (P : TriGauss.Mat) (V : TriGauss.Point) := vdot V (P *ᵥ V)

theorem axial_quad (hq : q ∈ Ico (1/2:ℝ) 1) (w : State)
    (B : ℕ → ℝ) (V : TriGauss.Point) (d : ℝ)
    (hb : toVec B = d • V) :
    (given q w).quadratic B = d^2*(4*(lower q*upper q)) *
      bill (pen q w) (scaleInv (Estimates.width q) *ᵥ V) := by
  rw [quadratic_eq,hb,pen_eq hq,quad_smul,quad_scale,bill]

theorem bill_side (P : TriGauss.Mat) (V : TriGauss.Point) {s : ℝ} (hs : 0 < s) :
    bill P (sideMean s V) = s * bill P (scaleInv s *ᵥ V) := by
  have he := quad_smul (Real.sqrt s) 1 (scaleInv s *ᵥ V) P
  rw [one_smul,Real.sq_sqrt hs.le,mul_one] at he
  exact he

theorem hot_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).hot / (4*(scaleFactor q^2*lower q*upper q)) =
      3 * bill (pen q w) (hotRate q (vec w) (dvec w)) := by
  have hu := width_pos hq
  have hv := speed_pos hq
  have hl := lower_pos hq
  have hh := upper_pos hq
  have hd : 0 < scaleFactor q := by unfold scaleFactor; positivity
  rw [Input.hot,given_c,axial_quad hq w _ _ _ (hot_column hu hv w),div_eq_iff (by positivity),
    hotRate]
  push_cast
  ring

theorem cold_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).cold / (4*(scaleFactor q^2*lower q*upper q)) =
      2 * bill (pen q w) (sideRate q (vec w) (dvec w)) := by
  have hu := width_pos hq
  have hv := speed_pos hq
  have hl := lower_pos hq
  have hh := upper_pos hq
  have hd : 0 < scaleFactor q := by unfold scaleFactor; positivity
  rw [Input.cold,given_c,given_width,axial_quad hq w _ _ _ (side_column hu hv w),
    div_eq_iff (by positivity),sideRate,bill_side _ _ hu]
  push_cast
  ring

theorem turn_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).angle / (2*(lower q*upper q)) =
      2 * bill (pen q w) (sideMean (Estimates.width q) (vec w)) := by
  have hl := lower_pos hq
  have hh := upper_pos hq
  have he : toVec (given q w).var = (1:ℝ) • vec w := by rw [one_smul,vec_eq]
  rw [Input.angle,given_width,axial_quad hq w _ _ _ he,div_eq_iff (by positivity),
    bill_side _ _ (width_pos hq)]
  ring

theorem direct_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).direct / (1*(Estimates.width q * scaleFactor q^2)) =
      2 * directRate q (vec w) (dvec w) ^ 2 := by
  have hu := width_pos hq
  have hv := speed_pos hq
  have hd : 0 < scaleFactor q := by unfold scaleFactor; positivity
  let Y := rawSide q (vec w) (dvec w) 0 + vec w 0 / 2
  have he : 8*Estimates.width q*w 3-velocity q*(4-5*Estimates.width q)*w 0 =
      scaleFactor q*Y := by
    norm_num [Y,rawSide,vec,dvec,scaleFactor,logCorr,logRate,chartDrift]
    field_simp
    ring
  have hf : directRate q (vec w) (dvec w) = Y / Real.sqrt (Estimates.width q) := by
    rw [directRate,sideRate,sideMean_zero hu,sideMean_zero hu]
    unfold Y
    ring
  have hg : (given q w).direct = 2 * (scaleFactor q * Y)^2 := by
    rw [← he]
    simp only [Input.direct,given_c,given_width,given_speed,Nat.cast_ofNat]
    change 2*(8*Estimates.width q*w 3-velocity q*(4-5*Estimates.width q)*w 0)*_ = _
    rw [sq,mul_assoc]
    rfl
  rw [hg,hf,div_pow,Real.sq_sqrt hu.le]
  field_simp

theorem fourth_price (hq : q ∈ Ico (1/2:ℝ) 1) (w : State) :
    (given q w).fourth / (1*Estimates.width q^2) =
      4 * (sideMean (Estimates.width q) (vec w) 0)^4 := by
  have hu := width_pos hq
  rw [sideMean_zero hu,div_pow,show Real.sqrt (Estimates.width q)^4 = Estimates.width q^2 by
    rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt hu.le]]
  simp only [Input.fourth,given_c,Nat.cast_ofNat]
  change 4*w 0*w 0*w 0*w 0 / (1*Estimates.width q^2) = 4*(w 0^(2*2)/_)
  ring

end Rotation

#print axioms Rotation.hot_price
#print axioms Rotation.cold_price
#print axioms Rotation.turn_price
#print axioms Rotation.direct_price
#print axioms Rotation.fourth_price

end
end Landau.Sharp.TriMoment
