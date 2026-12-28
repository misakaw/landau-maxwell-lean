module
public import Sharp.TriMoment28Sample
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

open TriMoment.Angular (angle)
variable {N : ℕ} {s u t Q : ℝ}

def shiftRate (s Q : ℝ) (N : ℕ) : Phase N := fun τ => angle Q N τ/s
def advancing (s Q : ℝ) (N : ℕ) (u : ℝ) : Phase N := fun τ => u*shiftRate s Q N τ
def rolling (Q : ℝ) (N : ℕ) (u : ℝ) : Phase N := fun τ => u*angle Q N τ
def deltaAngle (q s Q u : ℝ) (N : ℕ) : Phase N :=
  fun τ => advancing s Q N u τ - angle q N τ
def jointAngle (q s Q u : ℝ) (N : ℕ) (z : ℝ) : Phase N :=
  fun τ => angle q N τ + z*deltaAngle q s Q u N τ

theorem speed_advancing (s Q u : ℝ) (N : ℕ) (τ : BoolPattern N) :
    HasDerivAt (fun r => advancing s Q N r τ) (shiftRate s Q N τ) u := by
  simpa only [one_mul,advancing] using (hasDerivAt_id' u).mul_const (shiftRate s Q N τ)

theorem speed_rolling (Q u : ℝ) (N : ℕ) (τ : BoolPattern N) :
    HasDerivAt (fun r => rolling Q N r τ) (angle Q N τ) u := by
  simpa only [one_mul,rolling] using (hasDerivAt_id' u).mul_const (angle Q N τ)

theorem speed_joint (q s Q u z : ℝ) (N : ℕ) (τ : BoolPattern N) :
    HasDerivAt (fun r => jointAngle q s Q u N r τ) (deltaAngle q s Q u N τ) z := by
  simpa only [one_mul,jointAngle] using
    (((hasDerivAt_id' z).mul_const (deltaAngle q s Q u N τ)).const_add (angle q N τ))

theorem advancing_last (hs : 0 < s) (Q : ℝ) (N : ℕ) :
    advancing s Q N s = angle Q N := by
  funext τ
  exact mul_div_cancel₀ _ hs.ne'

theorem rolling_last (Q : ℝ) (N : ℕ) : rolling Q N 1 = angle Q N := by
  funext τ
  exact one_mul _

theorem joint_first (q s Q u : ℝ) (N : ℕ) :
    jointAngle q s Q u N 0 = angle q N := by
  funext τ
  simp only [jointAngle,zero_mul,add_zero]

theorem joint_last (q s Q u : ℝ) (N : ℕ) :
    jointAngle q s Q u N 1 = advancing s Q N u := by
  funext τ
  simp only [jointAngle,deltaAngle,one_mul]
  ring

theorem shift_variance (hq : Q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (ht : -2*Real.log Q ≤ t) (s : ℝ) :
    Arc.uniform (fun τ => (shiftRate s Q N τ)^2) ≤ t/s^2 := by
  simpa only [shiftRate,mul_pow,inv_pow,div_eq_inv_mul,Angular.uniform_scale] using
    div_le_div_of_nonneg_right ((Angular.angle_variance hq hn).trans ht) (sq_nonneg s)

theorem joint_variance (hq : q ∈ Icc (1/2:ℝ) 1) (hQ : Q ∈ Icc (1/2:ℝ) 1)
    (hn : 0 < N) (ht : -2*Real.log Q ≤ t) (s u : ℝ) :
    Arc.uniform (fun τ => (deltaAngle q s Q u N τ)^2) ≤
      2*u^2*(t/s^2)+2*(-2*Real.log q) := by
  have hb := Angular.uniform_mono (fun τ => show (deltaAngle q s Q u N τ)^2 ≤
      2*u^2*(shiftRate s Q N τ)^2+2*(angle q N τ)^2 by
    unfold deltaAngle advancing
    linarith only [sq_nonneg (u*shiftRate s Q N τ+angle q N τ)])
  rw [Angular.uniform_add,Angular.uniform_scale,Angular.uniform_scale] at hb
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (shift_variance hQ hn ht s) (by positivity))
    (mul_le_mul_of_nonneg_left (Angular.angle_variance hq hn) (by norm_num)))

def angularStep (q : ℝ) (v : Tag) (F D : Phase N) (i : Draw N) :=
  D (coin N i) • vect q v.perp F i

theorem Ready.angular_second (h : Ready q N) (v : Tag) (F D : Phase N)
    (hd : Arc.uniform (fun τ => (D τ)^2) ≤ c) :
    avg N (fun i => (angularStep q v F D i 0)^2) ≤ v.L*c := by
  refine avg_estimate (f:=fun τ σ =>
    (D τ * turned q N v.perp.p v.perp.r (F τ) σ 0)^2)
    (g:=fun τ => v.L*(D τ)^2) (fun τ => ?_) ?_
  · simp only [mul_pow,uniform_scale]
    rw [mul_comm v.L]
    exact mul_le_mul_of_nonneg_left
      ((h.turned_second v.perp.p v.perp.r (F τ)).trans_eq v.L_perp) (sq_nonneg _)
  rw [Angular.uniform_scale]
  exact mul_le_mul_of_nonneg_left hd v.L_nonneg

theorem bill_scale (P : TriGauss.Mat) (a : ℝ) (v : TriGauss.Point) :
    bill P (a • v) = a^2*bill P v := by
  simp only [bill,Matrix.mulVec_smul,Landau.Velocity.vdot,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Ready.angular_cost (h : Ready q N) (v : Tag) (F D : Phase N)
    (hd : Arc.uniform (fun τ => (D τ)^2) ≤ c) :
    avg N (fun i => bill (metric q N (plane N i)) (angularStep q v F D i)) ≤ 5/3*v.L*c := by
  refine avg_estimate (f:=fun τ σ =>
    bill (metric q N σ) (D τ • turned q N v.perp.p v.perp.r (F τ) σ))
    (g:=fun τ => 5/3*v.L*(D τ)^2) (fun τ => ?_) ?_
  · simp only [bill_scale,uniform_scale]
    rw [mul_comm (5/3*v.L)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (h.turned_angle v.perp.p v.perp.r (F τ)).trans_eq
      (congrArg (fun x => (5:ℝ)/3*x) v.L_perp)
  rw [Angular.uniform_scale]
  exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) v.L_nonneg)

end Rotation

#print axioms Rotation.joint_variance
#print axioms Rotation.Ready.angular_second
#print axioms Rotation.Ready.angular_cost

end
end Landau.Sharp.TriMoment
