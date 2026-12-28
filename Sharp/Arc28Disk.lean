module
public import Sharp.Arc28Matrix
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


def radius (q : ℝ) := (q^2-q^8)/3

def bounded (q : ℝ) (w : State) : Prop := (w .lr)^2+(w .li)^2 ≤ (radius q)^2

theorem radius_nonneg (hq : q ∈ Icc (0:ℝ) 1) : 0 ≤ radius q :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hq.1 hq.2 (by norm_num))) (by norm_num)

theorem radius_step (q v : ℝ) : radius (q*v) = v^2*radius q + inject q v := by
  unfold inject radius
  ring

theorem step_distance (q v e : ℝ) (w : State) (he : e^2=1-v^2) :
    (step q (1-v) e w .lr-inject q v)^2+(step q (1-v) e w .li)^2 =
      v^4*((w .lr)^2+(w .li)^2) := by
  rw [(second_step q v e w).1,(second_step q v e w).2]
  linarith only [congrArg (fun r => 4*v^6*((w .lr)^2+(w .li)^2)*r) he]

theorem bounded.advance {w : State} {e : ℝ} (h : bounded q w)
    (hq : q ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : e^2=1-v^2) :
    bounded (q*v) (step q (1-v) e w) := by
  have hp : 0 ≤ inject q v := mul_nonneg (pow_nonneg hq.1 8)
    (radius_nonneg hv) |>.trans_eq (by unfold radius inject;ring)
  have ht : (step q (1-v) e w .lr-inject q v)^2+(step q (1-v) e w .li)^2 ≤
      (v^2*radius q)^2 := by
    rw [step_distance q v e w he]
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ v^4 by positivity)).trans_eq (by ring)
  have hu := TiltMixed.upper_square (mul_nonneg (sq_nonneg v) (radius_nonneg hq))
    ((le_add_of_nonneg_right (sq_nonneg (step q (1-v) e w .li))).trans ht)
  rw [bounded,radius_step]
  linarith only [ht,mul_le_mul_of_nonneg_left hu hp]

theorem bounded_initial : bounded 1 initial := by
  norm_num [bounded,initial,radius]

#print axioms bounded.advance

end Arc

end
end Landau.Sharp
