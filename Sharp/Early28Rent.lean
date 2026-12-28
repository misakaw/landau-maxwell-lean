module
public import Sharp.Early28Base
public import Sharp.Coupon28Exposure
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {A B δ : ℝ}

theorem axis_pos (k : Fin 3) (ha : 0 < A) (hb : 0 < B) (i : Fin 3) :
    0 < axis k A B i := by
  unfold axis
  split <;> assumption

theorem axis_level (k : Fin 3) (A B : ℝ) : Turn.Level k (axis k A B) :=
  fun i j hi hj => by simp [axis,hi,hj]

theorem axis_mean (k : Fin 3) (A B : ℝ) :
    avg (axis k A B) = (A+2*B)/3 := by
  rw [avg,axis_sum]
  norm_num [order]

theorem transport_gap (hT : 0 ≤ T) :
    Real.exp (-2*T) - Real.exp (-5*T) ≤ 3*T := by
  have ha : Real.exp (-2*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he := Real.add_one_le_exp (-3*T)
  have hf := mul_le_mul_of_nonneg_left he (Real.exp_pos (-2*T)).le
  rw [← Real.exp_add,show -2*T + -3*T = -5*T by ring] at hf
  linarith only [hf,mul_le_mul_of_nonneg_right ha hT]

def lowWeight (A B T : ℝ) :=
  (A+2*B)/3*Real.exp (-2*T)+(B-(A+2*B)/3)*Real.exp (-5*T)

theorem weight_eq (hi : i ≠ k) (A B T : ℝ) :
    evolve (axis k A B) T 0 i = lowWeight A B T := by
  rw [evolve,axis_mean]
  norm_num [axis,hi,fast,order,lowWeight]

theorem weight_small (hT : 0 ≤ T) (ha : 0 < A) (hb : 0 < B) :
    lowWeight A B T ≤ B+T*A := by
  have he : Real.exp (-2*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hf : Real.exp (-5*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold lowWeight
  linarith only [mul_le_mul_of_nonneg_right (transport_gap hT) ha.le,
    mul_le_mul_of_nonneg_right he hb.le,mul_le_mul_of_nonneg_right hf hb.le]

theorem exposure_small (hs : s ∈ Ioc 0 T) (hT : T ≤ 1)
    (ha : 0 < A) (hb : 0 < B) (hδ : 0 ≤ δ) (hd : δ ≤ 1/100) :
    (Axial.r (Axial.timeX s))^2/2*(2-1)*δ*
      (lowWeight A B T+s*(4*(B+(A+2*B)/3)*δ/3)) ≤
    21/40*δ*(B+T*A) := by
  have ht := hs.1.trans_le hs.2
  have he : (Axial.r (Axial.timeX s))^2 ≤ 1 := by
    simp only [Axial.r,Axial.timeX,sub_sub_cancel]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))
  have hf : s*(4*(B+(A+2*B)/3)*δ/3) ≤ 1/20*(B+T*A) := by
    have hs₀ := hs.1
    have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ s*(A+5*B) by positivity)
    have hv := mul_le_mul_of_nonneg_right hs.2 ha.le
    have hw := mul_le_mul_of_nonneg_right (hs.2.trans hT) hb.le
    linarith only [hu,hv,hw,hb,mul_pos ht ha]
  have hg := add_le_add (weight_small ht.le ha hb) hf
  have hh : 0 ≤ (Axial.r (Axial.timeX s))^2/2*(2-1)*δ := by
    norm_num
    positivity
  refine (mul_le_mul_of_nonneg_left hg hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ δ*(B+T*A) by positivity)]

#print axioms weight_small
#print axioms exposure_small

end Early

end Dual

end
end Landau.Sharp
