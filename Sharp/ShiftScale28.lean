module
public import Sharp.ShiftMarginal28
public import Sharp.LinearPoint28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


def noiseScale (d : ℕ) (t : ℝ) := Real.sqrt (bandClock d 0 t)
def multiplier (d : ℕ) (t : ℝ) := Real.sqrt t / noiseScale d t

theorem noise_pos (hd : 2 ≤ d) (ht : 0 < t) :
    0 < noiseScale d t :=
  Real.sqrt_pos.mpr (bandClock_pos_of_pos hd le_rfl zero_le_one ht)

theorem noise_sq (hd : 2 ≤ d) (ht : 0 < t) :
    noiseScale d t ^ 2 = bandClock d 0 t :=
  Real.sq_sqrt (bandClock_pos_of_pos hd le_rfl zero_le_one ht).le

theorem noise_floor (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2) :
    t^2 ≤ bandClock d 0 t := by
  have he : t ≤ Landau.Sharp.scale t := by
    unfold Landau.Sharp.scale
    rw [show -2*t = -(2*t) by ring,Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀
      (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t))
      (by linarith : 0 ≤ 1-t)]
  have hb := bandClock_lower hd le_rfl zero_le_one ht.le
  rw [zero_mul,add_zero,← sq] at hb
  exact (pow_le_pow_left₀ ht.le he 2).trans hb

theorem multiplier_bound (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2) :
    multiplier d t ^ 2 * t ≤ 1 := by
  rw [multiplier,div_pow,Real.sq_sqrt ht.le,noise_sq hd ht,div_mul_eq_mul_div,← sq]
  exact div_le_one_of_le₀ (noise_floor hd ht ht') (bandClock_pos_of_pos hd le_rfl zero_le_one ht).le

variable [NeZero d] {j : Fin d} {x w : Space d} {E : Experiment d} {K : ℝ}

def scaledV (E : Experiment d) (μ : Measure (Space d)) (t : ℝ) (w : Space d) (p : Records d) :=
  multiplier d t • disturbance E μ t w p

theorem scaled_model (hd : 2 ≤ d) (ht : 0 < t) (x : Space d)
    (hb : ∀ᵐ p ∂E.P, r2 (disturbance E μ t w p) ≤ K) :
    Model E.P (noiseScale d t) (source E μ t x) (scaledV E μ t w) := by
  have hv := disturbance_meas E μ t w
  refine ⟨noise_pos hd ht,source_meas E μ t x,by unfold scaledV; fun_prop,
    (multiplier d t)^2*|K|,by positivity,?_⟩
  filter_upwards [hb] with p hp
  rw [scaledV,r2_smul]
  exact mul_le_mul_of_nonneg_left (hp.trans (le_abs_self _)) (sq_nonneg _)

theorem scaled_moment (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2) (hk : 0 ≤ K)
    (hm : moment6 E.P (disturbance E μ t w) ≤ K*t^3) :
    moment6 E.P (scaledV E μ t w) ≤ K := by
  simp only [moment6,scaledV,r2_smul,mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg (sq_nonneg _) _)).trans ?_
  rw [mul_left_comm,← mul_pow]
  apply mul_le_of_le_one_right hk
  exact pow_le_one₀ (mul_nonneg (sq_nonneg _) ht.le) (multiplier_bound hd ht ht')

#print axioms scaled_moment

end Shift

end
end Landau.Sharp
