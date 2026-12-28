module
public import Sharp.PlaneBudget28Box
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

theorem chi_pos (ht : 0 < t) : 0 < chi t := by
  rw [chi,sub_pos,Real.exp_lt_one_iff]
  linarith

theorem chi_mono : Monotone chi := by
  intro a b hab
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hab)) _

def remainder (t : ℝ) := (t-chi t)/(chi t)^2

theorem rem_reconstruct (ht : 0 < t) : remTime (chi t) (remainder t) = t :=
  physical_remTime_reconstruct (chi_pos ht).ne'

theorem rem_bounds (ht : 0 < t) (hu : chi t ≤ 1/5) :
    1/2 ≤ remainder t ∧ remainder t ≤ 3/5 := by
  have h := chi_pos ht
  have he : Real.log (1-chi t) = -t := by rw [chi,sub_sub_cancel,Real.log_exp]
  unfold remainder
  generalize chi t = x at he hu h ⊢
  have hr := Real.abs_log_sub_add_sum_range_le
    (show |x| < 1 by rw [abs_of_pos h];linarith) 4
  have hf : |x+x^2/2+x^3/3+x^4/4-t| ≤ x^5/(1-x) := by
    rw [he,abs_of_pos h] at hr
    norm_num [Finset.sum_range_succ] at hr
    simpa only [sub_eq_add_neg,add_comm (-t)] using hr
  have hp : 0 < 1-x := by linarith
  have h2 : x^2 ≤ 1/25 := (pow_le_pow_left₀ h.le hu 2).trans (by norm_num)
  have hb : x^5/(1-x) ≤ x^3/20 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (show x^2 ≤ (1-x)/20 by linarith)
      (pow_nonneg h.le 3)]
  have hs : 0 < x^2 := sq_pos_of_pos h
  obtain ⟨ha,hb'⟩ := abs_le.mp hf
  constructor
  · rw [le_div_iff₀ hs]
    linarith only [hb,hb',pow_pos h 3,pow_pos h 4]
  · rw [div_le_iff₀ hs]
    linarith only [hb,ha,mul_le_mul_of_nonneg_right hu hs.le,
      mul_le_mul_of_nonneg_right h2 hs.le,hs]

theorem envelope_positive (ht : 0 < t) (hu : chi t ≤ 1/5) :
    0 < linPactual (chi t) (remainder t) ∧ 0 < linQactual (chi t) (remainder t) := by
  have hx := chi_pos ht
  have hy := (rem_bounds ht hu).1
  have hy' := (rem_bounds ht hu).2
  have hy0 : 0 < remainder t := by linarith
  have hH : 0 < remH (chi t) (remainder t) := by rw [remH]; positivity
  obtain ⟨hp,hq⟩ := linear_scale_envelopes _ _ hH.ne'
  rw [hp,hq,rem_reconstruct ht]
  have ht' : t ≤ 1/4 := by
    have hl := mul_le_mul hy' (pow_le_pow_left₀ hx.le hu 2) (sq_nonneg _) (by norm_num)
    have hr := rem_reconstruct ht
    rw [remTime] at hr
    linarith only [hl,hr,hu]
  have ha := mul_le_mul_of_nonneg_right ht' (sq_nonneg t)
  have hP : 0 < 31/5 -22*t+46*t^2-49*t^3 := by linarith only [ht',ha,sq_nonneg t]
  have hQ : 0 < 11-40*t+77*t^2-87*t^3 := by linarith only [ht',ha,sq_nonneg t]
  exact ⟨mul_pos (by positivity) hP,mul_pos (by positivity) hQ⟩

#print axioms rem_bounds
#print axioms envelope_positive

end PlaneAxis

end
end Landau.Sharp
