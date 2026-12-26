module
public import Sharp.CovVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_low {d : ℕ} {ν : Curve d} {t m : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t)) (he : m = 1/order d)
    (hm : m ∈ Icc (1/6:ℝ) 1) (hs : 13/16 ≤ scale t) :
    sliceCost ν n t ≤ 1 + m/(1+m) := by
  have hd := hv.dim
  have hq := order_pos hd
  have hn : (d:ℝ)/order d=1+m := by rw [he];field_simp;unfold order;ring
  have hh := heat_late hd ht hs
  rw [← he,hn] at hh
  have h₀ : 0 ≤ m := by linarith [hm.1]
  have hy := heatRatio_pos hd t
  have hz : 0*order d^2 ≤ ∑ i, (sourceTemperature ν n i - 1)^2 := by
    rw [zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc (i : Fin d) : scale t^2*info (flowLog ν (regR n) (regS n) t) i ≤ 1 := by
    have ha := physical_axes hv (min_zero hv) t ht n i
    rw [zero_mul,add_zero,← pow_two] at ha
    exact ha
  apply (cv_variance hv ht n hr he hz hc).trans
  rw [mul_zero, mul_one]
  apply cv_decay h₀ hy.le hh (by norm_num)
  have hs' := pow_le_pow_left₀ (by norm_num) hs 2
  linarith only [hm.1,mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm.2),
    sq_nonneg (m-1/6),mul_le_mul_of_nonneg_left hs' (sq_nonneg (1+m))]

end
end Landau.Sharp
