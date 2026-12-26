module
public import Sharp.ExtremeFactor
public import Sharp.ClockCeiling
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def extremeBound (d : ℕ) (t : ℝ) :=
  heatRatio d t * scale t^2 *
    ((3+1/(2*order d))/fisherClock d t - 5/2/(1-thermalFactor d t))

theorem extreme_limit {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (extremeBound d) (𝓝[>] 0) (𝓝 (3+1/(2*order d))) := by
  let y := heatRatio d
  let f := fisherClock d
  let n := (d:ℝ)/order d
  let K := fun x => y x*scale x^2
  let R := thermalFactor d
  have hq := order_pos hd
  have hn : 0 < n := by unfold n;positivity
  have hy : Tendsto y (𝓝[>] 0) (𝓝 n) := by
    have h : Continuous y := by unfold y heatRatio thermalFactor;fun_prop
    have h₀ : y 0 = n := by simp [y,n,heatRatio,thermalFactor]
    exact h₀ ▸ h.continuousAt.continuousWithinAt
  have hs : Tendsto scale (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous scale := by unfold scale;fun_prop
    have h₀ : scale 0 = 0 := by simp [scale]
    simpa only [h₀] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₁ : Tendsto (fun t => K t/f t) (𝓝[>] 0) (𝓝 1) := by
    have hl : Tendsto (fun t => y t/n) (𝓝[>] 0) (𝓝 1) := by
      simpa only [div_self hn.ne'] using hy.div_const n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hk : 0 < K t := mul_pos (heatRatio_pos hd _) (sq_pos_of_pos (scale_range ht).1)
      have hf : 0 < f t := hk.trans_le (damped_clock hd (le_of_lt ht))
      rw [div_le_div_iff₀ hn hf]
      unfold K
      exact (mul_le_mul_of_nonneg_left (clock_ceiling hd (le_of_lt ht))
        (heatRatio_pos hd _).le).trans_eq (by unfold y n;ring)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hk : 0 < K t := mul_pos (heatRatio_pos hd _) (sq_pos_of_pos (scale_range ht).1)
      have hf : K t ≤ f t := damped_clock hd (le_of_lt ht)
      exact (div_le_one (hk.trans_le hf)).mpr hf
  have h₂ : Tendsto (fun t => K t/(1-R t)) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun t => y t*scale t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hy.mul hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (mul_nonneg (heatRatio_pos hd _).le (sq_nonneg _))
        (sub_nonneg.mpr (thermal_strict hd ht).le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ha := (scale_range ht).1
      have hb := (scale_range ht).2
      have hh : scale t ≤ 1-R t := by
        have h : R t ≤ (1-scale t)^2 := by
          simpa [scale] using thermalFactor_le_sq hd t (le_of_lt ht)
        nlinarith
      rw [div_le_iff₀ (sub_pos.mpr (thermal_strict hd ht))]
      unfold K
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (mul_nonneg (heatRatio_pos hd _).le ha.le)
  have h := (h₁.const_mul (3+1/(2*order d))).sub (h₂.const_mul (5/2))
  rw [mul_one,mul_zero,sub_zero] at h
  refine h.congr fun t => ?_
  dsimp [extremeBound,K,y,R,f]
  ring

end
end Landau.Sharp
