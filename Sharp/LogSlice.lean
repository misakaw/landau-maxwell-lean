module
public import Sharp.LogClock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

theorem centered_quadratic {d E A B Y P : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ A*E)
    (hk : d*(A*E) ≤ 7/16) (hb : B*E^2 ≤ 1/2)
    (hp : P/2+Y+Y^2/d ≤ A*Y+B) :
    2*E*Y+E^2*(Y+P/2) ≤ d+1 := by
  have hd₀ : 0 < d := by linarith
  have hm : A*E ≤ 1/4 := by linarith only [hk,mul_le_mul_of_nonneg_right hd ha]
  have hh : d*(A*E) + d*(A*E)^2/4 + B*E^2 ≤ 1 := by
    linarith only [hk,hb,mul_le_mul hk hm ha (by norm_num : (0:ℝ) ≤ 7/16)]
  have h₀ := mul_le_mul_of_nonneg_left hp (sq_nonneg E)
  field_simp at h₀
  apply le_of_mul_le_mul_left _ hd₀
  linarith only [sq_nonneg (E*Y - d - d*A*E/2),h₀,mul_le_mul_of_nonneg_left hh hd₀.le]

theorem log_slice (hv : MomentFlow ν) (ht : logTime d ≤ t) {r s : ℝ}
    (hs : Rescaling r s) [IsProbabilityMeasure (law (flowLog ν r s t))]
    (h : Regular (flowLog ν r s t)) :
    2*(Real.exp (2*t)-1) * along (flowCoeff ν r s) (flowLog ν r s) t +
      (Real.exp (2*t)-1)^2 * (along (flowCoeff ν r s) (flowLog ν r s) t +
        rate (flowCoeff ν r s) (flowLog ν r s) t / 2) ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have ht₀ := (logTime_pos hd).trans_le ht
  have hr := thermal_strict hd ht₀
  have hR := thermalFactor_pos d t
  have hn := hv.normal t ht₀.le
  have := hn.prob
  have he : diffusion (flowLog ν r s t) = flowCoeff ν r s t := by
    exact hn.mixed_diffusion r hd hs
  have hq := order_pos hd
  have h₀ (i : Fin d) : 1-1 ≤ diffusivity (ν 0) i := by
    rw [sub_self]
    exact (hv.normal 0 le_rfl).diffusivity_nonneg hd i
  have h₁ (i : Fin d) : diffusivity (ν 0) i ≤ 1+1/order d := by
    rw [diffusivity,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne',order]
    linarith only [(hv.normal 0 le_rfl).diag_nonneg i]
  have hb := coeff_band hv ht₀.le zero_le_one (by positivity) h₀ h₁ hs
  have hh := centered_universal hd h (hn.mixed_trace r hs) hR.le hr
    (fun i => by rw [he];simpa only [one_mul] using (hb i).1)
    (fun i => by rw [he];simpa only [one_div,inv_mul_eq_div] using (hb i).2)
  rw [he] at hh
  have hp := sub_pos.mpr hr
  have he' := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  exact centered_quadratic (by exact_mod_cast hd) (by positivity) (log_coefficient hd ht)
    (by linarith only [thermal_budget hd ht₀.le]) hh

#print axioms centered_quadratic
#print axioms log_slice

end
end Landau.Sharp
