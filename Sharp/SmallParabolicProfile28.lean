module
public import Sharp.SmallVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Small

variable {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {ρ : ι → Measure (Space d)}
  {e i : Fin d} {c : ℝ}

theorem zero_time (h : Tendsto τ l (𝓝[>] 0)) : Tendsto τ l (𝓝 0) :=
  h.mono_right nhdsWithin_le_nhds

theorem temp_zero {f : ι → ℝ} (h : Tendsto τ l (𝓝[>] 0))
    (hf : Tendsto (fun n => f n/τ n) l (𝓝 c)) : Tendsto f l (𝓝 0) := by
  have hi := hf.mul (zero_time h)
  rw [mul_zero] at hi
  refine hi.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (show 0 < τ n from hn))

theorem factor_one (d : ℕ) (h : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun n => thermalFactor d (τ n)) l (𝓝 1) := by
  have hh := (Chord.thermal_ode d 0).continuousAt.tendsto.comp (zero_time h)
  simpa only [Function.comp_def,thermalFactor,mul_zero,Real.exp_zero] using hh

theorem u_one (h : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun n => Real.exp (-2*τ n)^2) l (𝓝 1) := by
  simpa only [mul_zero,Real.exp_zero,one_pow] using
    (((zero_time h).const_mul (-2)).rexp.pow 2)

theorem hot_variance (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => clockVar (ρ n) (τ n) e / (τ n)^2) l
      (𝓝 (2*relaxationRate d+4*c)) := by
  have hq := order_pos hd
  have hh := ((var_slope hd).comp h).add
    ((he.const_mul (order d)).mul ((gap_slope hd).comp h))
  rw [show order d*c*(4/order d) = 4*c by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [var_expand hd]
  simp only [Function.comp_def]
  ring

theorem hot_half (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => clockVarHalf (ρ n) (τ n) e / τ n) l (𝓝 (2*relaxationRate d+2*c)) := by
  have hq := order_pos hd
  have ha : Tendsto (fun n => axisRate d (τ n)) l (𝓝 (2/order d)) := by
    have hh := ((factor_one d h).const_mul (relaxationRate d/2)).sub
      ((u_one h).const_mul 2)
    rw [show relaxationRate d/2*1-2*1 = 2/order d by linear_combination (rate_diff hd)/2] at hh
    exact hh
  have hh := (((gap_slope hd).comp h).const_mul (2*(d:ℝ))).add
    ((he.const_mul (order d)).mul ha)
  rw [show order d*c*(2/order d) = 2*c by field_simp,
    show 2*(d:ℝ)*(4/order d) = 2*relaxationRate d by unfold relaxationRate;ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [half_expand hd]
  simp only [Function.comp_def]
  ring

theorem cold_variance (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0))
    (hi : Tendsto (fun n => diagonal (ρ n) i) l (𝓝 0)) :
    Tendsto (fun n => clockVar (ρ n) (τ n) i / τ n) l (𝓝 (relaxationRate d)) := by
  have hf : Tendsto (fun t => (1-thermalFactor d t)/t) (𝓝[>] (0:ℝ))
      (𝓝 (relaxationRate d)) :=
    Chord.first_limit (f := fun t => 1-thermalFactor d t) (by simp [thermalFactor])
      (((Chord.thermal_ode d 0).const_sub 1).congr_deriv (by simp [thermalFactor]))
  have hh := (hf.comp h).sub (hi.mul ((gap_slope hd).comp h))
  rw [zero_mul,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards with n
  simp only [Function.comp_def,clockVar,clockTemp,axisGap]
  ring

theorem cold_half (h : Tendsto τ l (𝓝[>] 0))
    (hi : Tendsto (fun n => diagonal (ρ n) i) l (𝓝 0)) :
    Tendsto (fun n => clockVarHalf (ρ n) (τ n) i) l (𝓝 (relaxationRate d/2)) := by
  have h₁ := ((factor_one d h).mul (hi.const_sub 1)).const_mul (relaxationRate d/2)
  have hh := h₁.add (((u_one h).const_mul 2).mul hi)
  simp only [sub_zero,mul_one,mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold clockVarHalf clockTemp
  ring

#print axioms hot_variance
#print axioms hot_half
#print axioms cold_variance
#print axioms cold_half

end Small

end
end Landau.Sharp
