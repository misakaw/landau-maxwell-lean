module
public import Sharp.SmallMotion
public import Sharp.SmallAxes
public import Sharp.AxisBudget28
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

theorem hot_axis (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => diagonal (ρ n) e) l (𝓝 (d:ℝ)) := by
  have hf := ((temp_zero (f := fun n => diffusivity (ρ n) e) h he).const_mul
    (order d)).const_sub (d:ℝ)
  rw [mul_zero,sub_zero] at hf
  exact hf.congr' (Eventually.of_forall fun n => (hot_diff hd (μ := ρ n) (e := e) rfl).symm)

theorem cold_axis (hd : 2 ≤ d) (hs : ∀ᶠ n in l, Standard (ρ n))
    (h : Tendsto τ l (𝓝[>] 0)) (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c))
    (hi : i ≠ e) : Tendsto (fun n => diagonal (ρ n) i) l (𝓝 0) := by
  have hf := (temp_zero (f := fun n => diffusivity (ρ n) e) h he).const_mul (order d)
  rw [mul_zero] at hf
  refine squeeze_zero' ?_ ?_ hf
  · filter_upwards [hs] with n hn
    exact hn.diag_nonneg i
  filter_upwards [hs] with n hn
  exact cold_diff hd hn (e := e) rfl hi

theorem hot_motion (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => motion (ρ n) e (clockAxisG d) (τ n) (order d)
      (ratio d (diffusivity (ρ n) e) (τ n))) l
      (𝓝 (c+7*relaxationRate d/4+relaxationRate d/4*(relaxationRate d/(c+relaxationRate d)))) := by
  have hf := ((he.sub_const 1).add ((zero_time h).const_mul 4)).add_const
    (shift d (clockAxisG d) (order d))
  have hk := ((ratio_limit hd hc h he).add
    (((zero_time h).const_mul (2*clockAxisG d)).div_const (d:ℝ))).const_mul (relaxationRate d/4)
  have hh := (hf.add hk).sub (((u_one h).const_mul 4).mul (hot_axis hd h he))
  simp only [mul_zero,zero_div,add_zero,mul_one] at hh
  rw [show c-1+shift d (clockAxisG d) (order d) +
      relaxationRate d/4*(relaxationRate d/(c+relaxationRate d)) - 4*(d:ℝ) =
      c+7*relaxationRate d/4+relaxationRate d/4*(relaxationRate d/(c+relaxationRate d)) by
    unfold clockAxisG
    linear_combination shift_hot hd] at hh
  exact hh

theorem cold_motion (h : Tendsto τ l (𝓝[>] 0))
    (hi : Tendsto (fun n => diagonal (ρ n) i) l (𝓝 0)) :
    Tendsto (fun n => τ n*motion (ρ n) i (clockAxisG d) (τ n) (order d) 1) l
      (𝓝 (relaxationRate d/4)) := by
  have ha := (hi.const_sub (d:ℝ)).div_const (order d)
  have hf := ((zero_time h).const_mul 4).const_add (-1) |>.add_const
    (shift d (clockAxisG d) (order d))
  have hk := ((((zero_time h).const_mul (2*clockAxisG d)).div_const
    (d:ℝ)).const_add 1).const_mul (relaxationRate d/4)
  have hh := ha.add ((zero_time h).mul
    ((hf.add hk).sub (((u_one h).const_mul 4).mul hi)))
  rw [zero_mul,add_zero,sub_zero,
    show (d:ℝ)/order d = relaxationRate d/4 by unfold relaxationRate; ring] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  have hp : 0 < τ n := hn
  unfold motion Speed.bound shift diffusivity
  field_simp
  ring

#print axioms hot_motion
#print axioms cold_motion

end Small

end
end Landau.Sharp
