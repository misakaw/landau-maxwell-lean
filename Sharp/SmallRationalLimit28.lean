module
public import Sharp.SmallRationalCost28
public import Sharp.SmallSelection28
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

def tunedMotion (μ : Measure (Space d)) (i : Fin d) (t : ℝ) :=
  motion μ i (clockAxisG d) t (order d)
    (Speed.rationalK (diffusivity μ i/(relaxationRate d*t)))

def tunedAxis (μ : Measure (Space d)) (e : Fin d) (t : ℝ) (i : Fin d) :=
  if i = e then charge (clockVar μ t i) (clockVarHalf μ t i)
    (tunedMotion μ i t) (1/bandClock d (diffusivity μ i) t)
  else axisOffer μ e t i

def tunedOffer (μ : Measure (Space d)) (e : Fin d) (t : ℝ) :=
  (Real.exp (2*t)-1)*∑ i, tunedAxis μ e t i

theorem continuous_rational (hc : 0 ≤ c) : ContinuousAt Speed.rationalK c := by
  unfold Speed.rationalK
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

theorem tuned_motion_limit (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => tunedMotion (ρ n) e (τ n)) l
      (𝓝 (c+7*relaxationRate d/4+relaxationRate d/4*Speed.rationalK (c/relaxationRate d))) := by
  have hL := relaxationRate_pos hd
  have hk := (continuous_rational (div_nonneg hc hL.le)).tendsto.comp
    (he.div_const (relaxationRate d))
  have hf := (hot_motion hd hc h he).add ((hk.sub
    (ratio_limit hd hc h he)).const_mul (relaxationRate d/4))
  let L := relaxationRate d
  rw [show c+7*L/4+L/4*(L/(c+L))+L/4*(Speed.rationalK (c/L)-L/(c+L)) =
    c+7*L/4+L/4*Speed.rationalK (c/L) by ring] at hf
  refine hf.congr' ?_
  filter_upwards with n
  simp only [Function.comp_def,div_div, mul_comm (τ n) (relaxationRate d)]
  unfold tunedMotion motion Speed.bound
  ring

theorem tuned_hot_limit (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => τ n*tunedAxis (ρ n) e (τ n) e) l
      (𝓝 (rationalCost (relaxationRate d) c)) := by
  have hL := relaxationRate_pos hd
  have hh := charge_cont _ _ _ _ (by positivity : 2*relaxationRate d+4*c ≠ 0)
    (hot_variance hd h he) (hot_half hd h he) (tuned_motion_limit hd hc h he)
    (uniform_limit hd hc h he)
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  rw [tunedAxis,ite_eq_left rfl]
  exact (hot_scale _ _ _ _ (show 0 < τ n from hn)).symm

#print axioms tuned_hot_limit

end Small

end
end Landau.Sharp
