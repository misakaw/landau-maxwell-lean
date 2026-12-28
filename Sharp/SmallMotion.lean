module
public import Sharp.SmallParabolicProfile28
public import Sharp.SpeedIntegral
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

def ratio (d : ℕ) (δ t : ℝ) := relaxationRate d*t/(δ+relaxationRate d*t)

def shift (d : ℕ) (g H : ℝ) :=
  H*(g^2+g/order d+((3*g+1/order d)/2+3*relaxationRate d/4)/order d)

def motion (μ : Measure (Space d)) (i : Fin d) (g t H k : ℝ) :=
  Speed.bound μ i g t H k - 4*Real.exp (-2*t)^2*diagonal μ i

theorem ratio_limit (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => ratio d (diffusivity (ρ n) e) (τ n)) l
      (𝓝 (relaxationRate d/(c+relaxationRate d))) := by
  have hL := relaxationRate_pos hd
  have hh := (tendsto_const_nhds (x := relaxationRate d)).div
    (he.add_const (relaxationRate d)) (by positivity)
  refine hh.congr' ?_
  filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
  have hp : 0 < τ n := hn
  simp only [Pi.div_apply,ratio]
  rw [div_add' _ _ _ hp.ne',div_div_eq_mul_div]

theorem uniform_limit (hd : 2 ≤ d) (hc : 0 ≤ c) (h : Tendsto τ l (𝓝[>] 0))
    (he : Tendsto (fun n => diffusivity (ρ n) e/τ n) l (𝓝 c)) :
    Tendsto (fun n => (τ n)^2*(1/bandClock d (diffusivity (ρ n) e) (τ n))) l
      (𝓝 (1/(relaxationRate d+2*c))) := by
  have hL := relaxationRate_pos hd
  have hh := ((Chord.fisher_slope hd).comp h).add (((Chord.drift_slope hd).comp h).mul he)
  refine (tendsto_const_nhds.div hh (by positivity)).congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply,Function.comp_def]
  rw [Chord.band_expansion,div_mul_div_comm,← sq,← add_div,div_div_eq_mul_div,mul_comm (Chord.driftWidth _ _)]
  ring

theorem cold_unif (hd : 2 ≤ d) (h : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun n => τ n*(2/Chord.upperWidth d (τ n))) l
      (𝓝 (order d/(d:ℝ))) := by
  have hq := order_pos hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh := (tendsto_const_nhds (x := (2:ℝ))).div
    ((Chord.upper_slope hd).comp h) (by positivity)
  rw [show 2/(2*((d:ℝ)/order d)) = order d/(d:ℝ) by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply,Function.comp_def,div_div_eq_mul_div]
  ring

theorem shift_hot (hd : 2 ≤ d) :
    -1+shift d (2+(order d)⁻¹) (order d) - 4*(d:ℝ) = 7*relaxationRate d/4 := by
  have := order_pos hd
  unfold shift relaxationRate
  field_simp
  unfold order
  ring

#print axioms ratio_limit
#print axioms uniform_limit
#print axioms cold_unif
#print axioms shift_hot

end Small

end
end Landau.Sharp
