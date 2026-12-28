module
public import Sharp.WorkAverage28
public import Sharp.WorkScale28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}


variable {τ σ : ℕ → ℝ} {u : ℕ → Space d} {x : Space d}

theorem recip_limit (hs : 0 < s) (hσ : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun n => recip (σ n)) atTop (𝓝 (recip s)) :=
  hσ.sqrt.inv₀ (Real.sqrt_pos.mpr hs).ne'

theorem mix_limit (hv : LinearLaw M ν) (ht : 0 < t) (hs : 0 < s)
    (ha : Tendsto τ atTop (𝓝 t)) (hσ : Tendsto σ atTop (𝓝 s))
    (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => mix (ν (τ n)) 1 (σ n) (u n)) atTop
      (𝓝 (mix (ν t) 1 s x)) := by
  have hr := recip_limit hs hσ
  rw [scaled_mix _ hs]
  apply ((hr.pow d).mul
    (average_limit hv ht (GaussTerm.normal zero_lt_one) ha hr (hr.smul hx))).congr'
  filter_upwards [hσ.eventually (lt_mem_nhds hs)] with n hn
  exact (scaled_mix _ hn _).symm

theorem partial_limit (hv : LinearLaw M ν) (ht : 0 < t) (hs : 0 < s)
    (ha : Tendsto τ atTop (𝓝 t)) (hσ : Tendsto σ atTop (𝓝 s))
    (hx : Tendsto u atTop (𝓝 x)) (i : Fin d) :
    Tendsto (fun n => D i (mix (ν (τ n)) 1 (σ n)) (u n)) atTop
      (𝓝 (D i (mix (ν t) 1 s) x)) := by
  let _ := hv.prob _ ht.le
  have hr := recip_limit hs hσ
  rw [scaled_partial _ hs]
  apply ((hr.pow (d+1)).mul
    (average_limit hv ht ((GaussTerm.normal zero_lt_one).partialD i) ha hr (hr.smul hx))).congr'
  filter_upwards [hσ.eventually (lt_mem_nhds hs),ha.eventually (lt_mem_nhds ht)] with n hn hn'
  let _ := hv.prob _ hn'.le
  exact (scaled_partial _ hn _ _).symm

/-- The Gaussian score at a moving point with a varying smoothing
variance. Only the variance at the limit point must be strictly positive. -/
theorem score_limit (hv : LinearLaw M ν) (ht : 0 < t) (hs : 0 < s)
    (ha : Tendsto τ atTop (𝓝 t)) (hσ : Tendsto σ atTop (𝓝 s))
    (hx : Tendsto u atTop (𝓝 x)) (i : Fin d) :
    Tendsto (fun n => D i (logMix (ν (τ n)) 1 (σ n)) (u n)) atTop
      (𝓝 (D i (logMix (ν t) 1 s) x)) := by
  let _ := hv.prob _ ht.le
  rw [log_score _ hs]
  apply ((partial_limit hv ht hs ha hσ hx i).div
    (mix_limit hv ht hs ha hσ hx) (mix_pos _ _ _ hs).ne').congr'
  filter_upwards [hσ.eventually (lt_mem_nhds hs),ha.eventually (lt_mem_nhds ht)] with n hn hn'
  let _ := hv.prob _ hn'.le
  exact (log_score _ hn _ _).symm

#print axioms score_limit

end Work

end
end Landau.Sharp
