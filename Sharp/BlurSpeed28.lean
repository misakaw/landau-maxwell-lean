module
public import Sharp.BlurQuotient28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {i : Fin d}

variable (H : Interpolation ρ μ a δ)
include H

variable (hv : VelocityLimit E ρ μ a t V)
include hv


theorem Interpolation.speed_square (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (H.speed t i) (fun p => (V p i)^2) := by
  have hu : Tendsto (fun x : ℝ => (x,x)) (𝓝[≠] (0:ℝ)) clockFilter :=
    tendsto_id.prodMk tendsto_id
  have hh := clock_event ht zero_lt_one
  have hp := scalar_speed_limit (w := fun h p => quotient E ρ a t h p i) (hv.1 i)
    (hh.mono fun _ h => H.quot_mem E ht h.2.1 i) (hv.2 i)
  refine ⟨(hv.1 i).integrable_sq,tendsto_nhds_unique hp ?_⟩
  simpa only [sq,Function.comp_def] using (H.quot_limit E ht i).comp hu

theorem Interpolation.speed_label (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (-2*Real.exp (-2*t)*diagonal μ i)
      (fun p => p.2 i * V p i) := by
  have hh := clock_event ht zero_lt_one
  have hy := clock_label_mem E H.input i
  have hp := scalar_pair_limit (w := fun h p => quotient E ρ a t h p i) hy
    (hv.1 i) (hh.mono fun _ h => H.quot_mem E ht h.2.1 i) (hv.2 i)
  have hd : HasDerivAt (fun u => Real.exp (-2*u)*diagonal μ i)
      (-2*Real.exp (-2*t)*diagonal μ i) t := by
    apply ((((hasDerivAt_id' t).const_mul (-2)).exp).mul_const (diagonal μ i)).congr_deriv
    ring
  refine ⟨hy.integrable_mul (hv.1 i),
    tendsto_nhds_unique hp (hd.tendsto_slope_zero.congr' ?_)⟩
  filter_upwards [hh] with h h'
  rw [smul_eq_mul,← (((H.label E h'.2.1 i).sub (H.label E ht i)).scale h⁻¹).value]
  apply integral_congr_ae
  filter_upwards with p
  simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem Interpolation.speed_position (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) ((1-δ)*relaxationRate d*(1-clockTemp ρ t i)/2 -
      δ*Real.exp (-2*t)) (fun p => position E ρ a t p i * V p i) := by
  have hT := ((((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp).mul_const
    (diagonal ρ i-1)).const_add 1
  have hU := ((hasDerivAt_id' t).const_mul (-2)).exp
  have hd : HasDerivAt (fun r => (1-δ)*clockTemp ρ r i + δ * Real.exp (-2*r))
      (2*((1-δ)*relaxationRate d*(1-clockTemp ρ t i)/2 - δ*Real.exp (-2*t))) t := by
    apply ((hT.const_mul (1-δ)).add (hU.const_mul δ)).congr_deriv
    unfold clockTemp thermalFactor
    ring
  have hh := clock_event ht zero_lt_one
  have hY := H.mem E ht i
  have hs := hh.mono fun _ h => H.quot_mem E ht h.2.1 i
  have h₁ := scalar_pair_limit (w := fun h p => quotient E ρ a t h p i) hY
    (hv.1 i) hs (hv.2 i)
  have h₂ := scalar_speed_limit (w := fun h p => quotient E ρ a t h p i)
    (hv.1 i) hs (hv.2 i)
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₃ := (h₁.const_mul 2).add (h₀.mul h₂)
  rw [zero_mul,add_zero] at h₃
  refine ⟨hY.integrable_mul (hv.1 i),mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (tendsto_nhds_unique h₃ (hd.tendsto_slope_zero.congr' ?_))⟩
  filter_upwards [hh,hs] with h hh' hk
  have h₄ : Mean (E.P.prod μ) (∫ p, position E ρ a t p i*quotient E ρ a t h p i ∂E.P.prod μ)
      (fun p => position E ρ a t p i*quotient E ρ a t h p i) := ⟨hY.integrable_mul hk,rfl⟩
  have h₅ : Mean (E.P.prod μ) (∫ p, (quotient E ρ a t h p i)^2 ∂E.P.prod μ)
      (fun p => (quotient E ρ a t h p i)^2) := ⟨hk.integrable_sq,rfl⟩
  rw [smul_eq_mul]
  refine (((H.square E hh'.2.1 i).sub (H.square E ht i)).scale h⁻¹).eq
    ((h₄.scale 2).add (h₅.scale h)) ?_
  intro p
  simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have := hh'.1
  field_simp
  ring

#print axioms Interpolation.speed_square
#print axioms Interpolation.speed_label
#print axioms Interpolation.speed_position

end Blur

end
end Landau.Sharp
