module
public import Sharp.MovingLimit28
public import Sharp.SmallKinematic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


variable {H : ℕ → ℝ} {V : ℕ → Space d} {ρ : ℕ → Measure (Space d)} {c : ℝ}

def edge (j : Fin d) (c : ℝ) : Space d :=
  fun i => if i = j then c else (d:ℝ)/order d

theorem data_limit (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hH : Tendsto H atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / H n) atTop (𝓝 c)) :
    Tendsto (fun n => data j (H n) (ρ n)) atTop (𝓝 (edge j c)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i = j
  · subst i
    simpa only [data,edge,ite_true] using hc
  have hh := ((Small.cold_axis hd hs hH hc hi).const_sub (d:ℝ)).div_const (order d)
  simpa only [data,edge,ite_eq_right hi,diffusivity,sub_zero] using hh

variable [NeZero d]

def output (j : Fin d) (t : ℝ) (μ : Measure (Space d)) (v : Space d) :=
  terminal (system j t v (data j t μ))

def tangent (j : Fin d) (c : ℝ) (v : Space d) :=
  terminal (system j 0 v (edge j c))

instance prob_output (j : Fin d) (t : ℝ) (μ : Measure (Space d)) (v : Space d) :
    IsProbabilityMeasure (output j t μ v) := terminal_prob _

instance prob_tangent (j : Fin d) (c : ℝ) (v : Space d) :
    IsProbabilityMeasure (tangent j c v) := terminal_prob _

/-- At the parabolic boundary, only the axial diffusivity divided by
time and the rescaled initial label enter the limiting law. -/
theorem output_limit (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hH : Tendsto H atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / H n) atTop (𝓝 c))
    (hv : Tendsto V atTop (𝓝 v)) {φ : Space d → ℝ}
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun n => pairing (output j (H n) (ρ n) (V n)) φ) atTop
      (𝓝 (pairing (tangent j c v) φ)) :=
  terminal_limit j (Small.zero_time hH) hv (data_limit hd hs hH hc) hφ hk

theorem output_moments (hd : 2 ≤ d) (hs : ∀ᶠ n in atTop, Standard (ρ n))
    (hH : Tendsto H atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => diffusivity (ρ n) j / H n) atTop (𝓝 c))
    (hv : Tendsto V atTop (𝓝 v)) :
    ∃ C : ℝ, ∀ n, Integrable weight (output j (H n) (ρ n) (V n)) ∧
      (∫ x, weight x ∂output j (H n) (ρ n) (V n)) ≤ C :=
  terminal_moments j (Small.zero_time hH) hv (data_limit hd hs hH hc)

#print axioms output_limit
#print axioms output_moments

end Moving

end
end Landau.Sharp
