module
public import Sharp.BlurGram28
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


variable {ρ : Measure (Space d)}

/-- Time-coupled covariance tensor for an interpolated input.
The extra term is the same in every coordinate. -/
def mixed (ρ : Measure (Space d)) (δ : ℝ) (i : Fin d) (s t : ℝ) : ℝ :=
  (1-δ) * clockCoordinate ρ i s t + δ * Real.exp (-clockRate s t)

theorem average (hs : Standard μ) (ha : 0 < a) (hc : a^2 = 1-δ)
    (hm : ∀ i, diagonal μ i = δ + a^2 * diagonal ρ i) (i : Fin d) (s t : ℝ) :
    Mean μ (mixed ρ δ i s t) (fun z =>
      a^2 * ((clockAxisGram ρ i (a⁻¹ • z) s t + clockGram ρ (a⁻¹ • z) s t)/d)) := by
  have := hs.prob
  have h₁ := (((hs.mean_second i).sub
    (Mean.const (μ := μ) (a^2 * diagonal ρ i))).scale (d:ℝ)).sub
      (hs.total.sub (Mean.const (μ := μ) (a^2 * d)))
  have h₂ := (Mean.const (μ := μ) (a^2 * clockCoordinate ρ i s t)).add
    (((h₁.scale (Real.exp (-clockAxisRate d s t))).add
      ((hs.total.sub (Mean.const (μ := μ) (a^2 * d))).scale
        (Real.exp (-clockRate s t)))).div (d:ℝ))
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  refine (h₂.change_value ?_).congr ?_
  · rw [hm i,hc,mixed]
    field_simp
    ring
  intro z
  simp only [clockCoordinate,clockAxisGram,clockGram,clockAxisMean,clockAxis,clockDot_self,
    r2_smul,Pi.smul_apply,smul_eq_mul,clockResponse]
  field_simp
  ring

variable [NeZero d]

theorem cross (E : Experiment d) (hd : 2 ≤ d) (hr : Standard ρ)
    (hs : Standard μ) (ha : 0 < a) (hc : a^2 = 1-δ)
    (hm : ∀ i, diagonal μ i = δ + a^2 * diagonal ρ i)
    (hu : 0 < s) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (mixed ρ δ i s t) (fun p =>
      position E ρ a s p i * position E ρ a t p i) := by
  have := hs.prob
  have hi : Integrable (fun p => position E ρ a s p i * position E ρ a t p i) (E.P.prod μ) :=
    (position_mem E hd hr hs ha hu i).integrable_mul (position_mem E hd hr hs ha ht i)
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi,← (average hs ha hc hm i s t).value]
  apply integral_congr_ae
  filter_upwards with z
  refine (((section_cross E hd hr (a⁻¹ • z) hu ht i).scale (a^2)).congr ?_).value
  intro w
  simp only [position,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms cross

end Blur

end
end Landau.Sharp
