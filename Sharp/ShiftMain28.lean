module
public import Sharp.AlignVerified28
public import Sharp.ShiftUniformAll28
public import Sharp.ShiftSecantAll28
public import Sharp.ShiftCloud28
public import Sharp.ChordHottest
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {ε : ℝ}

theorem uniform_rays (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin d, ∀ μ : Measure (Space d), Standard μ →
      MinDiffusion μ (diffusivity μ j) → Rays μ j t ε := by
  obtain ⟨_,_,hu⟩ := whole_range hd (Align.comparison hd) hε
  filter_upwards [hu] with t ht j μ hs hm
  exact (ht j μ hs hm).2

/-- One-sided, uniform little-oh bound for the transverse derivative of
the kinetic entropy of a single kernel. There is no constraint on the
starting label or on the ratio of the least diffusivity to time. -/
theorem transverse_point (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ μ : Measure (Space d), Standard μ →
      ∀ j : Fin d, (∀ i, diagonal μ i ≤ diagonal μ j) →
      ∀ x : Space d, ∀ s, 0 ≤ s →
        DifferentiableAt ℝ (dilation μ j t x) s ∧
        deriv (dilation μ j t x) s ≤ ε*s*(r2 (off j x)/t) := by
  filter_upwards [self_mem_nhdsWithin,uniform_rays hd hε] with t ht hu μ hs j hj x s hz
  exact (hu j μ hs (Chord.hottest_min hd hs hj)).dilation_bound ht x hz

/-- The averaging law may have different mean and covariance from those
of the law prescribing the linear equation. Only second moments enter. -/
theorem transverse_average (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ μ : Measure (Space d), Standard μ →
      ∀ j : Fin d, (∀ i, diagonal μ i ≤ diagonal μ j) →
      ∀ ρ : Measure (Space d), IsFiniteMeasure ρ → SecondMoments ρ →
      ∀ s, 0 < s → DifferentiableAt ℝ (averageH ρ μ j t) s ∧
        deriv (averageH ρ μ j t) s ≤ ε*s*((∫ x, r2 (off j x) ∂ρ)/t) := by
  have hc : Align.Comparison d := Align.comparison hd
  obtain ⟨B,hB,hu⟩ := whole_range hd hc hε
  filter_upwards [self_mem_nhdsWithin,hu] with t ht h μ hs j hj ρ hp hρ s hz
  obtain ⟨hg,hr⟩ := h j μ hs (Chord.hottest_min hd hs hj)
  exact hr.average_bound hg hd hc hB hs ht hρ hz

/-- The derivative at the true label distribution. This is the entropy
averaged after conditioning on the starting point. -/
theorem transverse_input (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ μ : Measure (Space d), Standard μ →
      ∀ j : Fin d, (∀ i, diagonal μ i ≤ diagonal μ j) →
        DifferentiableAt ℝ (averageH μ μ j t) 1 ∧
        deriv (averageH μ μ j t) 1 ≤ ε * (order d * (diffusivity μ j/t)) := by
  filter_upwards [transverse_average hd hε] with t ht μ hs j hj
  have := hs.prob
  have h := ht μ hs j hj μ inferInstance hs.toSecondMoments 1 one_pos
  rw [side_value hd hs j,mul_one,mul_div_assoc] at h
  exact h

theorem transverse_increment (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ μ : Measure (Space d), Standard μ →
      ∀ j : Fin d, (∀ i, diagonal μ i ≤ diagonal μ j) →
      ∀ u v, 0 ≤ u → u ≤ v →
        averageH μ μ j t v - averageH μ μ j t u ≤
          ε/2*(v^2-u^2)*(order d*(diffusivity μ j/t)) := by
  filter_upwards [self_mem_nhdsWithin,uniform_rays hd hε] with t ht hu μ hs j hj u v h₀ hv
  exact (hu j μ hs (Chord.hottest_min hd hs hj)).finite_average
    hd (Align.comparison hd) hs ht h₀ hv

#print axioms uniform_rays
#print axioms transverse_point
#print axioms transverse_average
#print axioms transverse_input
#print axioms transverse_increment

end Shift

end
end Landau.Sharp
