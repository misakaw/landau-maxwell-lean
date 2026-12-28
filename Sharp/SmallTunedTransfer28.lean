module
public import Sharp.SmallRationalUniform28
public import Sharp.AxisRational28Bound
public import Sharp.TagBranchSolution28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

open Landau.Dynamics

variable {e : Fin d}

/-- The pointwise estimate is for an arbitrary normalized initial measure.
No approximation or smallness restriction is used in this step. -/
theorem price_le_tuned (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hδ : MinDiffusion μ (diffusivity μ e)) :
    clockPrice hd hs t (chordInfo μ (diffusivity μ e) ((d:ℝ)/order d) t)
      (clockProjection μ t) ≤ ∑ i, tunedAxis μ e t i := by
  rw [clock_price_min hd hs ht]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := upper_majorizes hd hs ht hδ rfl i
  by_cases he : i = e
  · subst i
    rw [tunedAxis,ite_eq_left rfl]
    rw [upper,ite_eq_left rfl] at hi
    apply mono _ hi
    unfold tunedMotion motion
    exact sub_le_sub (Speed.clock_axis_bound_rational hd hs ht e rfl hδ.2.1) le_rfl
  rw [tunedAxis,ite_eq_right he,axisOffer,ite_eq_right he]
  apply mono _ hi
  unfold motion
  exact sub_le_sub (Speed.clock_axis_bound_cold hd hs ht i) le_rfl

theorem dissipation_le_tuned (hv : MomentFlow ν) (he : ν 0 = μ) (ht : 0 < t)
    (hδ : MinDiffusion μ (diffusivity μ e)) :
    ScaledD ν t ≤ tunedOffer μ e t := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  exact mul_le_mul_of_nonneg_left
    ((chord_price_min hv he hs ht hδ).trans (price_le_tuned hv.dim hs ht hδ))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

/-- Any genuine violation at sufficiently short times has its smallest
directional diffusivity in a strictly smaller interval than the ramp test. -/
theorem narrow_violation (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
      (d:ℝ)+1 < ScaledD ξ t →
      ∃ i : Fin d, MinDiffusion (ξ 0) (diffusivity (ξ 0) i) ∧
        diffusivity (ξ 0) i < (7/25 * relaxationRate d)*t := by
  filter_upwards [self_mem_nhdsWithin,uniform_outside hd] with t ht hu
  have hp : 0 < t := ht
  intro ξ hv hbad
  obtain ⟨i,hi,hr⟩ := offer_alternative hv hp hbad
  refine ⟨i,hi,?_⟩
  by_contra! hn
  have h := hu i _ (hv.normal 0 le_rfl) ⟨(le_div_iff₀ hp).mpr hn,hr.2⟩
  exact hbad.not_ge ((dissipation_le_tuned hv rfl hp hi).trans h.le)

theorem cap_outside (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve d, MomentFlow ξ →
      (∀ i, (7/25 * relaxationRate d)*t ≤ diffusivity (ξ 0) i) →
      ScaledD ξ t ≤ (d:ℝ)+1 := by
  filter_upwards [narrow_violation hd] with t hn
  intro ξ hv hu
  by_contra! h
  obtain ⟨i,_,hi⟩ := hn ξ hv h
  exact hi.not_ge (hu i)

#print axioms price_le_tuned
#print axioms dissipation_le_tuned
#print axioms narrow_violation
#print axioms cap_outside

end Small

end
end Landau.Sharp
