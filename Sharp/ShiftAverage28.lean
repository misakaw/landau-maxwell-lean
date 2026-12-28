module
public import Sharp.AlignIntegrate28
public import Sharp.ShiftParametric28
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


variable {j : Fin d} {ρ : Measure (Space d)} {ε B : ℝ}

theorem side_integrable (hρ : SecondMoments ρ) (j : Fin d) :
    Integrable (fun x => r2 (off j x)) ρ := by
  simp only [off_sq]
  exact hρ.total.1.sub (hρ.velocity j).integrable_sq

theorem side_value (hd : 2 ≤ d) (hs : Standard μ) (j : Fin d) :
    ∫ x, r2 (off j x) ∂μ = order d * diffusivity μ j := by
  simp only [off_sq]
  rw [integral_sub hs.total.1 (hs.mean_second j).1, hs.total.value,
    (hs.mean_second j).value,diffusivity,mul_div_cancel₀ _ (order_pos hd).ne']

variable [NeZero d]

/-- Average of conditional kinetic entropies. The averaging measure
and the law determining the equation may be chosen independently. -/
def averageH (ρ μ : Measure (Space d)) (j : Fin d) (t s : ℝ) :=
  ∫ x, dilation μ j t x s ∂ρ

theorem averageH_one (ρ μ : Measure (Space d)) (j : Fin d) (t : ℝ) :
    averageH ρ μ j t 1 = ∫ x, entropyAt (tagLaw μ x 1) t ∂ρ := by
  simp only [averageH,dilation_one]

theorem SmoothRays.average_deriv [IsFiniteMeasure ρ] (hr : SmoothRays μ j t B)
    (hd : 2 ≤ d) (hc : Align.Comparison d) (hB : 0 < B)
    (hs : Standard μ) (ht : 0 < t) (hρ : SecondMoments ρ) (hz : 0 < s) :
    Integrable (fun x => deriv (dilation μ j t x) s) ρ ∧
    HasDerivAt (averageH ρ μ j t) (∫ x, deriv (dilation μ j t x) s ∂ρ) s := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  refine parameter_integral (F := dilation μ j t) (W := fun x => B*(r2 (off j x)/t)) hz
    (hc.dilation_meas E hd hs ht j) (hc.dilation_integrable E hd hs ht hρ j s)
    (((side_integrable hρ j).div_const _).const_mul _) (fun x =>
      mul_nonneg hB.le (div_nonneg (r2_nonneg _) ht.le)) ?_
  intro x z hz'
  rw [← mul_assoc,mul_comm z B]
  exact hr.dilation_deriv ht x hz'

theorem Rays.average_bound [IsFiniteMeasure ρ] (hr : Rays μ j t ε)
    (hg : SmoothRays μ j t B) (hd : 2 ≤ d) (hc : Align.Comparison d)
    (hB : 0 < B) (hs : Standard μ) (ht : 0 < t) (hρ : SecondMoments ρ) (hz : 0 < s) :
    DifferentiableAt ℝ (averageH ρ μ j t) s ∧
      deriv (averageH ρ μ j t) s ≤ ε*s*((∫ x, r2 (off j x) ∂ρ)/t) := by
  obtain ⟨hi,hv⟩ := hg.average_deriv hd hc hB hs ht hρ hz
  refine ⟨hv.differentiableAt,?_⟩
  rw [hv.deriv,← integral_div,← integral_const_mul]
  exact integral_mono hi (((side_integrable hρ j).div_const _).const_mul _)
    (fun x => (hr.dilation_bound ht x hz.le).2)

#print axioms side_value
#print axioms Rays.average_bound

end Shift

end
end Landau.Sharp
