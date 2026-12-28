module
public import Sharp.BlurCorrect28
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


/-- Differentiate the centered covariance against a frozen square-integrable
observable. No pointwise time derivative of a stochastic path is needed. -/
theorem Interpolation.center_limit (ht : 0 < t) (i : Fin d) {W : World d → ℝ}
    (hw : MemLp W 2 (E.P.prod μ)) {F : ℝ → ℝ} {c : ℝ} (hF : HasDerivAt F c t)
    (hh : ∀ s, 0 < s → Mean (E.P.prod μ) (F s)
      (fun p => centered E ρ a s p i * W p)) :
    Mean (E.P.prod μ) c (fun p => clockCenteredV V t p i * W p) := by
  let m := ∫ p, p.2 i * W p ∂E.P.prod μ
  have hz : Mean (E.P.prod μ) m (fun p => p.2 i * W p) :=
    ⟨(clock_label_mem E H.input i).integrable_mul hw,rfl⟩
  have hraw (s : ℝ) (hs : 0 < s) : Mean (E.P.prod μ) (F s + Real.exp (-2*s)*m)
      (fun p => W p * position E ρ a s p i) := by
    refine ((hh s hs).add (hz.scale (Real.exp (-2*s)))).congr ?_
    intro p
    simp only [centered,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hd : HasDerivAt (fun s => F s + Real.exp (-2*s)*m) (c-2*Real.exp (-2*t)*m) t := by
    apply (hF.add ((((hasDerivAt_id' t).const_mul (-2)).exp).mul_const m)).congr_deriv
    ring
  have he := clock_event ht zero_lt_one
  have hl := scalar_pair_limit (w := fun h p => quotient E ρ a t h p i) hw
    (hv.1 i) (he.mono fun _ h => H.quot_mem E ht h.2.1 i) (hv.2 i)
  have hval : Mean (E.P.prod μ) (c-2*Real.exp (-2*t)*m)
      (fun p => W p*V p i) := by
    refine ⟨hw.integrable_mul (hv.1 i),tendsto_nhds_unique hl (hd.tendsto_slope_zero.congr' ?_)⟩
    filter_upwards [he] with h h'
    rw [smul_eq_mul,← (((hraw (t+h) h'.2.1).sub (hraw t ht)).scale h⁻¹).value]
    apply integral_congr_ae
    filter_upwards with p
    simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring
  refine ((hval.add (hz.scale (2*Real.exp (-2*t)))).change_value (by ring)).congr ?_
  intro p
  unfold clockCenteredV
  ring

#print axioms Interpolation.center_limit

end Blur

end
end Landau.Sharp
