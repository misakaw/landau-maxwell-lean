module
public import Sharp.BlurAxis28
public import Sharp.CenterMoments28
public import Sharp.ShiftVelocity28
public import Sharp.ClockCentered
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


open LinearMoments

theorem trace (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (hz : ν 0 = Measure.dirac z) (ht : 0 ≤ t) :
    Mean (ν t) (clockGram μ z t t) r2 := by
  let E : ℝ → ℝ := fun s => ∫ x, r2 x ∂ν s
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn E (Ici (0:ℝ)) :=
    moment_continuous HighMoments.r2_polynomialMoment hl hl.dim hM
  have hode : ∀ s, 0 < s → HasDerivAt E (2*((d:ℝ)-E s)) s := by
    intro s hs'
    have hd := moment_deriv HighMoments.r2_polynomialMoment hl hl.dim hM
      (rhs_r2_continuous hl hl.dim hM (prescribed_cont μ)) hs'
    have htrace := (hs.prescribed_allowed hl.dim hs'.le).trace
    have hdiag : E s = ∑ k, diagonal (ν s) k := (hl.second s hs'.le).total.value
    rw [rhs_r2 hl hl.dim hs'.le,htrace,← hdiag] at hd
    apply HasDerivAt.congr_deriv hd
    dsimp [E]
    ring
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  have hinit : E 0 = r2 z := by simp [E,hz]
  have hr : clockRate t t = 2*t := by rw [clockRate,Real.mul_self_sqrt ht]; ring
  refine ⟨(hl.second t ht).total.integrable,?_⟩
  change E t = _
  simp only [hsol,hinit,clockGram_self hl.dim hs ht,hr,neg_mul]

theorem first (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (hz : ν 0 = Measure.dirac z) (ht : 0 ≤ t) (i : Fin d) :
    Mean (ν t) (Real.exp (-2*t)*z i) (fun x => x i) := by
  have := hl.prob t ht
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn (fun u => firstMoment (ν u) i) (Ici (0:ℝ)) :=
    moment_continuous (Conservation.coordinateMoment_spec i) hl hl.dim hM
  have hode : ∀ s, 0 < s → HasDerivAt (fun u => firstMoment (ν u) i)
      (2 * (0 - firstMoment (ν s) i)) s := by
    intro s hs'
    have hd := moment_deriv (Conservation.coordinateMoment_spec i) hl hl.dim hM
      (rhs_coordinate_continuous hl hl.dim hM i) hs'
    rw [rhs_coordinate hl hl.dim i hs'.le] at hd
    simpa [Conservation.coordinateMoment,firstMoment,pairing] using hd
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  have hinit : firstMoment (ν 0) i = z i := by simp [firstMoment,hz]
  refine ((hl.second t ht).mean_coord i).change_value ?_
  simp only [hsol,hinit,sub_zero,zero_add]

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}

theorem point_law (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (z : Space d) (ht : 0 < t) :
    MeasurePreserving (fun w => clockPosition E μ t (w,z)) E.P (tagLaw μ z 1 t) := by
  rw [Shift.kernel_zero hd hs ht]
  have h := Shift.clockRay_preserving E hd hs ht z 0 0
  unfold Shift.clockRay at h
  simpa only [zero_smul,add_zero] using h

theorem point_gram (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (z : Space d) (ht : 0 < t) :
    Mean E.P (clockGram μ z t t) (fun w => r2 (clockPosition E μ t (w,z))) :=
  (trace hs (CommonLinear.prescribed_law hd hs (dirac_second z) zero_lt_one)
    (System.curve_zero _ _) ht.le).preserving (point_law E hd hs z ht)

theorem point_mean (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (z : Space d) (ht : 0 < t) (i : Fin d) :
    Mean E.P (Real.exp (-2*t)*z i) (fun w => clockPosition E μ t (w,z) i) :=
  (first hs (CommonLinear.prescribed_law hd hs (dirac_second z) zero_lt_one)
    (System.curve_zero _ _) ht.le i).preserving (point_law E hd hs z ht)

#print axioms point_gram
#print axioms point_mean

end Blur

end
end Landau.Sharp
