module
public import Sharp.ActiveSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


def regularPath (ν : Curve d) (n : ℕ) : Curve d :=
  densityPath (flowDensity ν (regR n) (regS n))

theorem regularPath_flow (hv : MomentFlow ν) (n : ℕ) :
    MomentFlow (regularPath ν n) :=
  (hv.smoothDatum (rescaling_reg n)).toDensitySolution.weakEq.momentFlow
    (hv.smoothed_standard (rescaling_reg n) 0 le_rfl)

theorem regularPath_value (hv : MomentFlow ν) (ht : 0 < t) (n : ℕ) :
    ScaledD (regularPath ν n) t = sliceValue ν n t := by
  have hr := rescaling_reg n
  have ha := ((hv.smoothDatum hr).toDensitySolution.slices t ht.le).canonical_ae
    (show regularPath ν n t = densityMeasure (flowDensity ν (regR n) (regS n) t) from rfl)
  rw [ScaledD,dissipationAt,closedD_congr ha,sliceValue,← (hv.closed_smoothed hr ht.le).2]
  rfl

theorem regularPath_temp (hv : MomentFlow ν) (n : ℕ) (i : Fin d) :
    diagonal (regularPath ν n 0) i = sourceTemperature ν n i := by
  have h := hv.normal 0 le_rfl
  have := h.prob
  have hs := (rescaling_reg n).2.1
  change diagonal (densityMeasure (mix (ν 0) (regR n) (regS n))) i = _
  rw [h.measure_mix _ hs]
  exact h.mixed_temp i (regR n) hs

theorem regularPath_strict (hv : MomentFlow ν) (n : ℕ) (i : Fin d) :
    0 < diagonal (regularPath ν n 0) i ∧ 0 < diffusivity (regularPath ν n 0) i := by
  have h := hv.normal 0 le_rfl
  have h₀ := h.diag_nonneg i
  have h₁ := h.second_bound i
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hv.dim
  have hs := (rescaling_reg n).2.1
  rw [diffusivity,regularPath_temp hv,sourceTemperature]
  refine ⟨by positivity,div_pos (sub_pos.mpr ?_) (order_pos hv.dim)⟩
  have he := (rescaling_reg n).2.2
  have ha := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (regR n))
  nlinarith [congrArg (fun z : ℝ => z*(d:ℝ)) he]

theorem ActiveSlice.core (hv : MomentFlow ν) (ht : 0 < t) (hl : t ≤ uniformTime)
    {n : ℕ} (ha : ActiveSlice ν t n) :
    CoreWindow (regularPath ν n 0) t := by
  by_contra hn
  have h := outside_core (regularPath_flow hv n) ht hl hn
  rw [regularPath_value hv ht] at h
  exact ha.2.1.not_ge h

#print axioms regularPath_flow
#print axioms regularPath_value
#print axioms regularPath_temp
#print axioms regularPath_strict
#print axioms ActiveSlice.core

end
end Landau.Sharp
