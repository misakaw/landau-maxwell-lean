module
public import Sharp.ShiftSignal28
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


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

theorem weight_int (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hq : 0 < q)
    (hY : Measurable Y) : Integrable (fun w => weightK q (Y w)) ρ := by
  have hi := (integrable_const (μ := ρ) ((Real.sqrt (Real.pi * (2*q^2)))⁻¹ ^ d))
  refine hi.mono' (weight_meas q hY).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (weight_pos _ hq)]
  exact gauss_bound _ (by positivity)

theorem observe_pos (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hq : 0 < q)
    (hY : Measurable Y) (V : Ω → Space d) :
    0 < (observe ρ q Y V .density).val := by
  change 0 < ∫ w, weightK q (Y w) ∂ρ
  rw [integral_pos_iff_support_of_nonneg (fun w => (weight_pos (Y w) hq).le)
    (weight_int ρ hq hY)]
  have he : Function.support (fun w => weightK q (Y w)) = Set.univ :=
    eq_univ_of_forall fun w => (weight_pos _ hq).ne'
  rw [he,measure_univ]
  exact zero_lt_one

/-- No pointwise lower bound on the observed density enters the estimate. -/
theorem response_under (hq : 0 < q) (hY : Measurable Y) (hV : Measurable V)
    (hI : Integrable (fun w => sixthK q (Y w) (V w)) ρ) (i : Fin d) :
    Jet.Under (response ρ q Y V i) (1536 * (∫ w, sixthK q (Y w) (V w) ∂ρ)) := by
  obtain ⟨R,hR⟩ := radius_exists (observe_pos ρ hq hY V)
    (g := fun w => weightK q (Y w)) (l := fun w => size (Y w) (V w))
    (fun w => (weight_pos _ hq).le) (fun w => size_ge _ _)
    ⟨weight_int ρ hq hY,rfl⟩ hI
  have hp := hR.denom (density_meas q hY hV) (fun _ => rfl)
    (fun w => (density_minor _ _ hq).1) (fun w => (density_minor _ _ hq).2)
  have hu := hR.capped (Signal.meas (.speed i) q hY hV) (fun w => speed_minor _ _ hq i)
  have hv := hR.capped (Signal.meas (.score i) q hY hV) (fun w => score_minor _ _ hq i)
  have he : (∫ w, sixthK q (Y w) (V w) ∂ρ) =
      (observe ρ q Y V .density).val * R ^ 6 := hR.sixth.value
  rw [he]
  exact pair_under hp hu hv

omit [IsProbabilityMeasure ρ] in
theorem observe_regular (hq : 0 < q) (hY : Measurable Y) (hV : Measurable V) (k : Signal d)
    (hl : Jet.Local ρ (fun t w => k.read q (move (Y w) (V w) t) (V w))) :
    Jet.Regular (fun t => observe ρ q (fun w => move (Y w) (V w) t) V k) :=
  Jet.regular_mean hl (fun t => k.meas q (by unfold move; fun_prop) hV)
    (fun w => k.regular hq _ _)

theorem response_regular (hq : 0 < q) (hY : Measurable Y) (hV : Measurable V)
    (hl : ∀ k : Signal d, Jet.Local ρ (fun t w => k.read q (move (Y w) (V w) t) (V w)))
    (i : Fin d) :
    Jet.Regular (fun t => response ρ q (fun w => move (Y w) (V w) t) V i) :=
  (observe_regular hq hY hV (.speed i) (hl _)).pair
    (observe_regular hq hY hV (.score i) (hl _))
    (observe_regular hq hY hV .density (hl _))
    (fun t => observe_pos ρ hq (by unfold move; fun_prop) V)

#print axioms response_under
#print axioms response_regular

end Shift

end
end Landau.Sharp
