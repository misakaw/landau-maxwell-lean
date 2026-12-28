module
public import Sharp.PeakDominate28
public import Sharp.WorkProduction28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d}

/-- Use a single tangent computed for a genuine normalized flow and
restrict it to the visible labels by domination. -/
theorem tangent (hd : 2 ≤ d) (E : Experiment d) (hx : Valid x) (ht : 0 < t) :
    ∃ V, LawTangent (E.P.prod (origin x)) (lawAt x) t
      (clockPosition E (augmented x) t) V := by
  let _ := (aug_standard hx).prob
  obtain ⟨hv,he⟩ := E.velocity_solution (aug_standard hx) hd
  obtain ⟨V,h⟩ := clock_derivative_exists E hv he ht
  have hc : ENNReal.ofReal 4 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hP := org_le E hx
  refine ⟨V,aug_clock hd E hx ht,fun i => (h.1 i).of_measure_le_smul hc hP,
    clockQuot E (augmented x) t,?_,?_⟩
  · filter_upwards [clock_event ht zero_lt_one] with r hr
    rw [clock_travel E (augmented x) t hr.1]
    exact aug_clock hd E hx hr.2.1
  intro i
  have hu := (h.2 i).const_mul (ENNReal.ofReal 4).toReal
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    ?_ hu
  filter_upwards [clock_event ht zero_lt_one] with r hr
  have hi := ((clockQuot_mem E hv he ht hr.2.1 i).sub (h.1 i)).integrable_sq
  have hh := integral_mono_measure hP (ae_of_all _ fun _ => sq_nonneg _) (hi.smul_measure hc)
  rw [integral_smul_measure,smul_eq_mul] at hh
  exact hh

theorem from_heat (hd : 2 ≤ d) (hx : Valid x) (ht : 0 < t)
    {M : ℝ → Fin d → ℝ} {R : Curve d} {β : ℝ → ℝ} (h : Work.Heat M R (lawAt x) β) :
    HasDerivAt (entropyAt (lawAt x))
      (-production (Work.field R β t) (prescribed (reference x) t) (order d)) t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  let _ := origin_prob hx
  obtain ⟨V,hV⟩ := tangent hd E hx ht
  exact h.production_derivative (linear hd hx) (prescribed_cont _) ht hV

#print axioms from_heat

end Peak

end
end Landau.Sharp
