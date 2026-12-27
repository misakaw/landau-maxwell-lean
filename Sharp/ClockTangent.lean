module
public import Sharp.ClockVector
public import Sharp.ClockQuotient
public import Sharp.TangentIdentity
public import Landau.BrownianRealization
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable [NeZero d]

theorem clock_travel (E : Experiment d) (μ : Measure (Space d))
    (t : ℝ) (hh : h ≠ 0) :
    travel (clockPosition E μ t) (clockQuot E μ t h) h =
      clockPosition E μ (t+h) := by
  funext p i
  simp only [travel,clockQuot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← mul_assoc,
    mul_inv_cancel₀ hh,one_mul,add_sub_cancel]

/-- Strong differentiability of one common realization of *all* terminal
laws at each positive time. There is no assumption on the lower end of
the spectrum of the initial covariance or diffusion. -/
theorem clock_tangent (E : Experiment d) (hv : MomentFlow ν)
    (he : ν 0 = μ) (ht : 0 < t) :
    ∃ V : World d → Space d,
      LawTangent (E.P.prod μ) ν t (clockPosition E μ t) V ∧
      (∀ i, Tendsto (fun h => ∫ p, (clockQuot E μ t h p i - V p i)^2 ∂E.P.prod μ)
        (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧ speedSq (E.P.prod μ) V = clockSpeedSq μ t := by
  have hh := clock_event ht zero_lt_one
  obtain ⟨V,hv',hl,hs⟩ := clock_vector_limit (W := clockQuot E μ t)
    (hh.mono fun _ h => clockQuot_mem E hv he ht h.2.1) (clockQuot_limit E hv he ht)
  refine ⟨V,⟨clock_law E hv he ht,hv',clockQuot E μ t,?_,hl⟩,hl,hs⟩
  filter_upwards [hh] with h h'
  rw [clock_travel E μ t h'.1]
  exact clock_law E hv he h'.2.1

/-- An unconditional realization of the entropy production as the pairing
of spatial scores and the explicit time coupling at a positive time. -/
theorem clock_entropy (E : Experiment d) (hv : MomentFlow ν) (ht : 0 < t) :
    ∃ (V : World d → Space d) (U : Channel d → World d → ℝ),
      LawTangent (E.P.prod (ν 0)) ν t (clockPosition E (ν 0) t) V ∧
      speedSq (E.P.prod (ν 0)) V = clockSpeedSq (ν 0) t ∧
      WeakScores (E.P.prod (ν 0)) (clockPosition E (ν 0) t) U ∧
      scoreCost (E.P.prod (ν 0)) (prescribed (ν 0) t) 1 U = dissipationAt ν t + d ∧
      dissipationAt ν t = tangentPair (E.P.prod (ν 0)) U V := by
  have := (hv.normal 0 le_rfl).prob
  obtain ⟨V,hm,_,hs⟩ := clock_tangent E hv rfl ht
  obtain ⟨U,hu,hc,hi⟩ := tangent_realization hv ht hm
  exact ⟨V,U,hm,hs,hu,hc,hi⟩

theorem clock_all_times (hv : MomentFlow ν) :
    ∃ E : Experiment d, E.ContinuousPaths ∧ StandardDrivers E.P E.information E.brown ∧
      MaxwellRealization E (ν 0) ∧ ∀ t, 0 < t →
        ∃ V : World d → Space d, LawTangent (E.P.prod (ν 0)) ν t (clockPosition E (ν 0) t) V ∧
          speedSq (E.P.prod (ν 0)) V = clockSpeedSq (ν 0) t := by
  obtain ⟨E,hc,hb,hp⟩ := universal_realization hv.dim
  refine ⟨E,hc,hb,hp _ (hv.normal 0 le_rfl),fun t ht => ?_⟩
  obtain ⟨V,hm,_,hs⟩ := clock_tangent E hv rfl ht
  exact ⟨V,hm,hs⟩

#print axioms clock_tangent
#print axioms clock_entropy
#print axioms clock_all_times

end
end Landau.Sharp
