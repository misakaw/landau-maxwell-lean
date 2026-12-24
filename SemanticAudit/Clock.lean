module

public import SemanticAudit.Compact

@[expose] public section

/-! Mass, clock and path continuity in Section 8, with the stochastic input stated separately. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- The time factor multiplying t in §8, for a process whose two-particle
generator is (d-1)K/2. -/
def speed (d : ℕ) (m : ℝ) : ℝ := 2*m / ((d:ℝ)-1)

theorem speed_pos (hd : 2 ≤ d) (hm : 0 < m) : 0 < speed d m :=
  div_pos (by positivity) (Velocity.order_pos hd)

theorem clock_coefficient (hd : 2 ≤ d) (m : ℝ) :
    m * speed d m * (((d : ℝ)-1)/2) = m^2 := by
  have hq : 0 < (d:ℝ)-1 := Velocity.order_pos hd
  unfold speed
  field_simp

theorem clock_change (hd : 2 ≤ d) (hm : 0 < m) {F G : ℝ → ℝ}
    (he : Velocity.TimeEquation F (fun u => (((d:ℝ)-1)/2) * G u)) :
    Velocity.TimeEquation (fun t => m * F (speed d m * t))
      (fun t => m^2 * G (speed d m * t)) := by
  intro η hη
  have hk := speed_pos hd hm
  have hi := (he.dilate hk η hη).scale (m / speed d m)
  rw [mul_zero] at hi
  apply hi.congr
  intro t
  unfold Velocity.weakIntegrand
  have hs := clock_coefficient hd m
  field_simp
  grind

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ → Ω → V d}

/-- Almost sure continuity of the path suffices for the C_c time trace. -/
theorem law_pairing_cont (hx : ∀ t : ℝ, 0 ≤ t → AEMeasurable (X t) P)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun t => X t w) (Ici 0))
    (φ : V d → ℝ) (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => Velocity.pairing (P.map (X t)) φ) (Ici 0) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ
  have hi : ContinuousOn (fun t => ∫ w, φ (X t w) ∂P) (Ici 0) := by
    intro t ht
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hφ.measurable.comp_aemeasurable (hx u hu)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => hC _
    · filter_upwards [hc] with w hw
      exact (hφ.continuousAt.tendsto.comp (hw t ht))
  refine hi.congr ?_
  intro t ht
  exact integral_map (hx t ht) hφ.aestronglyMeasurable

end
end Article
