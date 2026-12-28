module
public import Sharp.BoundedContinuation
public import Sharp.FastLate28

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {d : ℕ}

/-- The late input for the same actual bounded path as in
`BoundedLateTrajectory`, with the scalar barrier starting at scale 4/5. -/
def BoundedFastLateTrajectory [NeZero d] (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
    ∀ t, 0 < t → 4/5 < scale t →
      ∃ (τ : ℝ) (G D : ℝ → ℝ),
        0 < τ ∧ scale τ = 4/5 ∧
        ContinuousOn G (Icc (4/5) (scale t)) ∧
        (∀ r ∈ Ioo (4/5) (scale t), HasDerivAt G (D r) r) ∧
        (∀ r ∈ Ioo (4/5) (scale t), DirectionalInput d r (G r) (D r)) ∧
        (∀ r ∈ Ioo (4/5) (scale t),
          ∃ s, 0 < s ∧ scale s = r ∧
            G r / r = ScaledD (E.pathLaw ρ) s - (d:ℝ)) ∧
        G (4/5) / (4/5) = ScaledD (E.pathLaw ρ) τ - (d:ℝ) ∧
        G (scale t) / scale t = ScaledD (E.pathLaw ρ) t - (d:ℝ)

/-- An actual bounded trajectory satisfying the 4/5 source interface is
controlled for all positive times by the sharper scalar barrier. -/
theorem bounded_all_times_fast [NeZero d] (hd : 4 ≤ d) (E : Experiment d)
    (hshort : BoundedShortCap E) (hlate : BoundedFastLateTrajectory E) :
    ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
      ∀ t, 0 < t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  intro ρ hρ hρb t ht
  rcases le_or_gt (scale t) (4/5) with hs | hs
  · exact hshort ρ hρ hρb t ht (by linarith [hs])
  obtain ⟨τ,G,D,hτ,hτ',hc,hdiff,hinput,hactual,hstart,hfinish⟩ :=
    hlate ρ hρ hρb t ht hs
  have hx : 0 < scale t := (scale_range ht).1
  have hstartcap : ScaledD (E.pathLaw ρ) τ - (d:ℝ) ≤ 1 := by
    have := hshort ρ hρ hρb τ hτ (by rw [hτ']; norm_num)
    linarith
  have hGstart : G (4/5) ≤ (4/5)*1 := by
    have hstartcap' : G (4/5) / (4/5) ≤ 1 := by
      rw [hstart]
      exact hstartcap
    have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 4/5)).mp hstartcap'
    nlinarith
  have hGfinish : G (scale t) ≤ (scale t) * 1 :=
    fastLate_barrier hd G D hs.le (by norm_num) hc hdiff hinput hGstart
  have hscaled : ScaledD (E.pathLaw ρ) t - (d:ℝ) ≤ 1 := by
    have hfinish' : G (scale t) / scale t ≤ 1 := by
      apply (div_le_iff₀ hx).mpr
      nlinarith [hGfinish]
    rw [hfinish] at hfinish'
    exact hfinish'
  linarith

/-- Transfer the bounded-path estimate to arbitrary standard initial laws. -/
theorem all_standard_times_fast [NeZero d] (hd : 4 ≤ d) (E : Experiment d)
    (hshort : BoundedShortCap E) (hlate : BoundedFastLateTrajectory E) :
    ∀ ρ : Measure (Space d), Standard ρ →
      ∀ t, 0 < t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  intro ρ hρ t ht
  have hprob := hρ.prob
  have hd' : 2 ≤ d := by omega
  have hv : MomentFlow (E.pathLaw ρ) := (E.velocity_solution hρ hd').1
  exact bounded_transfer hd' (local_weights d) E hv ht (by positivity)
    (fun ξ hξ hξb heq => by
      have h := bounded_all_times_fast hd E hshort hlate ξ hξ hξb t ht
      exact h)

#print axioms bounded_all_times_fast
#print axioms all_standard_times_fast

end
end Landau.Sharp
