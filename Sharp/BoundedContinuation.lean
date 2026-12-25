module

public import Sharp.Reduction
public import Sharp.Continuation

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {d : ℕ}

/-- The short-time estimate only on bounded standard initial laws. -/
def BoundedShortCap [NeZero d] (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
    ∀ t, 0 < t → scale t ≤ 13/16 →
      ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1

/-- A bounded initial law's actual trajectory satisfies the late scalar
comparison hypotheses. The endpoint identities connect G to the scaled
dissipation of that same trajectory; no sequence of approximating solutions
is part of this condition. -/
def BoundedLateTrajectory [NeZero d] (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
    ∀ t, 0 < t → 13/16 < scale t →
      ∃ (τ : ℝ) (G D : ℝ → ℝ),
        0 < τ ∧ scale τ = 13/16 ∧
        ContinuousOn G (Icc (13/16) (scale t)) ∧
        (∀ r ∈ Ioo (13/16) (scale t), HasDerivAt G (D r) r) ∧
        (∀ r ∈ Ioo (13/16) (scale t), DirectionalInput d r (G r) (D r)) ∧
        (∀ r ∈ Ioo (13/16) (scale t),
          ∃ s, 0 < s ∧ scale s = r ∧
            G r / r = ScaledD (E.pathLaw ρ) s - (d:ℝ)) ∧
        G (13/16) / (13/16) = ScaledD (E.pathLaw ρ) τ - (d:ℝ) ∧
        G (scale t) / scale t = ScaledD (E.pathLaw ρ) t - (d:ℝ)

/-- The short cap and the late differential inequality give the cap for every
bounded standard initial law, at every positive time. -/
theorem bounded_all_times [NeZero d] (hd : 4 ≤ d) (E : Experiment d)
    (hshort : BoundedShortCap E) (hlate : BoundedLateTrajectory E) :
    ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
      ∀ t, 0 < t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  intro ρ hρ hρb t ht
  rcases le_or_gt (scale t) (13/16) with hs | hs
  · exact hshort ρ hρ hρb t ht hs
  obtain ⟨τ,G,D,hτ,hτ',hc,hdiff,hinput,hactual,hstart,hfinish⟩ :=
    hlate ρ hρ hρb t ht hs
  have hx : 0 < scale t := (scale_range ht).1
  have hstartcap : ScaledD (E.pathLaw ρ) τ - (d:ℝ) ≤ 1 := by
    have := hshort ρ hρ hρb τ hτ (by norm_num [hτ'])
    linarith
  have hGstart : G (13/16) ≤ (13/16) * 1 := by
    have hstartcap' : G (13/16) / (13/16) ≤ 1 := by
      rw [hstart]
      exact hstartcap
    have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 13/16)).mp hstartcap'
    nlinarith
  have hGfinish : G (scale t) ≤ (scale t) * 1 :=
    late_barrier hd G D (x := scale t) (w := 1) hs.le (by norm_num) hc hdiff hinput hGstart
  have hscaled : ScaledD (E.pathLaw ρ) t - (d:ℝ) ≤ 1 := by
    have hfinish' : G (scale t) / scale t ≤ 1 := by
      apply (div_le_iff₀ hx).mpr
      nlinarith [hGfinish]
    rw [hfinish] at hfinish'
    exact hfinish'
  linarith

/-- Bounded-start trajectory estimates transfer to every standard initial
law by the covariance-preserving localization theorem. -/
theorem all_standard_times [NeZero d] (hd : 4 ≤ d) (E : Experiment d)
    (hshort : BoundedShortCap E) (hlate : BoundedLateTrajectory E) :
    ∀ ρ : Measure (Space d), Standard ρ →
      ∀ t, 0 < t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  intro ρ hρ t ht
  have hprob := hρ.prob
  have hd' : 2 ≤ d := by omega
  have hv : MomentFlow (E.pathLaw ρ) := (E.velocity_solution hρ hd').1
  exact bounded_transfer hd' (local_weights d) E hv ht (by positivity)
    (fun ξ hξ hξb heq => by
      have h := bounded_all_times hd E hshort hlate ξ hξ hξb t ht
      exact h)

/-- Hence the original best constant is d+1, provided the short estimate and
the genuine bounded-trajectory late input have been proved. -/
theorem best_constant_of_bounded_trajectory [NeZero d] (hd : 4 ≤ d)
    (E : Experiment d) (hshort : BoundedShortCap E)
    (hlate : BoundedLateTrajectory E) :
    Twin.bestConstant d = (d:ℝ)+1 := by
  apply (realization_iff (by omega : 2 ≤ d) (local_weights d) E).2
  intro ρ hρ _ t ht
  exact all_standard_times hd E hshort hlate ρ hρ t ht

#print axioms bounded_all_times
#print axioms all_standard_times
#print axioms best_constant_of_bounded_trajectory
end
end Landau.Sharp

