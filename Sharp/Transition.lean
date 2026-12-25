module
public import Sharp.RampEarly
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


/-- At least one direction must exceed both thresholds at once. -/
def Transition (μ : Measure (Space d)) (t : ℝ) : Prop :=
  Frontier μ t ∧ ∃ i, max ((d:ℝ)-width d*order d) ((d:ℝ)*Real.exp (-2*t)) < diagonal μ i

theorem transition_needed (hv : MomentFlow ν) (hw : Frontier (ν 0) t)
    (hh : (d:ℝ)+1 < ScaledD ν t) : Transition (ν 0) t := by
  refine ⟨hw,?_⟩
  by_contra! h
  rcases le_total ((d:ℝ)-width d*order d) ((d:ℝ)*Real.exp (-2*t)) with h₁|h₁
  · simp only [max_eq_right h₁] at h
    exact hh.not_ge (ramp_temperature hv hw.1.1 h)
  simp only [max_eq_left h₁] at h
  exact hh.not_ge (temperature_cap hv hw.1.1 h)

theorem transition_failure [NeZero d] (E : Experiment d) (hd : 2 ≤ d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
    ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
      ∃ τ : ℝ, Transition μ τ ∧ (d:ℝ)+1 < ScaledD (E.pathLaw μ) τ := by
  rw [frontier_failure E hd]
  constructor
  · rintro ⟨μ,hs,ha,hi,τ,hw,hh⟩
    have := hs.prob
    obtain ⟨hv,he⟩ := E.velocity_solution hs hd
    have h := transition_needed hv (he.symm ▸ hw) hh
    rw [he] at h
    exact ⟨μ,hs,ha,hi,τ,h,hh⟩
  rintro ⟨μ,hs,ha,hi,τ,hw,hh⟩
  exact ⟨μ,hs,ha,hi,τ,hw.1,hh⟩

def TransitionTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, Transition μ τ → WalkBound μ τ ((d:ℝ)+1)

/-- A reduction of the same real supremum. Both directions include
the original class of data, with no uniform lower covariance bound. -/
theorem transition_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ TransitionTests d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  constructor
  · exact fun h μ hs ha hi τ hτ => (frontier_iff hd).mp h μ hs ha hi τ hτ.1
  intro h
  by_contra hn
  obtain ⟨μ,hs,ha,hi,τ,hτ,hh⟩ := (transition_failure E hd).mp hn
  exact hh.not_ge ((walk_iff E hd hs hτ.1.1.1 _).mpr (h μ hs ha hi τ hτ))

#print axioms transition_needed
#print axioms transition_failure
#print axioms transition_iff

end
end Landau.Sharp
