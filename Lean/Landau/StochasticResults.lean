module

public import Landau.BrownianRealization
public import Landau.DiffusionFrame
public import Landau.StepIsometry

@[expose] public section

/-!
# The processes in §§12–13

The finite Itô isometry, existence of a common continuous experiment
and independence of all the Brownian motions have separate proofs.
The results here take only the dimension and the initial law as input.
-/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


theorem StandardDrivers.isometry {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ m} {B : Axis d → ℝ → Ω → ℝ} (h : StandardDrivers P F B) :
    StepIsometry P F B := partition_isometry h

theorem Experiment.isometry [NeZero d] (E : Experiment d) : Atom.HasIsometry E :=
  fun _ _ h => h.isometry

namespace Motion

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (Space d)} {z : Space d} [NeZero d] (X Y : Motion P μ z)

/-- Deterministic equal start and equal noise give indistinguishable paths. -/
theorem pathwise_unique (he : X.noise = Y.noise) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → X.path t w = Y.path t w :=
  X.unique Y X.standard.isometry Y.standard.isometry he

theorem joint_eq :
    P.map (joint X.path X.noise) = P.map (joint Y.path Y.noise) :=
  X.joint_law Y X.standard.isometry Y.standard.isometry

end Motion

end
end Landau.Velocity.Walk

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


/-- Equations (26) and (27) and the limits in a principal frame. -/
theorem Cloud.in_principal_axes {A : Cloud ι d}
    (hs : Standard A.start) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ E : Experiment d, E.ContinuousPaths ∧ DiffusionLimit E A := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨E,hc,hb,_⟩ := universal_realization hd
  exact ⟨E,hc,Cloud.diffusion_limit hc hb E.isometry hs hd⟩

/-- §§11–13 for a cloud in arbitrary coordinates. The weak solution is
unique at every nonnegative time. A rotation, the full collection of
Brownian motions, the coupled diffusions, and the constant in the
entropy asymptotic are all obtained as conclusions. -/
theorem Cloud.stochastic_limits {A : Cloud ι d} (hs : Normalized A.start) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ (ν : Curve d) (P : Similarity d) (E : Experiment d),
      Weak ν ∧ ν 0 = A.start ∧ (∀ ξ, Weak ξ → ξ 0 = A.start → EqOn ν ξ (Ici 0)) ∧
      MeasureEstimates ν ∧ E.ContinuousPaths ∧ DiffusionFrame E A ν P ∧ AtomicLimits ν A := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨ν,hv,h₀,hu,hest⟩ := hs.solve hd
  obtain ⟨P,hoff,hp,hs'⟩ := hs.axes
  rw [← A.start_moved P] at hs'
  obtain ⟨E,hc,hr⟩ := Cloud.in_principal_axes hs' hd
  have hm := Cloud.in_frame hv h₀ hs hoff hp hs' hr
  exact ⟨ν,P,E,hv,h₀,hu,hest,hc,hm,hm.limits⟩


end
end Landau.Velocity.Atom
