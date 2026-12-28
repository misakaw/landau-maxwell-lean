module
public import Sharp.PeakWeak28
public import Sharp.PeakBV28
public import Sharp.MovingStrong28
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


variable [NeZero d] {x : Point m d} {B : ℕ → Cloud (Fin m) d}

omit [NeZero d] in
theorem cloud_energy (hs : Standard μ) :
    Integrable weight μ ∧ (∫ v, weight v ∂μ) ≤ 1+(d:ℝ) := by
  let _ := hs.prob
  refine ⟨integrable_weight hs.toSecondMoments,le_of_eq ?_⟩
  simp only [weight,integral_add (integrable_const _) hs.total.integrable,hs.total.value,
    integral_const,probReal_univ,one_smul]

/-- Entropy convergence holds at every fixed positive time, even if
a vanishing amount of mass carries away a positive fraction of the energy. -/
theorem strong_limit (hd : 2 ≤ d) (E : Experiment d)
    (hs : ∀ n, Standard (B n).start) (hu : Tendsto (fun n => code (B n)) atTop (𝓝 x))
    (ht : 0 < t) :
    Density (canonicalDensity (lawAt x t)) ∧
      lawAt x t = densityMeasure (canonicalDensity (lawAt x t)) ∧
      Integrable (entropyIntegrand (canonicalDensity (lawAt x t))) ∧
      Tendsto (fun n => entropyAt (E.pathLaw (B n).start) t) atTop (𝓝 (entropyAt (lawAt x) t)) := by
  have hv := fun n => code_valid (hs n)
  let _ := lawAt_prob (valid_limit hu hv) t
  obtain ⟨C,hC⟩ := cloud_bv hd E ht
  choose F hF using fun n => hC (B n) (hs n)
  refine Moving.strong_H (ρ := fun n => E.pathLaw (B n).start t) (F := F)
    (C := C) (M := 1+(d:ℝ)) hd ?_ (Eventually.of_forall hF) ?_
  · intro φ hφ hc
    refine (weak_limit hu hv ht φ hφ hc).congr' ?_
    exact Eventually.of_forall fun n => congrArg (fun μ => pairing μ φ)
      (lawAt_code hd E (hs n) ht)
  · exact Eventually.of_forall fun n => cloud_energy ((E.velocity_solution (hs n) hd).1.normal t ht.le)

theorem entropy_limit (hd : 2 ≤ d) (E : Experiment d)
    (hs : ∀ n, Standard (B n).start) (hu : Tendsto (fun n => code (B n)) atTop (𝓝 x)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n => entropyAt (E.pathLaw (B n).start) t) atTop
      (𝓝 (entropyAt (lawAt x) t)) := fun _ ht => (strong_limit hd E hs hu ht).2.2.2

#print axioms strong_limit

end Peak

end
end Landau.Sharp
