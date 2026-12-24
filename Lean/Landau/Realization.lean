module

public import Landau.DrivingNoise
public import Landau.GaussianLimitLaw
public import Landau.Results

@[expose] public section

/-! What it means to realize the physical equation (26) and its
small-time asymptotics on common probability spaces. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d] {μ : Measure (Space d)} {E : Experiment d}

/-- Equation (26), with an independent random start. The same law is the
unique weak measure solution, so the entropy estimates apply directly. -/
structure MaxwellRealization (E : Experiment d) (μ : Measure (Space d)) : Prop where
  law : (E.P.prod μ).map Prod.snd = μ
  independent : IndepFun (fun p : World d => fun a t => E.drivers a t p) Prod.snd (E.P.prod μ)
  drivers : StandardDrivers (E.P.prod μ) E.informationWithStart E.drivers
  start_visible : Measurable[E.informationWithStart 0] (Prod.snd : World d → Space d)
  adapted : Adapted E.informationWithStart (E.velocity μ)
  equation : ItoSolution (E.P.prod μ) (fun x => (-2:ℝ) • x) (physicalK μ)
    E.drivers (E.velocity μ) Prod.snd
  solution : MomentFlow (E.pathLaw μ)
  initial : E.pathLaw μ 0 = μ
  unique : ∀ ν, Weak ν → ν 0 = μ → EqOn (E.pathLaw μ) ν (Ici 0)
  estimates : MeasureEstimates (E.pathLaw μ)

theorem Experiment.realizes (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) (hs : Standard μ)
    (hd : 2 ≤ d) : MaxwellRealization E μ := by
  let _ := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  have hw := hv.toNormalizedWeak.toWeak
  exact ⟨E.prob_start μ,E.driver_independence μ,E.enlarge_drivers μ hb,E.initial_visible 0,
    E.velocity_adapted μ,E.velocity_ito hc hs.toSecondMoments,hv,he,
    fun _ k hf => hs.unique hw k he hf,hw.measure_estimates (he.symm ▸ hs.normalized)⟩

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


open ProbabilityTheory

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

/-- In a principal frame. The h-dependent equations and *both* limiting
equations are driven by the very same Brownian motions. -/
structure Scaling (E : Experiment d) (A : Cloud ι d) : Prop where
  physical : MaxwellRealization E A.start
  drivers : StandardDrivers E.P E.information E.brown
  adapted : ∀ i h, Adapted E.information (E.path (localModel A.start (A.z i) h))
  equation : ∀ i h, 0 ≤ h → ItoSolution E.P (scaledDrift A.start (A.z i) h)
    (localK A.start (A.z i) h) E.brown (E.path (localModel A.start (A.z i) h)) (fun _ => 0)
  conditional : ∀ h t, 0 < h → 0 ≤ t → ∀ i,
    ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map
        (fun p => toAtom A.start (A.z i) h (E.velocity A.start (h*t) p)) =
      ENNReal.ofReal (A.p i) • E.P.map (E.path (localModel A.start (A.z i) h) t)
  endpoint : ∀ h, 0 < h → ∀ i,
    ((E.P.prod A.start).restrict {p : World d | p.2 = A.z i}).map
        (fun p => toAtom A.start (A.z i) h (E.velocity A.start h p)) =
      ENNReal.ofReal (A.p i) • localLaw A.start (A.z i) h
  limit : ∀ i, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
    Small E.P (fun w => E.path (localModel A.start (A.z i) h) t w -
      E.path (localModel A.start (A.z i) 0) t w) ε
  regular : ¬ Collinear ℝ (Set.range A.z) → ∀ i,
    ItoSolution E.P (fun _ => 0) (frozenK A.start (A.z i)) E.brown
      (E.path (localModel A.start (A.z i) 0)) (fun _ => 0) ∧
    FrozenGaussian A.start (A.z i)
  line : Collinear ℝ (Set.range A.z) →
    ∃ k : Fin d, diffusivity A.start k = 0 ∧ ∀ i,
      ItoSolution E.P (lineDrift k (A.z i k)) (lineK k (A.z i k)) E.brown
        (E.path (localModel A.start (A.z i) 0)) (fun _ => 0)
  asymptotics : AtomicLimits (E.pathLaw A.start) A

theorem Cloud.scaling (hc : E.ContinuousPaths)
    (hb : StandardDrivers E.P E.information E.brown) (hs : Standard A.start)
    (hd : 2 ≤ d) : Scaling E A := by
  have hv := Experiment.realizes hc hb hs hd
  refine ⟨hv,hb,fun _ _ => E.path_adapted _,fun _ _ _ => local_ito hc _ _ _,
    fun _ _ hh ht => conditional_scaling E hs hd hh ht,
    fun _ hh => conditional_law E hs hd hh,fun i _ he => local_limit E _ _ he,?_,?_,
    hv.solution.toNormalizedWeak.toWeak.atomic (static_estimate hd) hs.normalized hv.initial⟩
  · intro hl i
    refine ⟨?_,frozen_gaussian hc hs hd hl i⟩
    have hp : ∀ j, diffusivity A.start j ≠ 0 :=
      fun j hj => hl ((singular_iff hs hd).mp ⟨j,hj⟩)
    rw [← frozen_drift hp (A.z i),← frozen_noise hp (A.z i)]
    exact local_ito hc _ _ _
  · intro hl
    obtain ⟨k,hk⟩ := (singular_iff hs hd).mpr hl
    refine ⟨k,hk,fun i => ?_⟩
    have hz := compatible hs hd i
    rw [← line_drift hk hz,← line_noise hs hd hk hz]
    exact local_ito hc _ _ _


end
end Landau.Velocity.Atom
