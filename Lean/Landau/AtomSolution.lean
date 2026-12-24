module

public import Landau.AtomEntropy
public import Landau.WellPosed
public import Landau.MonotoneDensity

@[expose] public section

/-! Every weak solution from a diagonal atomic law has the same rescaled
mixture representation. There is no transition-kernel or coupling hypothesis. -/
namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

variable {ν : Curve d} {A : Cloud ι d}

theorem Cloud.representation [NeZero d] (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hh : h ∈ Ioc (0:ℝ) 1) : ν h = A.combined h := by
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  have hu := Walk.solution hs hv.dim hh.1
  exact (hv.unique hu (he.trans (Walk.evolution_zero _).symm) hh.1.le).trans
    (Cloud.evolution_eq hs hv.dim hh)

theorem production_antitone (hv : MomentFlow ν) (hS : StaticEstimate d) :
    AntitoneOn (fun t => (closedD (slice ν t)).toReal) (Ioi 0) := by
  intro s hs t _ hst
  apply ENNReal.toReal_mono (hv.regular hS hs).2.2.2
  refine (hv.canonical_exponential hS hs hst).trans ?_
  apply mul_le_of_le_one_left' 
  rw [ENNReal.ofReal_le_one,Real.exp_le_one_iff]
  linarith

theorem recover_production (hv : MomentFlow ν) (hS : StaticEstimate d)
    (hi : Dynamics.IntegratedLoss (fun t => ∫ x, entropyIntegrand (slice ν t) x)
      (fun t => (closedD (slice ν t)).toReal))
    {k C : ℝ} (hl : Tendsto (fun t => (∫ x, entropyIntegrand (slice ν t) x) + k * Real.log t)
      (𝓝[>] (0:ℝ)) (𝓝 C)) :
    Tendsto (fun t => t * (closedD (slice ν t)).toReal) (𝓝[>] (0:ℝ)) (𝓝 k) :=
  hi.logarithmic_rate (production_antitone hv hS) hl

end
end Landau.Velocity.Atom
