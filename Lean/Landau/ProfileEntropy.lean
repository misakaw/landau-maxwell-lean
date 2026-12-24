module

public import Landau.PieceLaw

@[expose] public section

/-! The L¹ limits and the finite entropy constant of the weighted
limiting densities of the rescaled diffusions. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


open LocalLimit

namespace Cloud

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

def limitDensity (E : Experiment d) (A : Cloud ι d) (i : ι) :=
  canonicalDensity (pieceLaw E A i)

def entropyConstant (E : Experiment d) (A : Cloud ι d) :=
  ∑ i, ∫ x, entropyIntegrand (limitDensity E A i) x

structure ProfileLimit (E : Experiment d) (A : Cloud ι d) (i : ι) : Prop where
  density : Density (limitDensity E A i)
  law : pieceLaw E A i = densityMeasure (limitDensity E A i)
  integral : (∫ x, limitDensity E A i x) = A.p i
  entropy : Integrable (entropyIntegrand (limitDensity E A i))
  approximants : ∀ᶠ t in 𝓝[>] (0:ℝ),
    Integrable (entropyIntegrand (A.restricted (E.pathLaw A.start) i t))
  strong : Tendsto (fun t => LocalLimit.gap (A.restricted (E.pathLaw A.start) i t)
    (limitDensity E A i)) (𝓝[>] (0:ℝ)) (𝓝 0)
  convergence : Tendsto
    (fun t => ∫ x, entropyIntegrand (A.restricted (E.pathLaw A.start) i t) x)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ x, entropyIntegrand (limitDensity E A i) x))

theorem JointScaling.profile_limit (he : JointScaling E A) (hv : MaxwellRealization E A.start)
    (i : ι) : ProfileLimit E A i := by
  have hS : StaticEstimate d := static_estimate hv.solution.dim
  obtain ⟨f,p,L,M,hf,hp,hL,hu,hl⟩ := strong hv.solution hS hv.initial
    (fun _ hh => he.mixture_law hh.1) i
  have h₀ := entropy_control hf hL
  have hw := he.piece_law hv.solution i hf.toDensity (hu.mono fun _ h => h.1.integrable) hl
  have heq : limitDensity E A i =ᵐ[volume] f := hf.toDensity.canonical_ae hw
  obtain ⟨hg,hg'⟩ := hf.toDensity.canonical_of_eq hw
  have hint : entropyIntegrand (limitDensity E A i) =ᵐ[volume] entropyIntegrand f := by
    filter_upwards [heq] with x hx
    simp only [entropyIntegrand,hx]
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ),
      EntropyControl (A.restricted (E.pathLaw A.start) i t) p L M :=
    hu.mono (fun _ h => entropy_control h.1 h.2)
  refine ⟨hg,hg',?_,(h₀.integrable_entropy hp).congr hint.symm,
    hc.mono (fun _ h => h.integrable_entropy hp),?_,?_⟩
  · rw [limitDensity,← hg.mass_eq,← hg',pieceLaw_mass]
  · refine hl.congr' (Eventually.of_forall fun t => ?_)
    exact integral_congr_ae (heq.mono fun x hx => by simp only [hx])
  · rw [integral_congr_ae hint]
    refine entropy_integral_tendsto_of_localL1
      (f := A.restricted (E.pathLaw A.start) i) hp h₀ hc ?_
    intro R _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hu] with t ht
    exact setIntegral_le_integral (ht.1.integrable.sub hf.integrable).abs
      (ae_of_all _ fun _ => abs_nonneg _)

theorem JointScaling.entropy_limit (he : JointScaling E A) (hv : MaxwellRealization E A.start) :
    Tendsto (fun t => entropyAt (E.pathLaw A.start) t + A.exponent/2 * Real.log t)
      (𝓝[>] (0:ℝ)) (𝓝 (entropyConstant E A)) := by
  have hs : Standard A.start := hv.initial ▸ hv.solution.normal 0 le_rfl
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      Integrable (entropyIntegrand (A.restricted (E.pathLaw A.start) i t)) :=
    eventually_all.mpr fun i => (he.profile_limit hv i).approximants
  have hu := tendsto_finsetSum Finset.univ fun i _ => (he.profile_limit hv i).convergence
  apply hu.congr'
  filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have hS : StaticEstimate d := static_estimate hv.solution.dim
  have hw := (A.entropy_partition ht0 (hv.solution.canonical hS ht0).1
    (slice_mass hv.solution hS ht0) ht).2
  rw [log_jac hs hv.solution.dim ht0,dimension_eq hs hv.solution.dim] at hw
  exact hw

theorem JointScaling.production_limit (he : JointScaling E A)
    (hv : MaxwellRealization E A.start) :
    Tendsto (fun t => t * dissipationAt (E.pathLaw A.start) t)
      (𝓝[>] (0:ℝ)) (𝓝 (A.exponent/2)) :=
  hv.estimates.balance.logarithmic_rate
    (hv.solution.toNormalizedWeak.toWeak.production_antitone
      (static_estimate hv.solution.dim) hv.estimates.normalized) (he.entropy_limit hv)

end Cloud


end
end Landau.Velocity.Atom
