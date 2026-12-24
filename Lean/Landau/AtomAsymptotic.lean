module

public import Landau.AtomSolution
public import Landau.AtomGeometry

@[expose] public section

/-! The finite constant in the small-time entropy expansion is the
sum of the entropies of the limiting pieces, which include the weights. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

open LocalLimit
namespace Cloud
variable {ν : Curve d} {A : Cloud ι d}

theorem entropy_limit [NeZero d] (hv : MomentFlow ν) (hS : StaticEstimate d)
    (he : ν 0 = A.start) (i : ι) :
    ∃ f : Space d → ℝ, Density f ∧ Integrable (entropyIntegrand f) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (entropyIntegrand (A.restricted ν i t))) ∧
      Tendsto (fun t => ∫ x, entropyIntegrand (A.restricted ν i t) x)
        (𝓝[>] (0:ℝ)) (𝓝 (∫ x, entropyIntegrand f x)) := by
  obtain ⟨f,p,L,M,hf,hp,hL,hu,hl⟩ := strong hv hS he (fun _ => representation hv he) i
  have h₀ := entropy_control hf hL
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), EntropyControl (A.restricted ν i t) p L M :=
    hu.mono (fun _ ht => entropy_control ht.1 ht.2)
  refine ⟨f,hf.toDensity,h₀.integrable_entropy hp,hc.mono (fun _ ht => ht.integrable_entropy hp),?_⟩
  refine entropy_integral_tendsto_of_localL1 (f := A.restricted ν i) hp h₀ hc ?_
  intro R _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [hu] with t ht
  exact setIntegral_le_integral (ht.1.integrable.sub hf.integrable).abs
    (ae_of_all _ fun _ => abs_nonneg _)

theorem entropy_expansion (hv : MomentFlow ν) (hS : StaticEstimate d) (he : ν 0 = A.start) :
    ∃ C, Tendsto (fun t => (∫ x, entropyIntegrand (slice ν t) x) + A.exponent/2 * Real.log t)
      (𝓝[>] (0:ℝ)) (𝓝 C) := by
  have : NeZero d := ⟨by have := hv.dim; omega⟩
  have hs : Standard A.start := he ▸ hv.normal 0 le_rfl
  choose f _ _ hi hl using entropy_limit hv hS he
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, Integrable (entropyIntegrand (A.piece i t (slice ν t))) :=
    eventually_all.mpr hi
  refine ⟨∑ i, ∫ x, entropyIntegrand (f i) x,?_⟩
  have hu := tendsto_finsetSum Finset.univ (fun i _ => hl i)
  apply hu.congr'
  filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have h := (A.entropy_partition ht0 (hv.canonical hS ht0).1 (slice_mass hv hS ht0) ht).2
  rw [log_jac hs hv.dim ht0,dimension_eq hs hv.dim] at h
  exact h

end Cloud

end
end Landau.Velocity.Atom
