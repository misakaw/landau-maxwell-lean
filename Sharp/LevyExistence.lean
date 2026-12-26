module
public import Sharp.FourierBridge
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- A pointwise characteristic-function limit continuous at the origin is
itself the characteristic function of a probability measure. -/
theorem char_limit_exists {g : ℝ → ℂ} (hg : ContinuousAt g 0)
    (P : ℕ → Measure ℝ) (hp : ∀ n, IsProbabilityMeasure (P n))
    (ht : ∀ ξ, Tendsto (fun n => charFun (P n) ξ) atTop (𝓝 (g ξ))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ ξ, charFun μ ξ = g ξ := by
  haveI : ∀ n : ℕ, IsProbabilityMeasure (P n) := hp
  let p : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P n, hp n⟩
  have htight : IsTightMeasureSet (Set.range P) :=
    isTightMeasureSet_of_tendsto_charFun hg ht
  have hcompact : IsCompact (closure (Set.range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext x
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, hn⟩
      exact ⟨p n, ⟨n, rfl⟩, hn⟩
  obtain ⟨μ, hμ, φ, hφstrict, hφ⟩ :=
    hcompact.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  have hchar : ∀ ξ, Tendsto (fun n => charFun ((p (φ n) : Measure ℝ)) ξ) atTop
      (𝓝 (charFun (μ : Measure ℝ) ξ)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hφ)
  refine ⟨(μ : Measure ℝ), μ.property, ?_⟩
  intro ξ
  have hlim := (ht ξ).comp hφstrict.tendsto_atTop
  exact tendsto_nhds_unique (hchar ξ) hlim

end
end Landau.Sharp
