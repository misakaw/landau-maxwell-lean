module
public import Sharp.Atoms
public import Landau.AtomCloud
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


open Landau.Velocity.Atom

/-- Discard zero-weight points in a finite support without changing any
law or increasing the cardinality bound. -/
theorem FewAtoms.cloud (h : FewAtoms μ) (hp : IsProbabilityMeasure μ) :
    ∃ s : Finset (Space d), s.card ≤ d*d+d+2 ∧ ∃ A : Cloud (↥s) d, A.start = μ := by
  classical
  obtain ⟨S,hS,hs⟩ := h
  let s := S.filter fun x => μ {x} ≠ 0
  have he := Measure.ae_mem_finset_iff.mp hs
  have hs' : μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
    refine he.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hx hy
    have h0 : μ {x} = 0 := by
      by_contra hne
      exact hy (Finset.mem_filter.mpr ⟨hx,hne⟩)
    rw [h0,zero_smul]
  have ht : μ = ∑ x : ↥s, μ {x.val} • Measure.dirac x.val := by
    refine hs'.trans ?_
    exact Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)
      (fun x => μ {x} • Measure.dirac x)
  have hm : (∑ x : ↥s, μ {x.val}) = 1 := by
    have hu := congrArg (fun ρ : Measure (Space d) => ρ Set.univ) ht
    rw [measure_univ,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype] at hu
    simpa only [smul_apply,measure_univ,smul_eq_mul,mul_one] using hu.symm
  let A : Cloud (↥s) d := {
    z := fun x => x.val
    p := fun x => (μ {x.val}).toReal
    distinct := Subtype.val_injective
    positive := fun x => ENNReal.toReal_pos (Finset.mem_filter.mp x.property).2
      (measure_ne_top _ _)
    total := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),hm,ENNReal.toReal_one] }
  refine ⟨s,(Finset.card_filter_le _ _).trans hS,A,?_⟩
  refine Eq.trans ?_ ht.symm
  unfold A Cloud.start Cloud.combine
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms FewAtoms.cloud

end
end Landau.Sharp
