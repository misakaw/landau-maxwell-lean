module
public import Sharp.ScaledDual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] (E : Experiment d) {μ ρ : Measure (Space d)} {t : ℝ}


/-- Cardinality counts the possible points of the initial law. There is no
bound on their distances from the origin, and no equal-weight condition. -/
def FewAtoms (ρ : Measure (Space d)) : Prop :=
  ∃ S : Finset (Space d), S.card ≤ d*d+d+2 ∧ ∀ᵐ x ∂ρ, x ∈ S

omit [NeZero d] in
theorem FewAtoms.bounded (hf : FewAtoms ρ) : BoundedStart ρ := by
  obtain ⟨S,_,ha⟩ := hf
  obtain ⟨R,hR⟩ := S.finite_toSet.isCompact.exists_bound_of_continuousOn
    (f := fun z : Space d => z) continuous_id.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt R
  exact ⟨k,ha.mono fun x hx => (hR x hx).trans hk.le⟩

omit [NeZero d] in
theorem Remaining.transfer (h : Remaining μ t) (he : ∀ i, diagonal ρ i = diagonal μ i) :
    Remaining ρ t := by
  obtain ⟨ht,hl,i,hi⟩ := h
  exact ⟨ht,hl,i,by rwa [he]⟩

def AtomicCap (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → FewAtoms ρ →
    ∀ t, Remaining ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1

theorem atomic_necessary (hd : 2 ≤ d) (h : Twin.bestConstant d = (d:ℝ)+1) :
    AtomicCap E :=
  fun ρ hs ha => (remaining_iff hd E).mp h ρ hs ha.bounded

#print axioms FewAtoms.bounded
#print axioms atomic_necessary

end
end Landau.Sharp
