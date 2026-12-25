module
public import Sharp.Reduction
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


private theorem compact_weights (ι : Type) [Fintype ι] :
    IsCompact {f : ι → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} := by
  have hb : IsCompact {f : ι → ℝ | ∀ i, f i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hclosed : IsClosed {f : ι → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} := by
    have hc : IsClosed {f : ι → ℝ | ∀ i, 0 ≤ f i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact hc.inter (isClosed_eq (f := fun f : ι → ℝ => ∑ i, f i)
      (g := fun _ => 1) (by fun_prop) continuous_const)
  exact hb.of_isClosed_subset hclosed fun f hf i =>
    ⟨hf.1 i,(Finset.single_le_sum (f := f) (fun j _ => hf.1 j)
      (Finset.mem_univ i)).trans_eq hf.2⟩

theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let A (n : ℕ) := {f : Fin n → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} ×ˢ {z : Fin n → E | ∀ i, z i ∈ s}
  let B (n : ℕ) (p : (Fin n → ℝ) × (Fin n → E)) := ∑ i, p.1 i • p.2 i
  have he : convexHull ℝ s = ⋃ n ∈ Iic (Module.finrank ℝ E+1), B n '' A n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,hz,hi,hw,h1,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hc : Fintype.card ι ≤ Module.finrank ℝ E+1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      apply mem_iUnion₂.mpr
      exact ⟨Fintype.card ι,hc,(w ∘ e,z ∘ e),
        ⟨⟨fun i => (hw (e i)).le,(e.sum_comp w).trans h1⟩,
          fun i => hz ⟨e i,rfl⟩⟩,(e.sum_comp (fun i => w i • z i)).trans he⟩
    intro hx
    obtain ⟨n,_,⟨w,z⟩,⟨⟨hw,h1⟩,hz⟩,rfl⟩ := mem_iUnion₂.mp hx
    exact (convex_convexHull ℝ s).sum_mem (w := w) (z := z)
      (fun i _ => hw i) h1 (fun i _ => subset_convexHull ℝ s (hz i))
  rw [he]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ => IsCompact.image ?_ ?_
  · exact (compact_weights (Fin n)).prod (isCompact_pi_infinite fun _ => hs)
  unfold B
  fun_prop

#print axioms compact_hull

end
end Landau.Sharp
