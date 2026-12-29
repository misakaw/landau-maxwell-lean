module
public import Mathlib.Analysis.ODE.ExistUnique
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LatticeFlow

open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {f g : ℝ → E}

theorem coincide (ha : ContinuousOn A (Icc 0 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (A t (g t)) t) (he : f 0 = g 0) :
    EqOn f g (Icc 0 1) := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) ha.norm
  refine ODE_solution_unique_of_mem_Icc_right (K:=‖A r‖₊)
    (v:=fun s => A s) (s:=fun _ => univ) ?_
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_ (fun _ _ => trivial)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) ?_ (fun _ _ => trivial) he
  · intro t ht
    exact ((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ ‖A r‖₊ from hr (Ico_subset_Icc_self ht))).lipschitzOnWith
  · exact fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · exact fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt

#print axioms coincide

end LatticeFlow
end
end Landau.Sharp
