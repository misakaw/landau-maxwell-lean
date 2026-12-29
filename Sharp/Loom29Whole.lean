module
public import Sharp.Loom29Projection
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Loom

open March (Grid)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → Grid 1} {A : ℕ → ℕ → E →L[ℝ] E}
    {D : ℝ → E →L[ℝ] E} {x : ℕ → ℕ → E} {z : E} {f : ℝ → E}

theorem Paired.whole (h : Paired G A (fun n i => D ((G n).time i))) (hg : March.Fine G)
    (hx : ∀ᶠ n in atTop, Evolves (G n) (A n) (x n)) (h₀ : ∀ᶠ n in atTop, x n 0 = z)
    (hd : ContinuousOn D (Icc 0 1)) (hf : Continuous f) (hinit : f 0 = z)
    (hv : ∀ t ∈ Icc 0 1, HasDerivAt f (D t (f t)) t) :
    Tendsto (fun n => x n (G n).size) atTop (𝓝 (f 1)) :=
  h.projection (L:=ContinuousLinearMap.id ℝ E) hg hx h₀
    (Eventually.of_forall fun _ _ _ => rfl) hd hf.continuousOn hinit.symm
    (fun t ht => hv t (Ioc_subset_Icc_self ht))

#print axioms Paired.whole

end Loom
end
end Landau.Sharp
