module
public import Sharp.Lift29HotAgree
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

/-- Construct the signed polynomial moments from the unperturbed
moment law, with no stochastic representation hypothesis. -/
theorem construct (h : Law M' ν) (hT : 0 ≤ T)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 (T+1))) (k : Fin d) (z : Space d) :
    ∃ W, Equation W M' ν k (fun _ => z) 0 T := by
  have hT' : 0 ≤ T+1 := by linarith
  obtain ⟨L,hL⟩ := stable_value
  choose W hW using fun n => approximate n h hT' hM k z
  let U := fun s => collect L (fun n => W n s)
  have he {n} {f : Scalar d} (hf : Poly n f) (s) (hs : s ∈ Icc 0 (T+1)) :
      U s f = W n s f := by
    apply hL
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ((hW n).agree (hW m) hM hs hm hf).symm
  refine ⟨U,?_,?_,?_⟩
  · ext f
    apply hL
    exact Eventually.of_forall fun n => LinearMap.congr_fun (hW n).start f
  · intro n f hf
    have hs : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc le_rfl (by linarith)
    exact (((hW n).cont f).mono hs).congr (fun s ht => he hf s (hs ht))
  intro t ht
  have hs : t ∈ Ioo 0 (T+1) := ⟨ht.1,ht.2.trans_lt (lt_add_one T)⟩
  choose V hv hr using fun n => (hW n).evolution t hs
  have hd {n} {f : Scalar d} (hf : Poly n f) :
      collect L V f = W n t (Velocity.backward (M' t) f) +
        2/order d*(∫ x, twist k z f x ∂ν t) := by
    apply hL
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hr m (hf.mono hm)).trans (congrArg (fun a => a +
      2/order d*(∫ x, twist k z f x ∂ν t))
      ((hW n).agree (hW m) hM (Ioo_subset_Icc_self hs) hm (hf.backward _)).symm)
  refine ⟨collect L V,?_,?_⟩
  · intro n f hf
    rw [hd hf,← hr n hf]
    exact (hv n f).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) (he hf))
  intro n f hf
  rw [hd hf,he (hf.backward _) _ (Ioo_subset_Icc_self hs),Pi.zero_apply,zero_mul,add_zero]

#print axioms construct

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
