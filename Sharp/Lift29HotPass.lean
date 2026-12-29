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

theorem Equation.pass (h : Equation W M' ν k (fun _ => z) 0 T)
    (ha : 0 ≤ a) (hb : b ≤ T) (hf : Running M' a b (0 : ℝ → Trial d n) F) :
    ContinuousOn (fun r => W r (F r)) (Icc a b) ∧
    ∀ r ∈ Ioo a b, HasDerivAt (fun s => W s (F s))
      (2/order d*(∫ x, twist k z (F r) x ∂ν r)) r := by
  constructor
  · intro r hr
    exact continuous_form (W:=W) (fun {_} {_} hp => (h.cont hp).mono (Icc_subset_Icc ha hb))
      (hf.2 r hr) hr
  intro r hr
  have hy : Change (M' r) (Icc a b) r F 0 := by
    refine ⟨_,hf.2 r (Ioo_subset_Icc_self hr),fun x => ?_⟩
    change -Velocity.backward (M' r) (F r) x + 0 + _ = 0
    ring
  have hh := h.move ⟨ha.trans_lt hr.1,hr.2.le.trans hb⟩ hy
  rw [map_zero,Pi.zero_apply,zero_mul,zero_add,zero_add] at hh
  exact hh.hasDerivAt (Icc_mem_nhds hr.1 hr.2)

theorem Equation.unique (h : Equation W M' ν k (fun _ => z) 0 T)
    (h' : Equation V M' ν k (fun _ => z) 0 T)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hf : Poly n f) : W t f = V t f := by
  apply homogeneous hM ht hf (fun r g => W r g = V r g)
  · intro g _
    rw [h.start,h'.start]
  intro a b ha hab hb F hF h₀
  obtain ⟨hc,hd⟩ := h.pass ha hb hF
  obtain ⟨hc',hd'⟩ := h'.pass ha hb hF
  have hu := stationary (g:=fun r => W r (F r) - V r (F r)) hab (hc.sub hc')
    (fun r hr => by have he := (hd r hr).sub (hd' r hr); rw [sub_self] at he; exact he)
  exact sub_eq_zero.mp (hu.trans (sub_eq_zero.mpr h₀))

#print axioms Equation.unique

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
