module
public import Sharp.Lift29HotApprox
public import Sharp.Poly28Multi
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

theorem homogeneous (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hf : Poly n f) (P : ℝ → Scalar d → Prop)
    (init : ∀ f, Poly n f → P 0 f)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ F, Running M' a b (0 : ℝ → Trial d n) F →
      P a (F a) → P b (F b)) : P t f := by
  apply propagate (Q:=(0 : ℝ → Trial d n)) (ι:=Unit)
    (fun B => by simp only [Pi.zero_apply,map_zero]; exact continuousOn_const) ht.1
    (fun i => (hM i).mono (Icc_subset_Icc le_rfl ht.2)) (fun r g => P r (g ()))
    (fun g hg => init _ (hg ())) (fun a b ha hab hb F hF =>
      step a b ha hab (hb.trans ht.2) (F ()) (hF ())) (fun _ => f) (fun _ => hf)

theorem stationary {g : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt g 0 r) : g b = g a := by
  apply le_antisymm _ (Scheme.rise hab hc (fun r hr => ⟨_,hd r hr,le_rfl⟩))
  exact neg_le_neg_iff.mp (Scheme.rise (f:=fun t => -g t) hab hc.neg
    fun r hr => ⟨_,(hd r hr).neg,by simp⟩)

theorem AtDegree.transfer (h : AtDegree m W M' ν k z T)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : n ≤ m)
    (hf : Running M' a b (0 : ℝ → Trial d n) F) :
    ContinuousOn (fun r => W r (F r)) (Icc a b) ∧
    ∀ r ∈ Ioo a b, HasDerivAt (fun s => W s (F s))
      (2/order d*(∫ x, twist k z (F r) x ∂ν r)) r := by
  constructor
  · intro r hr
    exact continuous_form (W:=W) (fun {_} {_} _ => (h.cont _).mono (Icc_subset_Icc ha hb))
      (hf.2 r hr) hr
  intro r hr
  obtain ⟨V,hv,he⟩ := h.evolution r ⟨ha.trans_lt hr.1,hr.2.trans_le hb⟩
  have hh := form_deriv (W:=W) (V:=V) (fun {_} {_} _ => hv _) (hf.2 r (Ioo_subset_Icc_self hr))
  have hz : ((0 : ℝ → Trial d n) r).val = 0 := rfl
  rw [hz,add_zero,map_neg,he ((hf.1 r).mono hn),neg_add_cancel_left] at hh
  exact hh.hasDerivAt (Icc_mem_nhds hr.1 hr.2)

theorem AtDegree.agree (h : AtDegree n W M' ν k z T) (h' : AtDegree m V M' ν k z T)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hn : n ≤ m) (hf : Poly n f) : W t f = V t f := by
  apply homogeneous hM ht hf (fun r g => W r g = V r g)
  · intro g _
    rw [h.start,h'.start]
  intro a b ha hab hb F hF h₀
  obtain ⟨hc,hd⟩ := h.transfer ha hb le_rfl hF
  obtain ⟨hc',hd'⟩ := h'.transfer ha hb hn hF
  have hu := stationary (g:=fun r => W r (F r) - V r (F r)) hab (hc.sub hc')
    (fun r hr => by have he := (hd r hr).sub (hd' r hr); rw [sub_self] at he; exact he)
  exact sub_eq_zero.mp (hu.trans (sub_eq_zero.mpr h₀))

#print axioms AtDegree.agree

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
