module
public import Sharp.Charge28Lens
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

open Landau.Velocity.Walk

theorem four_mem (a b : ℝ) : (4:ℝ) ∈ scores a b := Or.inl rfl

theorem Charges.score_interior (hc : Charges) (ha : Early.Window a b)
    (hr : r ∈ upperBounds (scores a b)) {ξ : Curve 3} (hv : MomentFlow ξ)
    (ht : 0 < t) (hb : t ≤ Three.gate) : ScaledD ξ t ≤ r := by
  have hu := hr (four_mem a b)
  rcases le_or_gt t a with he|he
  · exact (ha.early ξ hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized
      t ⟨ht,he⟩).trans hu
  obtain ⟨k,hk⟩ := Small.min_exists hv
  rcases le_or_gt (diffusivity (ξ 0) k) b with hδ|hδ
  · exact (ha.small hv hδ ht).trans hu
  by_cases hs : inside t (diffusivity (ξ 0) k)
  · by_contra! hh
    obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
    obtain ⟨m,A,hm,hA,hd,hbad⟩ :=
      atomic_violation_symmetric Early.h3 E hv ht (by linarith only [hu]) hh
    have hx (i : Fin 3) : Thin.delta (Peak.code A) i = diffusivity (ξ 0) i := by
      rw [Thin.delta_code,diffusivity,hd]
      rfl
    apply hbad.not_ge
    rw [← Peak.code_eq Early.h3 E hA ht]
    apply hr
    refine mem_scores (by norm_num at hm;exact hm)
      ⟨Peak.code_valid hA,⟨he.le,hb⟩,hs.1.le,fun i => ?_,k,?_⟩
    · rw [hx]
      exact (max_le hδ.le hs.2.1.le).trans (hk.2.2 i)
    rw [hx]
    exact hs.2.2.le
  exact (hc.frame hv hk ht (escape.mp hs)).trans hu

theorem Charges.upper (hc : Charges) (ha : Early.Window a b)
    (hr : r ∈ upperBounds (scores a b)) : Twin.bestConstant 3 ≤ r := by
  apply (supremum_iff Early.h3).mpr
  intro ξ hv t ht
  rcases le_total t Three.gate with he|he
  · exact hc.score_interior ha hr hv ht he
  have h4 := hr (four_mem a b)
  apply slice_continue_above hv Three.gate_pos he (by norm_num;exact h4)
    (hc.score_interior ha hr hv Three.gate_pos le_rfl)
  intro x hx n hn
  have hc := FastLateD3.actual_slice_cost hv (Three.gate_pos.trans_le hx.1) n hn
    (Three.gate_scale.ge.trans (scale_order.mpr hx.1))
  norm_num
  exact hc

/-- The maximum gives the full optimal
constant, even if it is strictly larger than four. -/
theorem Charges.maximum (hc : Charges) (ha : Early.Window a b) :
    IsGreatest (scores a b) (Twin.bestConstant 3) := by
  obtain ⟨x,hx⟩ := (compact_scores ha.time b).exists_isGreatest ⟨4,four_mem a b⟩
  rwa [le_antisymm (hc.upper ha hx.2) (scores_upper ha.time hx.1)]

#print axioms Charges.upper
#print axioms Charges.maximum

end Prompt

end Dual

end
end Landau.Sharp
