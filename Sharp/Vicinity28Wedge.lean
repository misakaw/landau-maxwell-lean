module
public import Sharp.Vicinity28Paper
public import Sharp.ThinConcentration28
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk Landau.Paper.TwoBeamAudit

namespace Three

/-- For every fixed positive ratio the same neighborhood of line data
works at *all* times for which the least diffusivity is at least that
ratio times the time. -/
theorem ratio_range {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Curve 3), Weak ν → Normalized (ν 0) →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (ν 0) w ≤ ε →
        ∀ t, 0 < t → Thin.Away (ν 0) (c*t) → ScaledD ν t ≤ 4 := by
  have hd : 2 ≤ 3 := by decide
  obtain ⟨η,hη,hh⟩ := Thin.strict_gap hd c hc
  obtain ⟨a,ha,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  obtain ⟨ε,hε,he⟩ := near_line ha
  refine ⟨ε,hε,?_⟩
  intro ν hv hn w hw h t ht hl
  rcases le_total a t with hs|hs
  · exact he ν hv hn w hw h t hs
  obtain ⟨ξ,i,v,hξ,hi,hv',hE,htime⟩ := Thin.axes hd hv hn
  have hh' := hl v hv'
  rw [hE] at hh'
  have hb := (mul_le_mul_iff_right₀ (order_pos hd)).mp hh'
  rw [← htime t ht]
  have hg := hu (show t ∈ Ioc 0 a from ⟨ht,hs⟩) ξ hξ (fun j => hb.trans (hi.2.2 j))
  norm_num at hg
  linarith only [hg,hη]

/-- Simultaneous restriction on a hypothetical counterexample near
a line, stated directly for the original production and datum. -/
theorem necessary {c : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : ℝ → Space 3 → ℝ), testData f →
      ∀ w : Space 3, r2 w = 1 → Thin.transverse (densityMeasure (f 0)) w ≤ ε →
        ∀ t, 0 < t → 4 < ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) →
          t < a ∧ ∃ v : Space 3, r2 v = 1 ∧ Thin.transverse (densityMeasure (f 0)) v < 2*(c*t) := by
  have hd : 2 ≤ 3 := by decide
  obtain ⟨η,hη,hh⟩ := Thin.strict_gap hd c hc
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  obtain ⟨ε,hε,he⟩ := smooth_near_line (lt_min ha hb)
  refine ⟨ε,hε,?_⟩
  intro f hf w hw h t ht hi
  have hu' : t < min a b := lt_of_not_ge fun ht' => hi.not_ge (he f hf w hw h t ht')
  refine ⟨hu'.trans_le (min_le_left _ _),?_⟩
  by_contra! hbad
  have hx : Thin.Away (densityMeasure (f 0)) (c*t) := by
    intro v hv
    rw [show order 3 = 2 by norm_num [order] ]
    exact hbad v hv
  apply hi.not_ge
  have hr := Thin.physical_transfer hd ht hf hx (C:=4) (fun ξ hξ hb' => by
    have hs := hu (show t ∈ Ioc 0 b from ⟨ht,hu'.le.trans (min_le_right _ _)⟩) ξ hξ hb'
    norm_num at hs
    linarith only [hs,hη])
  simpa using hr

#print axioms ratio_range
#print axioms necessary

end Three

end Dual

end
end Landau.Sharp
