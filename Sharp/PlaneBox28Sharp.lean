module
public import Sharp.PlaneBox28Flow
public import Sharp.TubeLimit28
public import Sharp.FixedBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBox

open PlaneMix PlaneAxis

variable {x y z p q w : ℝ}


open Landau.Dynamics Landau.Velocity.Atom

theorem early_fixed (hc : BeamComparison) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum 2 t ≤ 3 := by
  filter_upwards [self_mem_nhdsWithin,PlaneMix.short_time hc] with t ht hh
  apply (fixed_bound_iff le_rfl ht).mpr
  intro ξ hw hn
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact hh _ hv

theorem late_fixed (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward)
    (ht : 0 < t) (hl : 3/10 ≤ scale t) :
    scaledSupremum 2 t ≤ 3 := by
  apply (fixed_bound_iff le_rfl ht).mpr
  intro ξ hw hn
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hn' := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  rcases le_total t cutoff with h|h
  · obtain ⟨j,hj,_⟩ := principal (hn'.normal 0 le_rfl)
    exact covered_bound hc hv hn' ht h hj (.inr (.inl hl))
  exact later hc hv hf hn' h

/-- A bound uniform over positive times and the original smooth class
in a fixed neighborhood of the rank-one covariance cone. -/
theorem sharp_tube (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ b ∈ Ioc 0 ε,
      IsLUB {v | ∃ t : ℝ, 0 < t ∧ Tube.scaled 2 b t = v} 3 ∧
      Tendsto (Tube.scaled 2 b) (𝓝[>] (0:ℝ)) (𝓝 3) := by
  obtain ⟨ε,hε,hu,h⟩ := PlaneMix.tube hc hv hf
  refine ⟨ε,hε,hu,?_⟩
  intro b hb
  have hup (t : ℝ) (ht : 0 < t) : Tube.scaled 2 b t ≤ 3 :=
    Tube.criterion le_rfl ht (by norm_num) (fun ξ hn i _ hi => h ξ hn i (hi.trans hb.2) t ht)
  have hl (c : ℝ) (h' : c < 3) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), c < Tube.scaled 2 b t :=
    Tube.beam_below (η:=fun _ => b) le_rfl (Eventually.of_forall fun _ => hb.1)
      (h'.trans_eq (by norm_num))
  constructor
  · constructor
    · rintro _ ⟨t,ht,rfl⟩
      exact hup t ht
    intro c hc'
    by_contra! hl'
    obtain ⟨t,ht,he⟩ := ((hl c hl').and self_mem_nhdsWithin).exists
    exact ht.not_ge (hc' ⟨t,he,rfl⟩)
  refine tendsto_order.mpr ⟨hl,?_⟩
  intro c hc'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hup t ht).trans_lt hc'

#print axioms early_fixed
#print axioms late_fixed
#print axioms sharp_tube

end PlaneBox

end
end Landau.Sharp
