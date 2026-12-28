module
public import Sharp.PlaneHeat28Window
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


open Landau.Dynamics Landau.Velocity.Atom Landau.Paper.TwoBeamAudit

def LocalTest (P : Experiment 2) (ε : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 6 → ∀ B : Cloud (Fin m) 2, Standard B.start →
    ∀ t : ℝ, 0 < t → 5*ε/3 < scale t → ∀ j : Fin 2,
      (∀ i, diffusivity B.start j ≤ diffusivity B.start i) →
      ε < diffusivity B.start j → Window (scale t) (diffusivity B.start j) →
        ScaledD (P.pathLaw B.start) t ≤ 3

theorem local_necessary (P : Experiment 2) (h : Twin.bestConstant 2 = 3) (ε : ℝ) :
    LocalTest P ε := by
  intro m hm B hs t ht hx j hj hz hw
  have he := hw.2.2.1
  have hp := (scale_range ht).1
  refine strip_necessary P h ε m hm B hs t ht (by linarith) (by linarith [hw.1])
    j hj (max_lt hz (by linarith [hw.2.1,pow_pos hp 3])) (lt_min ?_ ?_)
  · linarith [hw.2.2.2]
  nlinarith

theorem local_iff (hc : BeamComparison) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      Twin.bestConstant 2 = 3 ↔ LocalTest P ε := by
  obtain ⟨ε,hε,hu,h⟩ := strip_iff hc convex_segment forward_of_late
  refine ⟨ε,hε,hu,fun P => ⟨fun he => local_necessary P he ε,?_⟩⟩
  intro hl
  apply (h P).mpr
  intro m hm B hs t ht _ _ j hj hz _
  have := hs.prob
  obtain ⟨hn,he⟩ := P.velocity_solution hs le_rfl
  by_contra! hv
  have hh := (Chord.hottest_min le_rfl hs (e:=j) (by
    intro i
    have hi := hj i
    norm_num [diffusivity,order] at hi
    linarith)).2.1
  rw [← he] at hh
  have hw := window_of_violation hc hn ht hh hv
  rw [he] at hw
  have hδ := (max_lt_iff.mp hz).1
  have hx : 5*ε/3 < scale t := by nlinarith only [hδ,hw.2.2.1,sq_nonneg (scale t)]
  exact hv.not_ge (hl m hm B hs t ht hx j hj hδ hw)

theorem local_physical (hc : BeamComparison) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ P : Experiment 2,
      (∀ f : ℝ → Paper.V 2 → ℝ, testData f → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (Real.exp (2*t)-1) * Paper.production (f t) ≤ 3) ↔ LocalTest P ε := by
  obtain ⟨ε,hε,hu,h⟩ := local_iff hc
  have he := (Peak.physical_iff (d:=2) le_rfl).trans
    (Peak.valid_fisher_iff (d:=2) le_rfl).symm
  norm_num at he
  exact ⟨ε,hε,hu,fun P => he.trans (h P)⟩

theorem fixed_after (hc : BeamComparison) (ht : 0 < t) (hs : 3/25 ≤ scale t) :
    scaledSupremum 2 t ≤ 3 := by
  apply (fixed_bound_iff le_rfl ht).mpr
  intro ξ hw hn
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hn' := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  obtain ⟨j,hj,_⟩ := principal (hn'.normal 0 le_rfl)
  by_contra! h
  exact (window_of_violation hc hn' ht hj h).1.not_ge hs

#print axioms local_iff
#print axioms local_physical
#print axioms fixed_after

end PlaneHeat

end
end Landau.Sharp
