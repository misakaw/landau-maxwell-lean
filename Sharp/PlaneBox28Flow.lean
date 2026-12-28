module
public import Sharp.PlaneBox28Combine
public import Sharp.PlaneMix28Application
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


variable {ξ : Curve 2} {ρ : Measure (Space 2)} {j : Fin 2}

theorem from_scale (ht : 0 < t) (h : scale t*dissipationAt ξ t ≤ 3*u t) :
    ScaledD ξ t ≤ 3 := by
  have he : u t * Real.exp (2*t) = 1 := by
    rw [u,← Real.exp_add,show -2*t + 2*t = 0 by ring,Real.exp_zero]
  have hr : u t * (Real.exp (2*t)-1) = scale t := by rw [mul_sub,he,mul_one];rfl
  apply le_of_mul_le_mul_left _ (interval ht).1
  rw [ScaledD,← mul_assoc,hr,mul_comm _ 3]
  exact h

theorem unit_diffusion (hn : MomentFlow ξ) (ht : 0 < t) (hj : diffusivity (ξ 0) j = 1) :
    ScaledD ξ t ≤ 3 := by
  have hs : Standard (ξ 0) := hn.normal 0 le_rfl
  have hm (k : Fin 2) : diagonal (ξ 0) k ≤ middleTemp 2 := by
    rw [Blur.Plane.temp_two (j:=k) rfl]
    by_cases h : k=j
    · subst k
      norm_num [hj,middleTemp,middleWidth,order]
    rw [other hs h,hj]
    norm_num [middleTemp,middleWidth,order]
  exact (middle_cap hn ht hm).trans_eq (by norm_num)

theorem covered_bound (hc : BeamComparison) (hv : ConvexComparison)
    (hn : MomentFlow ξ) (ht : 0 < t) (ht' : t ≤ cutoff)
    (hj : diffusivity (ξ 0) j ≤ 1) (he : Covered (scale t) (diffusivity (ξ 0) j)) :
    ScaledD ξ t ≤ 3 := by
  rcases hj.eq_or_lt with h|h
  · exact unit_diffusion hn ht h
  have hu := (chi_mono ht').trans_eq chi_cutoff
  have hs := (scale_order.mpr ht').trans_eq PlaneMix.scale_cutoff
  have hz := (full_range (hn.normal 0 le_rfl) j).1
  exact from_scale ht ((price_bound ht (hc t ht hu) (hv t ht) hn h).trans
    (total_bound ht hu hs hz h.le he))

theorem principal (hs : Standard ρ) :
    ∃ j : Fin 2, diffusivity ρ j ≤ 1 ∧ ∀ i, diffusivity ρ j ≤ diffusivity ρ i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (diagonal ρ) Finset.univ_nonempty
  have hm := Chord.hottest_min le_rfl hs (e:=j) (fun i => hj i (Finset.mem_univ _))
  exact ⟨j,hm.2⟩

theorem later (hc : BeamComparison) (hv : ConvexComparison) (hf : Forward)
    (hn : MomentFlow ξ) (ht : cutoff ≤ t) : ScaledD ξ t ≤ 3 := by
  obtain ⟨j,hj,_⟩ := principal (hn.normal 0 le_rfl)
  exact hf ξ hn t ht (covered_bound hc hv hn PlaneMix.cutoff_pos le_rfl hj
    (.inr (.inl (by rw [PlaneMix.scale_cutoff];norm_num))))

#print axioms covered_bound
#print axioms later

end PlaneBox

end
end Landau.Sharp
