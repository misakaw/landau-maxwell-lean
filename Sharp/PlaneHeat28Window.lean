module
public import Sharp.PlaneHeat28Cloud
public import Sharp.PlaneMix28Segment
public import Sharp.PlaneLate28Bridge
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


open Landau.Dynamics Landau.Velocity.Atom
variable {ξ : Curve 2} {j : Fin 2}

theorem cutoff_upper : cutoff ≤ 1/2 := by
  rw [cutoff,← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (by norm_num : 0 < ((4:ℝ)/5)⁻¹)).trans (by norm_num)

/-- The initial distribution need not be finitely supported. -/
theorem all_laws (hc : BeamComparison) (hn : MomentFlow ξ) (ht : 0 < t) (ht' : t ≤ cutoff)
    (hj : diffusivity (ξ 0) j < 1) (he : diffusivity (ξ 0) j = scale t*y)
    (hy : 0 ≤ y) (hy' : y ≤ 12/5) (ho : Outside (scale t) y) :
    ScaledD ξ t ≤ 3 := by
  have hu := (chi_mono ht').trans_eq chi_cutoff
  have hd : Domain (u t) (scale t) y :=
    ⟨(scale_range ht).1,(scale_order.mpr ht').trans_eq PlaneMix.scale_cutoff,
      by unfold u scale;ring,hy,he ▸ hj.le⟩
  obtain ⟨w,hw⟩ := choose hd hy' ho
  obtain ⟨P,_,_,_⟩ := universal_realization (d:=2) le_rfl
  by_contra! h
  obtain ⟨ρ,hs,ha,hm,hl⟩ := atomic_violation P le_rfl hn ht (by norm_num) h
  obtain ⟨S,_,A,rfl⟩ := ha.cloud hs.prob
  have hf : diffusivity A.start j = diffusivity (ξ 0) j := by rw [diffusivity,hm];rfl
  have := hs.prob
  obtain ⟨hv,h₀⟩ := P.velocity_solution hs le_rfl
  exact hl.not_ge (cloud P ht (ht'.trans cutoff_upper) hu (hc t ht hu) hv h₀ hs
    (hf.trans he) (hf.trans_lt hj) hd hw)

/-- Necessary conditions on the smallest initial diffusivity for a strict
violation. -/
def Window (x z : ℝ) : Prop :=
  x < 3/25 ∧ 5/4*x^3 < z ∧ z < x*(3/5-4*x) ∧ z < 9/400

theorem window_of_violation (hc : BeamComparison) (hn : MomentFlow ξ) (ht : 0 < t)
    (hj : diffusivity (ξ 0) j ≤ 1) (hv : 3 < ScaledD ξ t) :
    Window (scale t) (diffusivity (ξ 0) j) := by
  have ht' : t ≤ cutoff :=
    le_of_not_gt fun h => hv.not_ge (later hc convex_segment forward_of_late hn h.le)
  have hj' : diffusivity (ξ 0) j < 1 :=
    lt_of_le_of_ne hj fun h => hv.not_ge (unit_diffusion hn ht h)
  have hx := (scale_range ht).1
  have hz := (full_range (hn.normal 0 le_rfl) j).1
  let y := diffusivity (ξ 0) j/scale t
  have hy : 0 ≤ y := div_nonneg hz hx.le
  have he : diffusivity (ξ 0) j = scale t*y := (mul_div_cancel₀ _ hx.ne').symm
  have hy' : y ≤ 12/5 := by
    by_contra! h
    have hg : 12/5*scale t ≤ diffusivity (ξ 0) j := by
      rw [he,mul_comm];exact mul_le_mul_of_nonneg_left h.le hx.le
    exact hv.not_ge (covered_bound hc convex_segment hn ht ht' hj (.inr (.inr (.inl hg))))
  have hn' : ¬ Outside (scale t) y :=
    fun ho => hv.not_ge (all_laws hc hn ht ht' hj' he hy hy' ho)
  simp only [Outside,not_or,not_le] at hn'
  obtain ⟨h₁,h₂,h₃⟩ := hn'
  have h₄ : diffusivity (ξ 0) j < scale t*(3/5-4*scale t) := by
    rw [he]
    exact mul_lt_mul_of_pos_left (by linarith) hx
  exact ⟨h₁,by linarith only [he,mul_lt_mul_of_pos_left h₃ hx],h₄,
    by linarith only [h₄,sq_nonneg (2*scale t-3/20)]⟩

#print axioms all_laws
#print axioms window_of_violation

end PlaneHeat

end
end Landau.Sharp
