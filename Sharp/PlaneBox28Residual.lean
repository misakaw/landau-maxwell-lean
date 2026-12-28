module
public import Sharp.PlaneMix28Load
public import Sharp.PlaneBox28Caps
public import Sharp.PlaneBox28Coordinates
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


theorem square_identity (hp : 0 < p) (hu : p < 1) (hy : y ≤ 1) :
    blend (1-y)
        (capP (1-p) + width p^2 * (proj p y - proj p 1)^2)
        (capQ (1-p) + width p*(1+p^2) * (proj p y - proj p (-1))^2) =
      speedBound p y := by
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy
  have ha : proj p y - proj p 1 = 2*p^2*(y-1)/(width p*factor p y) := by
    rw [proj,proj,show factor p 1 = width p by unfold factor width;ring]
    field_simp
    unfold factor width
    ring
  have hb : proj p y - proj p (-1) = 2*p^2*(1+y)/((1+p^2)*factor p y) := by
    rw [proj,proj,show factor p (-1) = 1+p^2 by unfold factor;ring]
    field_simp
    unfold factor width
    ring
  rw [ha,hb,blend,speedBound,resN]
  field_simp
  unfold factor width
  ring

theorem residual_le (ht : 0 < t) (hc : chi t ≤ 1/5) (hy : -1 ≤ y) (hy' : y ≤ 1) :
    residual (1-y) t ≤ speedBound (u t) y := by
  obtain ⟨hp,hu⟩ := interval ht
  have he₀ : PlaneMix.projection 0 t = proj (u t) 1 := by
    simpa only [sub_self] using proj_id ht (le_refl (1:ℝ))
  have he₂ : PlaneMix.projection 2 t = proj (u t) (-1) := by
    convert proj_id ht (show (-1:ℝ) ≤ 1 by norm_num) using 2
    norm_num
  have h₁ : variance 0 t = width (u t)^2 := by
    rw [PlaneMix.variance_hot,C,power,width];ring
  have h₂ : variance 2 t = width (u t)*(1+(u t)^2) := by
    rw [PlaneMix.variance_cold,E,power,width];ring
  rw [← square_identity hp hu hy',PlaneMix.residual,hotCost,coldCost,proj_id ht hy',he₀,he₂,h₁,h₂]
  exact blend_mono ⟨by linarith,by linarith⟩ (add_le_add_left (capP_bound ht hc) _)
    (add_le_add_left (capQ_bound ht hc) _)

theorem gap_formula (hp : 0 < p) (hu : p < 1) (hy : -1 ≤ y) (hy' : y ≤ 1) :
    gap p y = 3*p/(1-p) - (proj p y + proj p (-y)) := by
  have hw := positive_width hp hu
  have hf := positive_factor hp hu hy'
  have hg := positive_factor hp hu (show -y ≤ 1 by linarith)
  have hs := sub_pos.mpr hu
  rw [gap,proj,proj]
  field_simp
  unfold room factor width
  ring

#print axioms residual_le
#print axioms gap_formula

end PlaneBox

end
end Landau.Sharp
