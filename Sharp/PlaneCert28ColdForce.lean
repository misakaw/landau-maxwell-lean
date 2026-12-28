module
public import Sharp.PlaneBudget28Linear
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

private theorem cold_expansion (v t : ℝ) (he : 1-v^2 ≠ 0) :
    2*((1-v)^2*(1/2+4*t*v/(1-v^2))^2 +
      2*v*(1/2-2*t-4*t*v^2/(1-v^2))^2 +
      (1+v^2)*(1/2-4*t*v^2/(1-v^2)-4*t*v^2/(1+v^2))^2) =
      1+v^2 - 32*t*v^2/(1-v^2) + 16*t^2*v + 32*t^2*v^2 +
        128*t^2*(v^2)^2*(2-v^2)/(1-v^2)^2 -
        64*t^2*(v^2)^2/(1-v^2) + 32*t^2*(v^2)^2/(1+v^2) := by
  have hp : 0 < 1+v^2 := by positivity
  field_simp
  ring

theorem linG_closed_form (x y : ℝ) (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    linG x y = 1+linR x - 32*remTime x y*linR x/linE x +
      16*remTime x y^2*linU x^2 + 32*remTime x y^2*linR x +
      128*remTime x y^2*linR x^2*(2-linR x)/linE x^2 -
      64*remTime x y^2*linR x^2/linE x +
      32*remTime x y^2*linR x^2/(1+linR x) := by
  have hr : linR x = (linU x^2)^2 := by unfold linR linU;ring
  have hc : linC x = (1-linU x^2)^2 := by rw [linC,hr];ring
  have he : linE x = 1-(linU x^2)^2 := by rw [linE,hr]
  have ha : linL x y+linA x y-linD x y =
      1/2 + 4*remTime x y*linU x^2/linE x := by
    rw [linL,linA,linD,linDn,linAn]
    field_simp
    rw [hc,he,hr]
    ring
  rw [linG,ha,linL,linD,linDn,hc,he,hr]
  rw [he] at hE
  exact cold_expansion _ _ hE

#print axioms linG_closed_form

end PlaneAxis

end
end Landau.Sharp
