module
public import Sharp.PlaneTilt28Terms
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2} {ξ : Curve 2}

theorem flux_eq {b C f e I V : ℝ} (hx : 0 < x) :
    x*((f+p/x*e)/C+(p/x-b)*(x*y*x)*I+Real.sqrt I*Real.sqrt V) =
      x*(f/C)+p*e/C+flux x y (x*b-p) I V := by
  unfold flux
  rw [add_div,mul_add,mul_add,mul_add,mul_div_assoc',mul_div_assoc',← mul_assoc x (p/x),
    mul_div_cancel₀ _ hx.ne']
  have hh : x*((p/x-b)*(x*y*x)*I) = -((x*b-p)*y)*(x^2*I) := by
    field_simp
    ring
  rw [hh]
  ring

def scoreBill (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y)) (i : Fin 2) :=
  scale t*Blur.cost H t j i (Blur.Plane.heat (u t)) (clockProjection (Moving.frame j) t i)
    (tagInfo A (tagLogKernel A 0 t) i)

theorem scoreBill_eq (ht : 0 < t)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y)) (i : Fin 2) :
    scoreBill H i = scale t*projection (diffusivity A.start i) t +
      u t*Blur.sideMix A.start j i t t/clockVar A.start t i +
      flux (scale t) y (scale t*clockProjection (Moving.frame j) t i-u t) (errorInfo A t i)
        (tiltVar A.start t y j i (clockProjection (Moving.frame j) t i)
          (clockResidual le_rfl (Beams.standard j) t i (clockProjection (Moving.frame j) t i))) := by
  rw [← projection_eq,scoreBill,Blur.cost]
  exact flux_eq (scale_range ht).1

theorem hot_side (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y))
    (hj : scale t*y = diffusivity A.start j) (hi : i ≠ j)
    (he : 0 ≤ errorInfo A t j ∧ errorInfo A t j ≤ excess (diffusivity A.start j) t) :
    scoreBill H j ≤ warm (u t) (scale t) y (mode (u t) (scale t) y) := by
  have hh := (penalties ht hd H.input hj hi).1
  obtain ⟨h₀,h₁⟩ := he
  rw [← hj] at h₁
  rw [scoreBill_eq ht,hot_reference ht j,Blur.Plane.hot_project (u:=u t) rfl,← hj,
    (offsets ht hd.1 H.input hj hi).1,(rates ht hd.1).1,hd.1.axis_prices.1,add_sub_cancel_left]
  exact hot_flux hd.1 h₀
    ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg (scale t))).trans_eq (excesses hd.1).1) hh

theorem cold_side (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y))
    (hj : scale t*y = diffusivity A.start j) (hi : i ≠ j)
    (he : 0 ≤ errorInfo A t i ∧ errorInfo A t i ≤ excess (diffusivity A.start i) t) :
    scoreBill H i ≤ cool (u t) (scale t) y := by
  have hh := (penalties ht hd H.input hj hi).2
  obtain ⟨h₀,h₁⟩ := he
  rw [other H.input hi,← hj] at h₁
  rw [scoreBill_eq ht,cold_reference ht hi,Blur.Plane.cold_project (u:=u t) rfl hi,
    other H.input hi,← hj,(offsets ht hd.1 H.input hj hi).2,(rates ht hd.1).2,
    hd.1.axis_prices.2,add_sub_cancel_left]
  exact cold_flux hd.1 h₀
    ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg (scale t))).trans_eq (excesses hd.1).2) hh

#print axioms hot_side
#print axioms cold_side

end PlaneTilt

end
end Landau.Sharp
