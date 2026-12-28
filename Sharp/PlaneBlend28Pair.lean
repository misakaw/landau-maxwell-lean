module
public import Sharp.PlaneBlend28Young
public import Sharp.PlaneBlend28Offset
public import Sharp.PlaneBlend28GridLeft
public import Sharp.PlaneBlend28GridRight
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2}
def payment (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y)) (i : Fin 2) :=
  scale t*Blur.cost H t j i (speed (u t) (scale t)) (clockProjection (Moving.frame j) t i)
    (tagInfo A (tagLogKernel A 0 t) i)

theorem payment_eq (ht : 0 < t)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y)) (i : Fin 2) :
    payment H i = scale t*projection (diffusivity A.start i) t +
      fraction (scale t)*(u t*Blur.sideMix A.start j i t t/clockVar A.start t i) +
      flux (scale t) y (scale t*clockProjection (Moving.frame j) t i-u t) (errorInfo A t i)
        (variation A.start t y j i (clockProjection (Moving.frame j) t i)
          (clockResidual le_rfl (Beams.standard j) t i (clockProjection (Moving.frame j) t i))) := by
  rw [← projection_eq,payment,Blur.cost]
  exact flux_identity (scale_range ht).1

theorem hot_part (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y))
    (hj : scale t*y = diffusivity A.start j) (hi : i ≠ j)
    (he : 0 ≤ errorInfo A t j ∧ errorInfo A t j ≤ excess (diffusivity A.start j) t) :
    payment H j ≤ first (u t) (scale t) y (side (u t) (scale t) y) := by
  have hh := (cost_bounds ht hd H.input hj hi).1
  obtain ⟨h₀,h₁⟩ := he
  rw [← hj] at h₁
  rw [payment_eq ht,hot_reference ht j,Blur.Plane.hot_project (u:=u t) rfl,← hj,
    (offsets ht hd.1 H.input hj hi).1,(rates ht hd.1).1,hd.1.axis_prices.1,add_sub_cancel_left]
  exact first_bound hd h₀
    ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg (scale t))).trans_eq (excesses hd.1).1) hh

theorem cold_part (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y))
    (hj : scale t*y = diffusivity A.start j) (hi : i ≠ j)
    (he : 0 ≤ errorInfo A t i ∧ errorInfo A t i ≤ excess (diffusivity A.start i) t) :
    payment H i ≤ second (u t) (scale t) y := by
  have hh := (cost_bounds ht hd H.input hj hi).2
  obtain ⟨h₀,h₁⟩ := he
  rw [other H.input hi,← hj] at h₁
  rw [payment_eq ht,cold_reference ht hi,Blur.Plane.cold_project (u:=u t) rfl hi,
    other H.input hi,← hj,(offsets ht hd.1 H.input hj hi).2,(rates ht hd.1).2,
    hd.1.axis_prices.2,add_sub_cancel_left]
  exact second_bound hd h₀
    ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg (scale t))).trans_eq (excesses hd.1).2) hh

#print axioms hot_part
#print axioms cold_part

theorem ceiling (hd : Sector p x y) :
    first p x y (side p x y) + second p x y + p*fraction x*(9/4*x*Real.sqrt y) ≤
      3*p := by
  have hn : 0 ≤ num p x y (side p x y) := by
    unfold side
    split_ifs
    · exact validLeft hd
    exact validRight hd
  rw [← balance hd] at hn
  have hv : 0 < den p x y := mul_pos (positive hd).2.1 (divisor_pos hd.1)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (price hd)
      (mul_pos hd.1.p_range.1 (positive hd).1).le)).trans
    (sub_nonneg.mp (nonneg_of_mul_nonneg_left hn hv))

#print axioms ceiling

end PlaneBlend

end
end Landau.Sharp
