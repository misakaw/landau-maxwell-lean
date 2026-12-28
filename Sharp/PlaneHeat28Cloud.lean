module
public import Sharp.PlaneHeat28Labels
public import Sharp.PlaneHeat28Balance
public import Sharp.PlaneHeat28Zones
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
variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {i j : Fin 2} {ξ : Curve 2}

theorem cost_def (H : Blur.Interpolation (Moving.frame j) A.start a (scale t*y))
    (i : Fin 2) :
    scale t * Blur.cost H t j i 0 (clockProjection (Moving.frame j) t i)
      (tagInfo A (tagLogKernel A 0 t) i) =
    bill t y (projection (diffusivity A.start i) t) (clockProjection (Moving.frame j) t i)
      (errorInfo A t i)
      (clockResidual le_rfl (Beams.standard j) t i (clockProjection (Moving.frame j) t i)) := by
  rw [← projection_eq,clockProjection]
  simp only [bill,Blur.cost,Blur.extra,Blur.heatSpeed,errorInfo,clockProjection,u,
    mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  rfl

theorem cloud (E : Experiment 2) (ht : 0 < t) (ht' : t ≤ 1/2) (hu : chi t ≤ 1/5)
    (hb : Compared t) (hn : MomentFlow ξ) (he : ξ 0 = A.start) (hs : Standard A.start)
    (hj : diffusivity A.start j = scale t*y) (h₀ : diffusivity A.start j < 1)
    (hd : Domain (u t) (scale t) y) (hw : Weights (u t) (scale t) y h₁ h₂) :
    ScaledD ξ t ≤ 3 := by
  have H := Blur.plane_data hs j hj.symm (hj ▸ h₀)
  obtain ⟨i,hi,hf⟩ := Blur.Plane.pair_sum j
  have hc := finite_price E ht ht' hn he H hj.symm (clockProjection (Moving.frame j) t)
  rw [hf] at hc
  apply from_scale ht
  refine (mul_le_mul_of_nonneg_left hc (scale_range ht).1.le).trans ?_
  rw [mul_add,cost_def,cost_def,hot_reference ht j,cold_reference ht hi,
    Blur.Plane.hot_project (u:=u t) rfl,Blur.Plane.cold_project (u:=u t) rfl hi,
    other hs hi,hj]
  obtain ⟨hh,hH⟩ := error_range E ht hn he hs h₀ j
  obtain ⟨hl,hL⟩ := error_range E ht hn he hs h₀ i
  rw [hj] at hH
  rw [other hs hi,hj] at hL
  exact (add_le_add (hot_bill ht hu hb hd hw hh hH)
    (cold_bill ht hu hb hd hw hl hL)).trans hw.2.2.2.2

#print axioms cloud

end PlaneHeat

end
end Landau.Sharp
