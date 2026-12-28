module
public import Sharp.BlurCancel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


theorem axis_two (ht : 0 < t) (hu : u = Real.exp (-2*t)) :
    Real.exp (-clockAxisRate 2 t t) = u^3 := by
  rw [hu,clockAxisRate,Real.mul_self_sqrt ht.le]
  norm_num [order]
  rw [show -(2*(t+t+t)) = -2*t+-2*t+-2*t by ring,Real.exp_add,Real.exp_add]
  ring_nf

theorem trace_two (ht : 0 < t) (hu : u = Real.exp (-2*t)) :
    Real.exp (-clockRate t t) = u := by
  rw [hu,clockRate,Real.mul_self_sqrt ht.le,add_sub_cancel_right,neg_mul]

theorem temp_two (hj : δ = diffusivity η j) : diagonal η j = 2-δ := by
  rw [hj,diffusivity]
  norm_num [order]

theorem hot_side (ht : 0 < t) (hu : u = Real.exp (-2*t))
    (hj : δ = diffusivity η j) :
    sideMix η j j t t = δ*w u ∧ sideHalf η j j t = δ*dw u := by
  rw [sideMix,sideHalf,trace_two ht hu,axis_two ht hu,← hu,temp_two hj]
  norm_num [order,w,lag,dw]
  constructor <;> ring_nf

theorem cold_side (hs : Standard η) (ht : 0 < t) (hu : u = Real.exp (-2*t))
    (hj : δ = diffusivity η j) (hi : i ≠ j) :
    sideMix η j i t t = δ*v u ∧ sideHalf η j i t = δ*dv u := by
  rw [sideMix,sideHalf,trace_two ht hu,axis_two ht hu,← hu,temp_two hj,plane_side hs j i hi,
    ← hj]
  norm_num [order,v,dv,hi]
  constructor <;> ring_nf

theorem hot_error (ht : 0 < t) (hu : u = Real.exp (-2*t)) (hδ : 0 ≤ δ)
    (hj : δ = diffusivity η j) :
    extra η δ t j j (heat u) (hot u) ≤ δ*(1-u) := by
  obtain ⟨ha,hb⟩ := hot_side ht hu hj
  have hp : 0 < u := hu.symm ▸ Real.exp_pos _
  have hq : u < 1 := by rw [hu,Real.exp_lt_one_iff]; linarith
  exact (extra_le ht hδ hu ha hb _).trans (mul_le_mul_of_nonneg_left (hot_cancel hp hq) hδ)

theorem cold_error (hs : Standard η) (ht : 0 < t) (hu : u = Real.exp (-2*t)) (hδ : 0 ≤ δ)
    (hj : δ = diffusivity η j) (hi : i ≠ j) :
    extra η δ t j i (heat u) (cold u) ≤ δ*2 := by
  obtain ⟨ha,hb⟩ := cold_side hs ht hu hj hi
  have hp : 0 < u := hu.symm ▸ Real.exp_pos _
  have hq : u < 1 := by rw [hu,Real.exp_lt_one_iff]; linarith
  exact (extra_le ht hδ hu ha hb _).trans (mul_le_mul_of_nonneg_left (cold_cancel hp hq) hδ)

#print axioms hot_error
#print axioms cold_error

end Blur.Plane

end
end Landau.Sharp
