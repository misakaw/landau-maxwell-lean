module
public import Sharp.BlurRails28
public import Sharp.BlurHot28
public import Sharp.BlurCold28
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


theorem hot_cost (ht : 0 < t) (hu : u = Real.exp (-2*t)) (h : 999/1000 ≤ u)
    (H : Interpolation (Moving.frame j) η a δ) (hj : δ = diffusivity η j)
    (hd : δ ≤ scale t/10000) (hb : ReferenceBounds t)
    {I : ℝ} (hI : 1/clockVar η t j ≤ I)
    (hI' : I-1/clockVar η t j ≤ (26/100)/(scale t)^2) :
    cost H t j j (heat u) (clockProjection (Moving.frame j) t j) I +
      (1/2)*δ*u*I ≤ hot u + 65/100 := by
  have hδ : 0 ≤ δ := hj.symm ▸ H.input.diffusivity_nonneg le_rfl j
  have hs := (scale_range ht).1
  have hp := clockVar_pos le_rfl H.input ht j
  have ht' := hot_control ht hu (by linarith) H.input hj hδ
    ((one_div_pos.mpr hp).le.trans hI)
  have he := hot_residual_bound ht hu h hj hδ hd hb
  have hr := root_cost (L:=65/100) (sq_pos_of_pos hs) (by norm_num) hI' he
    (by norm_num) (by norm_num)
  rw [cost,hot_project hu]
  rw [add_right_comm]
  exact add_le_add ht' hr

theorem cold_cost (ht : 0 < t) (hu : u = Real.exp (-2*t)) (h : 999/1000 ≤ u)
    (H : Interpolation (Moving.frame j) η a δ) (hj : δ = diffusivity η j)
    (hd : δ ≤ scale t/10000) (hb : ReferenceBounds t) (hi : i ≠ j)
    {I : ℝ} (hI : 1/clockVar η t i ≤ I)
    (hI' : I-1/clockVar η t i ≤ (52/100)/scale t) :
    cost H t j i (heat u) (clockProjection (Moving.frame j) t i) I ≤ cold u + 172/100 := by
  have hδ : 0 ≤ δ := hj.symm ▸ H.input.diffusivity_nonneg le_rfl j
  have hs := (scale_range ht).1
  have ht' := cold_control ht hu H.input hj hi hδ hd (sub_nonneg.mpr hI) hI'
  have he := cold_residual_bound ht hu h H.input hj hδ hd hb hi
  have hr := root_cost (L:=171/100) hs (by norm_num) hI' he (by norm_num) (by norm_num)
  rw [cost,cold_project hu hi]
  exact (add_le_add ht' hr).trans_eq (by ring)

#print axioms hot_cost
#print axioms cold_cost

end Blur.Plane

end
end Landau.Sharp
