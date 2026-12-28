module
public import Sharp.PlaneTilt28Pair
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

theorem shifted (P : Experiment 2) (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (hn : MomentFlow ξ) (he : ξ 0 = A.start) (hs : Standard A.start)
    (hj : scale t*y = diffusivity A.start j) (hδ : 0 < diffusivity A.start j)
    (hu : diffusivity A.start j < 1)
    (hg : deriv (Shift.cloudEnergy A j t) 1 ≤ allowance (u t) (scale t) y) :
    ScaledD ξ t ≤ 3 := by
  have H := Blur.plane_data hs j hj (hj.symm ▸ hu)
  have hf := H.estimate P (hj.symm ▸ hδ) ht ((heading hd).1.trans cutoff_upper)
    hn he j (Blur.Plane.heat (u t)) (clockProjection (Moving.frame j) t)
  obtain ⟨i,hi,hpair⟩ := Blur.Plane.pair_sum j
  rw [hpair] at hf
  have hk := mul_le_mul_of_nonneg_left hf (scale_range ht).1.le
  have hq : scale t*Blur.Plane.heat (u t) = u t :=
    mul_div_cancel₀ _ (scale_range ht).1.ne'
  rw [mul_add,mul_add,← mul_assoc (scale t) (Blur.Plane.heat _),hq] at hk
  have h₁ := hot_side ht hd H hj hi (error_range P ht hn he hs hu j)
  have h₂ := cold_side ht hd H hj hi (error_range P ht hn he hs hu i)
  exact from_scale ht (hk.trans ((add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left hg (interval ht).1.le)).trans (effective hd)))

theorem sector_of_window (ht : 0 < t) (hz : PlaneHeat.Window (scale t) (scale t*y)) :
    Sector (u t) (scale t) y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  have hx := (scale_range ht).1
  have hy := pos_of_mul_pos_right ((by positivity : 0 < 5/4*(scale t)^3).trans h₂) hx.le
  exact ⟨⟨hx,by linarith,by unfold u scale;ring,hy.le,by linarith⟩,
    h₁,by linarith only [lt_of_mul_lt_mul_left h₃ hx.le]⟩

theorem violation (P : Experiment 2) (ht : 0 < t) (hs : Standard A.start)
    (hj : diffusivity A.start j ≤ 1) (hv : 3 < ScaledD (P.pathLaw A.start) t) :
    let y := diffusivity A.start j / scale t
    Sector (u t) (scale t) y ∧
      allowance (u t) (scale t) y < deriv (Shift.cloudEnergy A j t) 1 := by
  have := hs.prob
  obtain ⟨hn,he⟩ := P.velocity_solution hs le_rfl
  have hj' : diffusivity (P.pathLaw A.start 0) j ≤ 1 := he.symm ▸ hj
  have hw := window_of_violation Planar.beam hn ht hj' hv
  rw [he] at hw
  have hx := (scale_range ht).1
  have hr : 0 < diffusivity A.start j :=
    (by positivity : 0 < 5/4*(scale t)^3).trans hw.2.1
  have hm : diffusivity A.start j < 1 := hw.2.2.2.trans (by norm_num)
  have hd := sector_of_window (y:=diffusivity A.start j / scale t) ht
    (by rw [mul_div_cancel₀ _ hx.ne'];exact hw)
  exact ⟨hd,lt_of_not_ge fun h => hv.not_ge (shifted P ht hd hn he hs
    (mul_div_cancel₀ _ hx.ne') hr hm h)⟩

#print axioms shifted
#print axioms violation

end PlaneTilt

end
end Landau.Sharp
