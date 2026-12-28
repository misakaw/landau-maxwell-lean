module
public import Sharp.PlaneBlend28Extra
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


variable {η : Measure (Space 2)} {j i : Fin 2}

def variation (η : Measure (Space 2)) (t y : ℝ) (j i : Fin 2) (b J : ℝ) :=
  (1-scale t*y)*J + Blur.extra η (scale t*y) t j i (speed (u t) (scale t)) b

theorem cost_bounds (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (hs : Standard η) (hj : scale t*y = diffusivity η j) (hi : i ≠ j) :
    variation η t y j j (Blur.Plane.hot (u t)) (reference 0 t) ≤
      (scale t)^2*rateH (scale t) y ∧
    variation η t y j i (Blur.Plane.cold (u t)) (reference 1 t) ≤
      scale t*rateC (scale t) y := by
  have hu := (heading hd).2
  have hb := Planar.beam t ht hu
  have hz : 0 ≤ 1-scale t*y := hd.1.amp_range.1
  have hδ : 0 ≤ scale t*y := hj.symm ▸ hs.diffusivity_nonneg le_rfl j
  have hh := mul_le_mul_of_nonneg_left ((caps ht hb).1.trans (capP_bound ht hu)) hz
  have hc := mul_le_mul_of_nonneg_left ((caps ht hb).2.trans (capQ_bound ht hu)) hz
  constructor
  · obtain ⟨hw,hl⟩ := Blur.Plane.hot_side ht (u:=u t) rfl hj
    have he := (trial_bound ht hδ hw hl _).trans (mul_le_mul_of_nonneg_left (trialHot hd) hδ)
    refine (add_le_add hh he).trans_eq ?_
    unfold rateH capP amp
    ring
  obtain ⟨hw,hl⟩ := Blur.Plane.cold_side hs ht (u:=u t) rfl hj hi
  have he := (trial_bound ht hδ hw hl _).trans (mul_le_mul_of_nonneg_left (trialCold hd) hδ)
  refine (add_le_add hc he).trans_eq ?_
  unfold rateC capQ amp
  ring

theorem flux_identity {b C f e I V : ℝ} (hx : 0 < x) :
    x*((f+speed p x*e)/C+(p/x-b)*(x*y*x)*I+Real.sqrt I*Real.sqrt V) =
      x*(f/C)+fraction x*(p*e/C)+flux x y (x*b-p) I V := by
  unfold speed flux
  simp only [div_eq_mul_inv]
  field_simp
  ring

#print axioms cost_bounds

end PlaneBlend

end
end Landau.Sharp
