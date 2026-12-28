module
public import Sharp.BlurTemps28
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


theorem hot_part {T I : ℝ} (hu : 3/5 ≤ u) (hu' : u < 1)
    (hδ : 0 ≤ δ) (hT : 0 < T) (hI : 0 ≤ I)
    (hm : T = (1-δ)*(1-u^2)^2 + δ*(1-u^2)) :
    ((1-δ)*(4*u^2*(1-u^2))+δ*(2*u^2)+heat u*(δ*w u))/T +
      (heat u - hot u)*(δ*(1-u))*(I-1/T) + (1/2)*δ*u*I ≤ hot u := by
  have hp := sub_pos.mpr hu'
  have h0 : 0 < u := by linarith
  have h1 : 0 ≤ 5*u-3 := by linarith
  have h2 : 0 < u^2-u+2 := by nlinarith
  rw [← sub_nonneg]
  convert_to 0 ≤ δ*u*(1-u)*(u^2-u+2)/(2*(1+u)*T) +
    δ*u*(5*u-3)*I/(2*(1+u)) using 1
  · unfold hot w heat
    rw [lag_factor]
    field_simp
    rw [hm]
    ring
  positivity

theorem hot_control (ht : 0 < t) (hu : u = Real.exp (-2*t)) (hmin : 3/5 ≤ u)
    (hs : Standard η) (hj : δ = diffusivity η j) (hδ : 0 ≤ δ)
    {I : ℝ} (hI : 0 ≤ I) :
    (clockVarHalf η t j + heat u*sideMix η j j t t)/clockVar η t j +
      (heatSpeed t-hot u)*(δ*scale t)*(I-1/clockVar η t j) + (1/2)*δ*u*I ≤ hot u := by
  have hu' : u < 1 := by rw [hu,Real.exp_lt_one_iff]; linarith
  rw [hot_half hu hj,(hot_side ht hu hj).1,heatSpeed,scale,← hu]
  exact hot_part hmin hu' hδ (clockVar_pos le_rfl hs ht j) hI (hot_var hu hj)

#print axioms hot_part
#print axioms hot_control

end Blur.Plane

end
end Landau.Sharp
