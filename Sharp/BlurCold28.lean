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


theorem cold_core {T : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hT : 0 < T)
    (hm : T = (1-δ)*(1-u^4) + δ*(1-u^2)) :
    ((1-δ)*(4*u^4)+δ*(2*u^2)+heat u*(δ*v u))/T ≤ cold u + 3*δ := by
  have hp := sub_pos.mpr hu'
  have hu2 := pow_le_one₀ hu.le hu'.le (n:=2)
  have hT' : 1-u^2 ≤ T := by
    rw [hm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd)
      (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu2))]
  have he : ((1-δ)*(4*u^4)+δ*(2*u^2)+heat u*(δ*v u))/T - cold u =
      δ*(2*u^2*(1-u^2)/(1+u^2)+u^2*(1-u)/2)/T := by
    unfold cold heat v
    rw [transverse_factor]
    field_simp
    rw [hm]
    ring
  rw [add_comm (cold u),← sub_le_iff_le_add,he,div_le_iff₀ hT]
  rw [mul_comm 3 δ,mul_assoc δ 3 T]
  apply mul_le_mul_of_nonneg_left _ hδ
  have hh : 2*u^2*(1-u^2)/(1+u^2) ≤ 1-u^2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+u^2)]
    nlinarith only [sq_nonneg (1-u^2)]
  nlinarith only [hh,hT',hp,mul_nonneg (sub_nonneg.mpr hu2) hp.le,
    mul_nonneg hu.le hp.le]

theorem cold_part {T I : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ (1-u)/10000) (hT : 0 < T)
    (hm : T = (1-δ)*(1-u^4) + δ*(1-u^2))
    (he : 0 ≤ I-1/T) (hi : I-1/T ≤ (52/100)/(1-u)) :
    ((1-δ)*(4*u^4)+δ*(2*u^2)+heat u*(δ*v u))/T +
      (heat u - cold u)*(δ*(1-u))*(I-1/T) ≤ cold u + 1/100 := by
  have hp := sub_pos.mpr hu'
  have hc : 0 ≤ cold u := by rw [cold,transverse_factor];positivity
  have hf : (heat u - cold u)*(δ*(1-u)) ≤ δ := by
    have h : heat u*(δ*(1-u)) = u*δ := by unfold heat;field_simp
    rw [sub_mul,h]
    nlinarith only [mul_nonneg hc (mul_nonneg hδ hp.le),mul_nonneg hp.le hδ]
  have hh := mul_le_mul hf hi he hδ
  have hh' : δ*((52/100)/(1-u)) ≤ 52/100/10000 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  linarith only [cold_core hu hu' hδ (by linarith) hT hm,hh,hh',hd,hu]

theorem cold_control (ht : 0 < t) (hu : u = Real.exp (-2*t)) (hs : Standard η)
    (hj : δ = diffusivity η j) (hi : i ≠ j) (hδ : 0 ≤ δ) (hd : δ ≤ scale t /10000)
    {I : ℝ} (he : 0 ≤ I-1/clockVar η t i)
    (hI : I-1/clockVar η t i ≤ (52/100)/scale t) :
    (clockVarHalf η t i + heat u*sideMix η j i t t)/clockVar η t i +
      (heatSpeed t-cold u)*(δ*scale t)*(I-1/clockVar η t i) ≤ cold u + 1/100 := by
  have hu' : u < 1 := by rw [hu,Real.exp_lt_one_iff]; linarith
  have hp : 0 < u := by rw [hu]; positivity
  rw [cold_half hs hu hj hi,(cold_side hs ht hu hj hi).1,heatSpeed,← hu]
  rw [scale,← hu] at hd hI ⊢
  exact cold_part hp hu' hδ hd (clockVar_pos le_rfl hs ht i) (cold_var hs hu hj hi) he hI

#print axioms cold_control

end Blur.Plane

end
end Landau.Sharp
