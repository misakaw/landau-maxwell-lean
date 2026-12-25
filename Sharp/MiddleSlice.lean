module
public import Sharp.MiddleScalar
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}
theorem middle_slice (hv : MomentFlow ν) (ht : 0 ≤ t) {r s : ℝ}
    (hs : Rescaling r s) (hm : ∀ i, 1-middleWidth d ≤ diffusivity (ν 0) i)
    [IsProbabilityMeasure (law (flowLog ν r s t))]
    (h : Regular (flowLog ν r s t)) :
    2*(Real.exp (2*t)-1) * along (flowCoeff ν r s) (flowLog ν r s) t +
      (Real.exp (2*t)-1)^2 * (along (flowCoeff ν r s) (flowLog ν r s) t +
        rate (flowCoeff ν r s) (flowLog ν r s) t / 2) ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hn := hv.normal t ht
  have := hn.prob
  have hx : diffusion (flowLog ν r s t) = flowCoeff ν r s t := hn.mixed_diffusion r hd hs
  have hq := order_pos hd
  obtain ⟨hw,hw'⟩ := middle_width hd
  have h₁ := opposite_edge _ ((hv.normal 0 le_rfl).sum_diffusivity hd) hm
  have hb := coeff_band hv ht hw (mul_nonneg hq.le hw) hm h₁ hs
  let k := middleWidth d*thermalFactor d t
  have hR := thermalFactor_pos d t
  have hk : 0 ≤ k := mul_nonneg hw hR.le
  have hk' : k ≤ 1/6 := (mul_le_of_le_one_right hw (thermalFactor_le hd ht)).trans hw'
  have hu (i : Fin d) : diffusion (flowLog ν r s t) i ≤ 1-k+(d:ℝ)*k := by
    rw [hx]
    have hh := (hb i).2
    unfold k
    unfold order at hh
    linarith only [hh]
  have hs' := centered_rate hd h (hn.mixed_trace r hs) hk (by linarith) (by positivity)
    (fun i => by rw [hx];exact (hb i).1) hu
  rw [hx] at hs'
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2*t))
  have hk₀ : 0 < 1-k := by linarith
  apply middle_quadratic hd' he (by positivity) _ _ hs'
  · rw [add_sub_cancel]
    have hy : (d:ℝ) * (3*((d:ℝ)/order d)*k+(d:ℝ)*k/(2*order d)) =
        7/3*thermalFactor d t := by
      unfold k middleWidth
      field_simp
      ring
    rw [← mul_assoc (d:ℝ),← mul_div_assoc,hy,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ hk₀]
    linarith only [mul_le_mul_of_nonneg_right (thermal_square hd ht) he,
      mul_le_mul_of_nonneg_right hk' he]
  rw [add_sub_cancel,show (d:ℝ)*k*d/(2*order d) = thermalFactor d t/3 by
    unfold k middleWidth;field_simp]
  linarith only [thermal_square hd ht]

#print axioms middle_slice

end
end Landau.Sharp
