module
public import Sharp.BandRate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t r l K : ℝ}


theorem coeff_band (hv : MomentFlow ν) (ht : 0 ≤ t) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (h₀ : ∀ i, 1-r ≤ diffusivity (ν 0) i) (h₁ : ∀ i, diffusivity (ν 0) i ≤ 1+l)
    {a s : ℝ} (hs : Rescaling a s) (i : Fin d) :
    flowCoeff ν a s t i ∈ Icc (1-r*thermalFactor d t) (1+l*thermalFactor d t) := by
  have hh : a^2 ≤ 1 := by linarith only [hs.2.1,hs.2.2]
  have hR := thermalFactor_pos d t
  rw [flowCoeff,hv.prescribed_eq ht,smoothedCoeff,prescribed]
  constructor
  · linarith only [hs.2.2,mul_le_mul_of_nonneg_left (h₀ i)
      (mul_nonneg (sq_nonneg a) hR.le),mul_le_mul_of_nonneg_right hh (mul_nonneg hr hR.le)]
  linarith only [hs.2.2,mul_le_mul_of_nonneg_left (h₁ i)
    (mul_nonneg (sq_nonneg a) hR.le),mul_le_mul_of_nonneg_right hh (mul_nonneg hl hR.le)]

/-- An all-time estimate for arbitrary initial laws with an explicit
range of initial diffusion eigenvalues. No symmetry or fourth moments. -/
theorem spectral_cap (hv : MomentFlow ν) (ht : 0 < t)
    (hr : 0 ≤ r) (hr' : r < 1) (hl : 0 ≤ l) (hk : 0 ≤ K) (hk' : r+K/4 ≤ 1)
    (hb : 3*(d:ℝ)*r + (r+l)/2 ≤ order d*K)
    (h₀ : ∀ i, 1-r ≤ diffusivity (ν 0) i) (h₁ : ∀ i, diffusivity (ν 0) i ≤ 1+l) :
    ScaledD ν t ≤ (d:ℝ)+(d:ℝ)*K := by
  have hd := hv.dim
  refine cap_of_smoothed hv ht (by positivity) fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let C := (d:ℝ)+(d:ℝ)*K
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have hw : scaledGap C (along M U) t ≤ scaledGap C (along M U) 0 := by
    apply integrated_scaled ht.le (along M U) (rate M U) hi (fun x hx => hf.balance hx)
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae ht.le,ae_restrict_mem measurableSet_Icc] with x hreg hx
    have := hf.probability x hx
    have hbnd := coeff_band hv hx.1 hr hl h₀ h₁ (rescaling_reg n)
    apply thermal_source hd hx.1 hr hr' hk' hk
    exact band_rate hd hreg (M x) hx.1 hr hr' hl hk hb (fun i => (hbnd i).1)
      (fun i => (hbnd i).2)
  have hzero : scaledGap C (along M U) 0 = 0 := by simp [scaledGap,scale]
  rw [hzero,scaledGap] at hw
  have hle := nonpos_of_mul_nonpos_right hw (scale_range ht).1
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  exact sub_nonpos.mp hle

#print axioms coeff_band
#print axioms spectral_cap
end
end Landau.Sharp
