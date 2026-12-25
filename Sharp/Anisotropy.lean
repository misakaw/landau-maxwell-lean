module

public import Sharp.Noise

@[expose] public section
namespace Landau.Sharp

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The axial anisotropic velocity comparison, with beta = 1/q. -/
theorem anisotropy_gu2 {s h beta : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1) (hh0 : 0 ≤ h) (hhs : h ≤ s)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/6) :
    h * (1-h) * ((13/10:ℝ)*h + 2*beta*(s-h))^2 ≤
      (17/10:ℝ) * h * (1-h) * s^2 := by
  have h1 : 0 ≤ 1-h := by linarith
  have hbr : 0 ≤ s-h := sub_nonneg.mpr hhs
  have hcoef : 0 ≤ (13/10:ℝ)-2*beta := by linarith [hb]
  have hlin : (13/10:ℝ)*h + 2*beta*(s-h) ≤ (13/10:ℝ)*s := by
    have hp := mul_nonneg hcoef hbr
    nlinarith [hp]
  have hlin0 : 0 ≤ (13/10:ℝ)*h + 2*beta*(s-h) := by positivity
  have hlinSq : ((13/10:ℝ)*h + 2*beta*(s-h))^2 ≤ ((13/10:ℝ)*s)^2 := by
    have hright : 0 ≤ (13/10:ℝ)*s := by positivity
    exact (sq_le_sq₀ hlin0 hright).2 hlin
  have hsq : ((13/10:ℝ)*s)^2 ≤ (17/10:ℝ)*s^2 := by nlinarith [sq_nonneg s]
  have hA := mul_le_mul_of_nonneg_left hlinSq (mul_nonneg hh0 h1)
  have hB := mul_le_mul_of_nonneg_left hsq (mul_nonneg hh0 h1)
  nlinarith [hA, hB]

/-- The transverse anisotropic velocity comparison, using n=1+beta. -/
theorem anisotropy_gs2 {s h beta : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1) (hh0 : 0 ≤ h) (hhs : h ≤ s)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/6) :
    (1-h) * ((131/100:ℝ)*h + (1+2*beta)*(s-h) + s)^2 ≤
      (49/9:ℝ) * (1-h) * s^2 := by
  have h1 : 0 ≤ 1-h := by linarith
  have hbr : 0 ≤ s-h := sub_nonneg.mpr hhs
  have hlin0 : 0 ≤ (131/100:ℝ)*h + (1+2*beta)*(s-h) + s := by positivity
  have hlin : (131/100:ℝ)*h + (1+2*beta)*(s-h) + s ≤ (7/3:ℝ)*s := by
    have ha : 0 ≤ (7/3:ℝ)-(131/100:ℝ) := by norm_num
    have hb' : 0 ≤ (4/3:ℝ)-(1+2*beta) := by nlinarith [hb]
    nlinarith [mul_nonneg ha hh0, mul_nonneg hb' hbr]
  have hlinSq : ((131/100:ℝ)*h + (1+2*beta)*(s-h) + s)^2 ≤ ((7/3:ℝ)*s)^2 := by
    have hright : 0 ≤ (7/3:ℝ)*s := by positivity
    exact (sq_le_sq₀ hlin0 hright).2 hlin
  have hsq : ((7/3:ℝ)*s)^2 = (49/9:ℝ)*s^2 := by ring
  have hA := mul_le_mul_of_nonneg_left hlinSq h1
  nlinarith [hA, hsq]

/-- The full-range anisotropy factor is nonnegative when delta is at most one. -/
theorem anisotropy_fstar {delta beta : ℝ}
    (hd : delta ≤ 1) (hb0 : 0 ≤ beta) (r : ℝ)
    (hr : r = 1-delta) :
    0 ≤ 1-delta*(1-beta)/(1+beta*r) := by
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hden : 0 < 1+beta*r := by positivity
  have hnum : 0 ≤ 1+beta-delta := by linarith
  rw [show 1-delta*(1-beta)/(1+beta*r) = (1+beta-delta)/(1+beta*r) by
    field_simp; rw [hr]; ring]
  exact div_nonneg hnum (le_of_lt hden)

/-- Strict positivity, needed when the factor is used as a denominator. -/
theorem anisotropy_fstar_pos {delta beta : ℝ}
    (hd : delta < 1) (hb0 : 0 ≤ beta) (r : ℝ) (hr : r = 1-delta) :
    0 < 1-delta*(1-beta)/(1+beta*r) := by
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hden : 0 < 1+beta*r := by positivity
  have hnum : 0 < 1+beta-delta := by linarith
  rw [show 1-delta*(1-beta)/(1+beta*r) = (1+beta-delta)/(1+beta*r) by
    field_simp; rw [hr]; ring]
  exact div_pos hnum hden

/-- Reduce the first integrated anisotropic square to the scalar factor in §22. -/
theorem anisotropy_integral_one {s u delta lambda beta I : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hdelta : delta = s*lambda) (hb0 : 0 ≤ beta)
    (hI : I ≤ (85/100:ℝ)*s^3+s^2/3) :
    beta*delta^2/(4*u^2*s^3)*I ≤ beta*delta*lambda/(4*u^2)*((85/100:ℝ)*s+1/3) := by
  have hpref : 0 ≤ beta*delta^2/(4*u^2*s^3) := by rw [hdelta]; positivity
  calc
    beta*delta^2/(4*u^2*s^3)*I ≤ beta*delta^2/(4*u^2*s^3)*((85/100:ℝ)*s^3+s^2/3) :=
      mul_le_mul_of_nonneg_left hI hpref
    _ = beta*delta*lambda/(4*u^2)*((85/100:ℝ)*s+1/3) := by
      rw [hdelta]
      field_simp

/-- Reduce the second integrated anisotropic square to the scalar factor in §22. -/
theorem anisotropy_integral_two {s u delta lambda I : ℝ}
    (hs : 0 < s) (hdelta : delta = s*lambda)
    (hI : I ≤ (49/9:ℝ)*s^2*u+s/2) :
    delta^2/s^2*I ≤ delta*lambda*((49/9:ℝ)*s*u+1/2) := by
  have hpref : 0 ≤ delta^2/s^2 := by positivity
  calc
    delta^2/s^2*I ≤ delta^2/s^2*((49/9:ℝ)*s^2*u+s/2) := mul_le_mul_of_nonneg_left hI hpref
    _ = delta*lambda*((49/9:ℝ)*s*u+1/2) := by rw [hdelta]; field_simp

/-- Combine the pure and anisotropic contributions after the covariance inverse comparison. -/
theorem anisotropy_W_bounds {s u delta lambda beta r P Pstar I1 I2 : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hdelta : delta = s*lambda) (hr : r=1-delta)
    (hd : delta < 1) (hb0 : 0 ≤ beta)
    (hI1 : I1 ≤ (85/100:ℝ)*s^3+s^2/3)
    (hI2 : I2 ≤ (49/9:ℝ)*s^2*u+s/2)
    (pure1 pure2 : ℝ)
    (hpure1 : pure1 ≤ r*P) (hpure2 : pure2 ≤ r*Pstar) :
    (pure1 + beta*delta^2/(4*u^2*s^3)*I1)/
       (1-delta*(1-beta)/(1+beta*r)) ≤
       (r*P+beta*delta*lambda/(4*u^2)*((85/100:ℝ)*s+1/3))/
       (1-delta*(1-beta)/(1+beta*r)) ∧
    (pure2 + delta^2/s^2*I2)/(1-delta*(1-beta)/(1+beta*r)) ≤
       (r*Pstar+delta*lambda*((49/9:ℝ)*s*u+1/2))/(1-delta*(1-beta)/(1+beta*r)) := by
  have hW1 := anisotropy_integral_one hs hu hdelta hb0 hI1
  have hW2 := anisotropy_integral_two hs hdelta hI2
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hf : 0 < 1-delta*(1-beta)/(1+beta*r) := anisotropy_fstar_pos hd hb0 r hr
  have hpur1 : pure1+beta*delta^2/(4*u^2*s^3)*I1 ≤
      r*P+beta*delta*lambda/(4*u^2)*((85/100:ℝ)*s+1/3) := add_le_add hpure1 hW1
  have hpur2 : pure2+delta^2/s^2*I2 ≤
      r*Pstar+delta*lambda*((49/9:ℝ)*s*u+1/2) := add_le_add hpure2 hW2
  constructor
  · exact (div_le_div_of_nonneg_right hpur1 (le_of_lt hf))
  · exact (div_le_div_of_nonneg_right hpur2 (le_of_lt hf))
#print axioms anisotropy_gu2
#print axioms anisotropy_gs2
#print axioms anisotropy_fstar
#print axioms anisotropy_fstar_pos
#print axioms anisotropy_integral_one
#print axioms anisotropy_integral_two
#print axioms anisotropy_W_bounds

end Landau.Sharp
