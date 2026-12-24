module

public import NewBounds.Young
public import NewBounds.Prices

@[expose] public section

namespace Landau.High.Better
open Landau.Coordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000


variable {d : ℕ} {b p θ : ℝ}

/-- Close the anisotropic terms without discarding the two separate
coercive terms. No smallness condition on the covariance is imposed. -/
theorem balance (hd : 3 ≤ d) (hc : Certificate (qDim d) b p θ)
    (M T I : Fin d → ℝ) (hp : ∀ i, 0 < M i) (hm : ∑ i, M i = (d:ℝ))
    (ht : ∀ i, 0 < T i) (he : ∀ i, T i = (d:ℝ) - qDim d * M i)
    (hi : ∀ i, 1 / T i ≤ I i) :
    let q := qDim d
    let ρ := hotMass M / (1-hotMass M)
    (6-4*b)*((d:ℝ)/q)*highZ M I + (1+b)^2/(4*q)*highPairTotal M I +
      remainder q b θ * ρ^2 + ρ^2/128 ≤ (2-p)*xSquareSum (highCoordinateX M I) := by
  obtain ⟨_,hpp,_,_,hb,hu⟩ := hc
  dsimp only
  rcases (hotMass_nonneg M).eq_or_lt with h|h
  · have h1 := hotMass_zero_all_one M hm h.symm
    have hZ : highZ M I = 0 := by simp [highZ,highCoordinateZ,h1]
    have hP : highPairTotal M I = 0 := by
      simp [highPairTotal,pricedRows,price,h1]
    rw [hZ,hP,← h]
    simp only [zero_div,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact mul_nonneg (sub_nonneg.mpr hpp) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hq := qDim_pos hd
  obtain ⟨_,hs,_,hy,hz⟩ := hotcold_cancellation_bounds hd M T I hp hm ht he hi h
  have hw := highW_sq_formula M I (hotMass M)
  have hd' : qDim d+1 = (d:ℝ) := by rw [qDim]; ring
  rw [hd'] at hu
  have hw' := hu (highX M I (hotMass M)) (highW M I (hotMass M))
    (by rw [hw]; exact add_le_add_right hy _)
  have hp' := rows_tight hd M T I hp hm ht he hi h
  have hz' := mul_le_mul_of_nonneg_left hz
    (mul_nonneg (show 0 ≤ 6-4*b by linarith) (by positivity : 0 ≤ (d:ℝ)/qDim d))
  have hr' := mul_le_mul_of_nonneg_left hp'
    (by positivity : 0 ≤ (1+b)^2/(4*qDim d))
  rw [← hw] at hs
  rw [← hs]
  have hc' := mul_le_mul_of_nonneg_left hw' (sq_nonneg (hotMass M/(1-hotMass M)))
  linarith only [hz',hr',hc']

def constant (d : ℕ) (p θ : ℝ) : ℝ :=
  2*((d:ℝ)/p+1/(θ*k (qDim d)))

theorem constant_pos (hd : 3 ≤ d) (hc : Certificate (qDim d) b p θ) :
    0 < constant d p θ := by
  have hp := hc.1
  have ht := hc.2.2.1
  have hk := k_pos (qDim_ge_two hd)
  unfold constant
  positivity

theorem weighted (hd : 3 ≤ d) (hc : Certificate (qDim d) b p θ)
    (x : Fin d → ℝ) (J : ℝ) :
    2*(normalizedDefect x J)^2/constant d p θ ≤
      p*xSquareSum x + θ*k (qDim d)*J^2 := by
  have hp := hc.1
  have ht := hc.2.2.1
  have hk := k_pos (qDim_ge_two hd)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let s : ℝ := ∑ i, x i
  let a := θ*k (qDim d)
  have ha : 0 < a := mul_pos ht hk
  have hcs : s^2 ≤ (d:ℝ)*xSquareSum x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ : Fin d => (1:ℝ))
    simpa [s,xSquareSum,mul_comm] using h
  change 2*(J+s)^2 / (2*((d:ℝ)/p+1/a)) ≤ p*xSquareSum x + a*J^2
  apply (div_le_iff₀ (by positivity)).mpr
  have hf : 0 ≤ p*((d:ℝ)*a+p)*((d:ℝ)*xSquareSum x-s^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
  field_simp
  have hs := add_nonneg hf (sq_nonneg ((d:ℝ)*a*J-p*s))
  apply (mul_le_mul_iff_right₀ hd').mp
  linarith only [hs]


open MeasureTheory Landau.Angular Landau.Velocity

/-- Static estimate for an actual density on velocity space. -/
theorem estimate (hd : 3 ≤ d) (hc : Certificate (qDim d) b p θ)
    {u : Space d → ℝ} [IsProbabilityMeasure (law u)] (h : Regular u)
    (ht : ∑ i, temp u i = (d:ℝ)) :
    let M := diffusion u
    let q := qDim d
    let ρ := hotMass M / (1-hotMass M)
    phi u M q + 2*production u M q +
    2*(production u M q)^2/constant d p θ ≤ -ρ^2/128 := by
  have hd₂ : 2 ≤ d := by omega
  have hp := h.diffusion_pos hd₂ ht
  have hm := Regular.diffusion_sum hd₂ ht
  have he := Regular.temp_eq hd₂ u
  have hq := qDim_ge_two hd
  have hP := price_tight hd (diffusion u) (temp u) hp hm h.temp_pos he
  have hA := h.controls hm hp (qDim_pos hd)
  have hK := Rotation.spherical_estimate h hd
  have hu := moving hA hq rfl (by rw [slice_J]; exact hK) b
    (hotMass (diffusion u)/(1-hotMass (diffusion u))) hc.2.2.2.1 hP
  rw [slice_phi,slice_D,slice_J] at hu
  have hv := balance hd hc (diffusion u) (temp u) (info u) hp hm h.temp_pos he h.info_lower
  have hw := weighted hd hc (highCoordinateX (diffusion u) (info u))
    (Rotation.vMean u/qDim d)
  have hD : normalizedDefect (highCoordinateX (diffusion u) (info u))
    (Rotation.vMean u/qDim d) = production u (diffusion u) (qDim d) :=
    Regular.high_defect_eq_production (u := u)
  rw [hD] at hw
  change phi u (diffusion u) (qDim d) + 2*production u (diffusion u) (qDim d) +
    θ*k (qDim d)*(Rotation.vMean u/qDim d)^2 ≤
    -2*xSquareSum (highCoordinateX (diffusion u) (info u)) +
    (6-4*b)*((d:ℝ)/qDim d)*highZ (diffusion u) (info u) +
    (1+b)^2/(4*qDim d)*highPairTotal (diffusion u) (info u) +
    remainder (qDim d) b θ * (hotMass (diffusion u)/(1-hotMass (diffusion u)))^2 at hu
  dsimp only at hv ⊢
  linarith only [hu,hv,hw]


end
end Landau.High.Better
