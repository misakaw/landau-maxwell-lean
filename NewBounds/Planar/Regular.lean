module

public import Landau.StaticRemainder
public import NewBounds.Planar.Enhanced

@[expose] public section

namespace Landau.Velocity.Planar

open MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {i j : Fin 2} (hij : i ≠ j) {u : Space 2 → ℝ}
  [IsProbabilityMeasure (law u)] (h : Regular u)
include hij h

/-- The enhanced planar estimate in the coordinates of the original `phi` and
`production` functionals. -/
theorem enhanced_estimate (ht : ∑ k, temp u k = (2:ℝ)) (hc : temp u j ≤ 1)
    (hf : FourierBound i j (root u)) :
    phi u (diffusion u) 1 + 2 * production u (diffusion u) 1 +
      (31 / 3456 : ℝ) * (production u (diffusion u) 1)^2 ≤
        -((1-temp u j)/temp u j)^2 / 128 := by
  rw [sum_axes hij] at ht
  have he : temp u i = 2 - temp u j := by linarith
  have hs := h.spectral_of_root i j hf
  have hcone := h.moment_cone i j hij he
  have hv := hcone.enhanced_planar_static (h.temp_pos j) hc hs
  rw [phi_two hij h he, production_two hij h,
    show 2 - temp u i - temp u j = 0 by linarith, zero_mul, add_zero]
  exact hv

end
end Landau.Velocity.Planar

namespace Landau.Velocity

open MeasureTheory Landau.High
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- The improved dimension-two static estimate for a regular density with
temperature sum two, expressed using the paper's `hotMass` normalization. -/
theorem Regular.enhanced_planar_static {u : Space 2 → ℝ}
    [IsProbabilityMeasure (law u)] (h : Regular u)
    (ht : ∑ k, temp u k = (2:ℝ)) (hs : PlanarSpectralEstimate) :
    phi u (diffusion u) (order 2) + 2 * production u (diffusion u) (order 2) +
      (31 / 3456 : ℝ) * (production u (diffusion u) (order 2))^2 ≤
        -(hotMass (diffusion u) / (1-hotMass (diffusion u)))^2 / 128 := by
  obtain ⟨i,j,hij,hj⟩ : ∃ i j : Fin 2, i ≠ j ∧ temp u j ≤ 1 := by
    by_cases hc : temp u 1 ≤ 1
    · exact ⟨0,1,by decide,hc⟩
    · rw [Planar.sum_axes (show (0:Fin 2) ≠ 1 by decide)] at ht
      exact ⟨1,0,by decide,by linarith⟩
  rw [Planar.hot_mass hij ht hj, sub_sub_cancel]
  norm_num [order]
  exact Planar.enhanced_estimate hij h ht hj
    (hs i j hij (root u) (h.root_domain i j))

end
end Landau.Velocity
