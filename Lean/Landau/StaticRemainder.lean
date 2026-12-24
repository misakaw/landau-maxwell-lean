module

public import Landau.SharpDecay

@[expose] public section

/-! The anisotropic remainder in (6), including the endpoint when both temperatures agree. -/

namespace Landau.Velocity
open MeasureTheory Landau.High
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {u : Space d → ℝ}

theorem Planar.hot_mass {u : Space 2 → ℝ} {i j : Fin 2} (hij : i ≠ j)
    (ht : ∑ k, temp u k = (2:ℝ)) (hc : temp u j ≤ 1) :
    hotMass (diffusion u) = 1 - temp u j := by
  rw [sum_axes hij] at ht
  have hi : diffusion u i = temp u j := by norm_num [diffusion]; linarith
  have hj : ¬ diffusion u j < 1 := by norm_num [diffusion]; linarith
  rw [hotMass,hotSet,Finset.sum_filter,sum_axes hij,hi,ite_eq_right hj,add_zero]
  split
  · rfl
  · linarith

theorem Regular.estimate_with_remainder [IsProbabilityMeasure (law u)] (h : Regular u)
    (hd : 2 ≤ d) (hs : d = 2 → PlanarSpectralEstimate)
    (ht : ∑ k, temp u k = (d:ℝ)) :
    phi u (diffusion u) (order d) + 2 * production u (diffusion u) (order d) ≤
      -(production u (diffusion u) (order d))^2 / (64*d)
        - (hotMass (diffusion u) / (1-hotMass (diffusion u)))^2 / 128 := by
  by_cases h₂ : d = 2
  · subst d
    norm_num only [Nat.cast_ofNat] at ht
    obtain ⟨i,j,hij,hj⟩ : ∃ i j : Fin 2, i ≠ j ∧ temp u j ≤ 1 := by
      by_cases hc : temp u 1 ≤ 1
      · exact ⟨0,1,by decide,hc⟩
      · rw [Planar.sum_axes (show (0:Fin 2) ≠ 1 by decide)] at ht
        exact ⟨1,0,by decide,by linarith⟩
    rw [Planar.hot_mass hij ht hj,sub_sub_cancel]
    norm_num [order]
    exact Planar.planar_estimate hij h ht hj (hs rfl i j hij _ (h.root_domain i j))
  have hh := h.high_static_rho (by omega : 3 ≤ d) ht
  rw [show (128:ℝ)*d = 2*(64*d) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  unfold order
  rw [neg_div]
  linarith only [hh]

end
end Landau.Velocity
