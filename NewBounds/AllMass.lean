module

public import NewBounds.Anisotropic

@[expose] public section

namespace Landau.Paper
open MeasureTheory Velocity.Improved Velocity.Gap
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m : ℝ}

/-- A single normalization works for every time interval and every split point.
H is computed from the normalized covariance at the terminal time.
No normalization of the input data occurs among the assumptions. -/
theorem covariance_comparison (hd : 2 ≤ d) (h : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) :
    ∃ P : Velocity.Similarity d,
    let g := P.densityFlow m⁻¹ (Velocity.JQHL.positivePart f)
    Velocity.Standard (Velocity.densityPath g 0) ∧ Velocity.DensitySolution g ∧
    ∀ s c t : ℝ, 0 ≤ s → s < t → s ≤ c → c ≤ t →
      let C := bound d
      let R := fraction C (scaled m (f s))
      let H := Velocity.imbalance (Velocity.diffusivity (Velocity.densityPath g (m*t)))
      fraction C (scaled m (f t)) + charge C (m*s) (m*c) (m*t) R H ≤
        Real.exp (-2*m*(t-s))*R := by
  have hv := (solution_iff hd).mp h
  have hi : (∫ v, f 0 v) = m := (integral_congr_ae h.initial).trans hmass
  have hden := hv.asDensity (by rw [hi]; exact hm)
  have he (t : ℝ) (ht : 0 ≤ t) : Velocity.JQHL.positivePart f t =ᵐ[volume] f t :=
    (hv.slices t ht).ae
  have hm' : Velocity.initialMass (Velocity.JQHL.positivePart f) = m := by
    rw [Velocity.initialMass,Velocity.densityMeasure_congr (he 0 le_rfl)]
    exact hv.initial_mass.trans hmass
  obtain ⟨P,hP,h₀⟩ := hden.normalize
  rw [hm'] at hP h₀
  refine ⟨P,h₀,hP,?_⟩
  intro s c t hs hst hsc hct
  have heq (z : ℝ) (hz : 0 ≤ z) :
      Velocity.closedD (P.densityFlow m⁻¹ (Velocity.JQHL.positivePart f) (m*z)) =
        scaled m (f z) := by
    have hx := hden.at_scaled_time P hz
    rw [hm',Velocity.closedD_congr (he z hz)] at hx
    rw [scaled,production_eq (h.slices z hz)]
    change _ = Velocity.perMass m (f z)
    rw [Velocity.perMass_eq _ hm]
    exact hx
  have ht := Velocity.Gap.normalized hP h₀ (mul_nonneg hm.le hs)
    (mul_lt_mul_of_pos_left hst hm) (mul_le_mul_of_nonneg_left hsc hm.le)
    (mul_le_mul_of_nonneg_left hct hm.le)
  dsimp only at ht ⊢
  rw [heq s hs,heq t (hs.trans hst.le)] at ht
  rw [show -2*m*(t-s) = -2*(m*t-m*s) by ring]
  exact ht

end
end Landau.Paper
