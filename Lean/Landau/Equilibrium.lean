module

public import Landau.Isotropic

@[expose] public section

/-! The Gaussian attains zero dissipation. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {ρ : Space d → ℝ}

def equilibriumGradient (ρ : Space d → ℝ) : VectorField d :=
  fun x i => (-1/2) * velocityRoot ρ i x

theorem equilibrium_spin (ρ : Space d → ℝ) (i j : Fin d) :
    fieldComponent (equilibriumGradient ρ) (.inr (i,j)) = 0 := by
  funext x
  simp only [fieldComponent,channelField,skewField,equilibriumGradient,velocityRoot,Pi.zero_apply]
  ring

theorem equilibrium_gap (h : Isotropic (densityMeasure ρ)) :
    gapSum ρ (equilibriumGradient ρ) = 0 := by
  have hd (i : Fin d) : defect ρ (equilibriumGradient ρ) i = 0 := by
    have he (x : Space d) : residual ρ (equilibriumGradient ρ) i x = 0 := by
      unfold residual equilibriumGradient
      ring
    simp [defect,he]
  simp [gapSum,gapTerm,hd,h.unit,gapRotation,half,componentEnergy,equilibrium_spin]

theorem equilibrium_mem (h : Density ρ) (h₂ : SecondMoments (densityMeasure ρ)) (c : Channel d) :
    MemLp (fieldComponent (equilibriumGradient ρ) c) 2 volume := by
  rcases c with i|⟨i,j⟩
  · exact (h.velocity_mem h₂ i).const_mul (-1/2)
  · rw [equilibrium_spin]
    exact MemLp.zero

theorem gaussian_gradient (d : ℕ) :
    WeakGradient (sqrtDensity (gauss (d := d) 1)) (equilibriumGradient (gauss 1)) := by
  have hp (x : Space d) : 0 < gauss 1 x := gauss_pos x zero_lt_one
  have hs : ContDiff ℝ ∞ (sqrtDensity (gauss (d := d) 1)) :=
    (smooth_gauss _).sqrt fun x => (hp x).ne'
  refine (smooth_weak_gradient hs).congr .rfl fun i => ae_of_all _ fun x => ?_
  have he := root_derivative (smooth_gauss _) hp i x
  rw [D_gauss,div_one] at he
  have hroot : 0 < sqrtDensity (gauss 1) x := Real.sqrt_pos.mpr (hp x)
  have hr : (sqrtDensity (gauss 1) x)^2 = gauss 1 x := Real.sq_sqrt (hp x).le
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) hroot).ne'
  unfold gradientOf equilibriumGradient velocityRoot
  rw [he]
  linear_combination x i * hr

theorem closedD_gauss (hd : 2 ≤ d) : closedD (gauss (d := d) 1) = 0 := by
  have h := gauss_density d zero_lt_one
  have hi := gauss_isotropic d
  rw [h.closedD_gap hi.toStandard hd (gaussian_gradient d)
    (equilibrium_mem h hi.toSecondMoments),equilibrium_gap hi,ENNReal.ofReal_zero]

theorem Density.normal_zero_iff (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) : closedD ρ = 0 ↔ ρ =ᵐ[volume] gauss 1 :=
  ⟨h.gaussian_of_zero hs hd,fun he => (closedD_congr he).trans (closedD_gauss hd)⟩

end
end Landau.Velocity
