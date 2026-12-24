module

public import Landau.ZeroGradient
public import Landau.SquareGap

@[expose] public section

/-! Equality in the lower bound forces the normalized Maxwellian. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {ρ σ u w : Space d → ℝ} {G H : VectorField d}

theorem WeakGradient.congr (h : WeakGradient u G)
    (hu : u =ᵐ[volume] w) (hg : ∀ i, ∀ᵐ x, G x i = H x i) :
    WeakGradient w H := by
  refine ⟨fun i => (h.locally i).congr (hg i),?_⟩
  intro i φ hφ hc
  calc
    _ = ∫ x, G x i * φ x := integral_congr_ae ((hg i).mono fun x hx => by simp only [hx])
    _ = _ := h.parts i φ hφ hc
    _ = _ := congrArg Neg.neg (integral_congr_ae (hu.mono fun x hx => by simp only [hx]))

theorem densityMeasure_congr (he : ρ =ᵐ[volume] σ) :
    densityMeasure ρ = densityMeasure σ :=
  withDensity_congr_ae (he.mono fun _ hx => congrArg _ hx)

theorem closedF_congr (he : ρ =ᵐ[volume] σ) : closedF ρ = closedF σ := by
  have hu : sqrtDensity ρ =ᵐ[volume] sqrtDensity σ := he.mono fun _ hx => congrArg Real.sqrt hx
  have hw (G : VectorField d) :
      WeakGradient (sqrtDensity ρ) G = WeakGradient (sqrtDensity σ) G :=
    propext ⟨fun h => h.congr hu (fun _ => .of_forall fun _ => rfl),
      fun h => h.congr hu.symm (fun _ => .of_forall fun _ => rfl)⟩
  unfold closedF
  rw [densityMeasure_congr he]
  exact congrArg (fun z : ℝ≥0∞ => 4*z) (iInf_congr fun G => by rw [hw G])

theorem closedD_congr (he : ρ =ᵐ[volume] σ) : closedD ρ = closedD σ := by
  rw [closedD,closedD,closedF_congr he,densityMeasure_congr he]

def integratingFactor (x : Space d) := Real.exp ((1/2)*r2 x)

theorem integratingFactor_smooth : ContDiff ℝ ∞ (integratingFactor (d := d)) :=
  (contDiff_const.mul smooth_r2).exp

theorem D_integratingFactor (i : Fin d) (x : Space d) :
    D i integratingFactor x = integratingFactor x * x i := by
  unfold integratingFactor
  rw [D_exp i x (contDiff_const.mul smooth_r2),D_mul i x contDiff_const smooth_r2,D_const,D_r2]
  ring

theorem Density.zero_gradient_weighted (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) (hz : closedD ρ = 0) :
    WeakGradient (fun x => ρ x * integratingFactor x) 0 := by
  obtain ⟨G,hg,hm,he⟩ := h.zero_residual hs hd hz
  have hw := (h.weak_square hg (fun i => hm (.inl i))).mul_smooth
    h.integrable.locallyIntegrable integratingFactor_smooth
  refine hw.congr .rfl ?_
  intro i
  filter_upwards [he i] with x hx
  simp only [Pi.zero_apply,D_integratingFactor]
  have hg2 : sqrtDensity ρ x ^ 2 = ρ x := Real.sq_sqrt (h.nonneg x)
  linear_combination sqrtDensity ρ x * integratingFactor x * hx - x i * integratingFactor x * hg2

theorem Density.gaussian_of_zero (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hd : 2 ≤ d) (hz : closedD ρ = 0) :
    ρ =ᵐ[volume] gauss 1 := by
  obtain ⟨c,hc⟩ := (h.zero_gradient_weighted hs hd hz).zero_constant
    (h.integrable.locallyIntegrable.mul_continuous integratingFactor_smooth.continuous)
  let a := (Real.sqrt (Real.pi * (2*(1:ℝ))))⁻¹ ^ d
  have ha : a ≠ 0 := by unfold a; positivity
  have he : (fun x => a * ρ x) =ᵐ[volume] fun x => c * gauss 1 x := by
    filter_upwards [hc] with x hx
    change ρ x * Real.exp ((1/2) * r2 x) = c at hx
    change a * ρ x = c * (a * Real.exp (-(r2 x)/(2*1)))
    rw [← hx,show -(r2 x)/(2*1) = -((1/2)*r2 x) by ring,Real.exp_neg]
    have hp := Real.exp_pos ((1/2)*r2 x)
    field_simp
  have hh := integral_congr_ae he
  rw [integral_const_mul,integral_const_mul,← h.mass_eq,hs.mass_one,
    integral_gauss d zero_lt_one,mul_one,mul_one] at hh
  filter_upwards [he] with x hx
  rw [← hh] at hx
  exact mul_left_cancel₀ ha hx

end
end Landau.Velocity
