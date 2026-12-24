module

public import Landau.ClosedLimit
public import Landau.RootJensen
public import Landau.Similarity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# The Gaussian smoothing operator on L¹

We use Lebesgue integrals of real functions first. This lets us compare
two densities of different total mass and approximate them by continuous
compactly supported nonnegative functions.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ρ σ : Space d → ℝ} {r s : ℝ}

theorem Density.integral_formula (h : Density ρ) (F : Space d → ℝ) :
    (∫ x, F x ∂densityMeasure ρ) = ∫ x, ρ x * F x := by
  rw [densityMeasure,integral_withDensity_eq_integral_toReal_smul₀
    h.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul]

def gaussianOp (ρ : Space d → ℝ) (r s : ℝ) (x : Space d) :=
  ∫ y, kernel r s x y * ρ y

theorem Density.mix_op (h : Density ρ) (r s : ℝ) :
    mix (densityMeasure ρ) r s = gaussianOp ρ r s := by
  funext x
  rw [mix,h.integral_formula,gaussianOp]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem mean_op (h : Integrable ρ) (r : ℝ) (hs : 0 < s) :
    Mean volume (∫ y, ρ y) (gaussianOp ρ r s) := by
  have hm : Mean volume (∫ y, ρ y) ρ := ⟨h,rfl⟩
  have hk := (hm.shift (mean_gauss d hs) r).marginal
  rw [mul_one] at hk
  exact hk.congr fun x => integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem op_nonneg (h : ∀ x, 0 ≤ ρ x) (r : ℝ) (hs : 0 < s) (x : Space d) :
    0 ≤ gaussianOp ρ r s x :=
  integral_nonneg fun y => mul_nonneg (kernel_pos x y r hs).le (h y)

theorem op_contraction (h : Integrable ρ) (h' : Integrable σ) (r : ℝ) (hs : 0 < s) :
    (∫ x, |gaussianOp ρ r s x - gaussianOp σ r s x|) ≤ ∫ x, |ρ x - σ x| := by
  have hi : Integrable (fun x => |ρ x - σ x|) := (h.sub h').abs
  have ht := mean_op hi r hs
  rw [← ht.value]
  apply integral_mono (((mean_op h r hs).integrable.sub
    (mean_op h' r hs).integrable).abs) ht.integrable
  intro x
  change |gaussianOp ρ r s x - gaussianOp σ r s x| ≤ gaussianOp _ r s x
  rw [gaussianOp,gaussianOp,gaussianOp,← integral_sub (kernel_mul_integrable h x r hs)
    (kernel_mul_integrable h' x r hs)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp_rw [← mul_sub,abs_mul,fun y => abs_of_pos (kernel_pos x y r hs)]

theorem integral_dilate (F : Space d → ℝ) (hr : 0 < r) :
    (∫ x, F (r • x)) = (r^d)⁻¹ * ∫ x, F x := by
  rw [Measure.integral_comp_smul volume F r,Module.finrank_pi,Fintype.card_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr _)),smul_eq_mul]

theorem op_image (ρ : Space d → ℝ) (hr : 0 < r) (s : ℝ) (x : Space d) :
    gaussianOp ρ r s x = (r^d)⁻¹ * ∫ z, gauss s z * ρ (r⁻¹ • (x - z)) := by
  rw [← integral_sub_left_eq_self _ volume x,← integral_dilate _ hr]
  simp only [sub_sub_cancel,inv_smul_smul₀ hr.ne']
  rfl

theorem gauss_dilate (hs : 0 < s) (x : Space d) :
    gauss s (Real.sqrt s • x) = (Real.sqrt s ^ d)⁻¹ * gauss 1 x := by
  rw [gauss,gauss,r2_smul,Real.sq_sqrt hs.le,mul_one,
    show -(s*r2 x)/(2*s) = -r2 x / 2 by field_simp,
    show Real.pi * (2*s) = s*(Real.pi*2) by ring, Real.sqrt_mul hs.le,
    mul_inv,mul_pow,← inv_pow,mul_assoc]

theorem gaussian_substitution (hs : 0 < s) (F : Space d → ℝ) :
    (∫ z, gauss s z * F z) = ∫ y, gauss 1 y * F (Real.sqrt s • y) := by
  have ht := integral_dilate (fun z => gauss s z * F z) (Real.sqrt_pos.mpr hs)
  simp_rw [gauss_dilate hs,mul_assoc,integral_const_mul] at ht
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d (Real.sqrt_pos.mpr hs).ne')) ht.symm

theorem op_scaled (ρ : Space d → ℝ) (hr : 0 < r) (hs : 0 < s) (x : Space d) :
    gaussianOp ρ r s x = (r^d)⁻¹ *
      ∫ y, gauss 1 y * ρ (r⁻¹ • (x - Real.sqrt s • y)) := by
  rw [op_image ρ hr,gaussian_substitution hs]

end
end Landau.Velocity
