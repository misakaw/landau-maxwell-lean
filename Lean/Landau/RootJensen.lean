module

public import Landau.GaussMoments
public import Landau.Root

@[expose] public section

/-! Conditional Cauchy–Schwarz for a weak derivative of a density root. -/

namespace Landau.Velocity
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {g v : Space d → ℝ}

theorem kernel_mul_integrable (hv : Integrable v) (x : Space d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y => kernel r s x y * v y) := by
  apply hv.bdd_mul (smooth_kernel_right x r s).continuous.aestronglyMeasurable
    (c := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_pos (kernel_pos x y r hs)]
    exact gauss_bound _ hs

theorem kernel_root_mem (hv : MemLp v 2 volume) (x : Space d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    MemLp (fun y => Real.sqrt (kernel r s x y) * v y) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    ((smooth_kernel_right x r s).continuous.sqrt.aestronglyMeasurable.mul
      hv.aestronglyMeasurable)).mpr
  change Integrable (fun y => (Real.sqrt (kernel r s x y) * v y)^2)
  simp only [mul_pow,fun y => Real.sq_sqrt (kernel_pos x y r hs).le]
  exact kernel_mul_integrable hv.integrable_sq x r hs

theorem kernel_cauchy (hg : MemLp g 2 volume) (hv : MemLp v 2 volume)
    (x : Space d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y, kernel r s x y * (g y * v y)) ^ 2 ≤
      (∫ y, kernel r s x y * (g y)^2) * (∫ y, kernel r s x y * (v y)^2) := by
  have ha := kernel_root_mem hg x r hs
  have hb := kernel_root_mem hv x r hs
  have hc := real_inner_mul_inner_self_le (ha.toLp _) (hb.toLp _)
  rw [← pow_two,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    toLp_norm_sq,toLp_norm_sq,← (mean_inner ha hb).value] at hc
  have he (y : Space d) :
      (Real.sqrt (kernel r s x y)*g y)*(Real.sqrt (kernel r s x y)*v y) =
      kernel r s x y * (g y*v y) := by
    rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (kernel_pos x y r hs).le]
  simp only [he,mul_pow,fun y => Real.sq_sqrt (kernel_pos x y r hs).le] at hc
  exact hc

theorem mean_kernel_square (hv : MemLp v 2 volume) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Mean volume (∫ y, v y ^ 2) (fun x => ∫ y, kernel r s x y * (v y)^2) := by
  have hm : Mean volume (∫ y, v y ^ 2) (fun y => v y^2) := ⟨hv.integrable_sq,rfl⟩
  have ht := (hm.shift (mean_gauss d hs) r).marginal
  rw [mul_one] at ht
  exact ht.congr fun x => integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end
end Landau.Velocity
