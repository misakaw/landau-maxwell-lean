module

public import Landau.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# Centred isotropic Gaussian kernels on velocity space

The variable s denotes the variance in one direction, after rescaling.
For the normalization in the paper one takes r = 1 / √(1 + ε) and
s = ε / (1 + ε). Thus kernel r s x y is the density in x of r y + Z.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ}

def gauss (s : ℝ) (x : Space d) :=
  (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d * Real.exp (-(r2 x)/(2*s))
def kernel (r s : ℝ) (x y : Space d) := gauss s (x - r • y)
def mix (μ : Measure (Space d)) (r s : ℝ) (x : Space d) :=
  ∫ y, kernel r s x y ∂μ

variable (i j : Fin d) (x y : Space d) (r : ℝ) {s : ℝ}

theorem gauss_pos (hs : 0 < s) : 0 < gauss s x := by unfold gauss; positivity
theorem kernel_pos (hs : 0 < s) : 0 < kernel r s x y := gauss_pos _ hs

@[fun_prop] theorem smooth_gauss (s : ℝ) : ContDiff ℝ ∞ (gauss (d := d) s) := by
  unfold gauss
  simp only [div_eq_mul_inv]
  fun_prop

@[fun_prop] theorem smooth_kernel_left (s : ℝ) :
    ContDiff ℝ ∞ (fun x => kernel r s x y) := by unfold kernel; fun_prop

@[fun_prop] theorem smooth_kernel_right (s : ℝ) :
    ContDiff ℝ ∞ (kernel r s x) := by unfold kernel; fun_prop

theorem gauss_bound (hs : 0 < s) :
    gauss s x ≤ (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d := by
  unfold gauss
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r2_nonneg _)) (by positivity)

theorem integral_gauss (d : ℕ) (hs : 0 < s) :
    (∫ x : Space d, gauss s x) = 1 := by
  let a := (2*s)⁻¹
  have he : (fun x : Space d => Real.exp (-(r2 x)/(2*s))) =
      fun x => ∏ i, Real.exp (-a * (x i)^2) := by
    funext x
    rw [← Real.exp_sum,← Finset.mul_sum]
    congr 1
    unfold r2 a
    ring
  unfold gauss
  rw [integral_const_mul,he,integral_fintype_prod_volume_eq_pow
    (fun y : ℝ => Real.exp (-a * y^2)),integral_gaussian,Fintype.card_fin]
  unfold a
  rw [div_inv_eq_mul,← mul_pow,inv_mul_cancel₀ (by positivity),one_pow]

theorem integrable_gauss (d : ℕ) (hs : 0 < s) :
    Integrable (gauss (d := d) s) :=
  by
    by_contra hn
    have hh := integral_undef hn
    rw [integral_gauss d hs] at hh
    exact one_ne_zero hh

theorem integral_kernel (hs : 0 < s) : (∫ x, kernel r s x y) = 1 :=
  (integral_sub_right_eq_self (gauss s) (r • y)).trans (integral_gauss d hs)

theorem integrable_kernel (hs : 0 < s) : Integrable (fun x => kernel r s x y) :=
  by
    by_contra hn
    have hh := integral_undef hn
    rw [integral_kernel y r hs] at hh
    exact one_ne_zero hh

theorem integrable_kernel_right (μ : Measure (Space d)) [IsFiniteMeasure μ] (hs : 0 < s) :
    Integrable (kernel r s x) μ := by
  apply (integrable_const ((Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d)).mono'
    (smooth_kernel_right x r s).continuous.aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_pos (kernel_pos _ _ _ hs)]
    exact gauss_bound _ hs

theorem mix_pos (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hs : 0 < s) :
    0 < mix μ r s x := by
  unfold mix
  rw [integral_pos_iff_support_of_nonneg (fun _ => (kernel_pos _ _ _ hs).le)
    (integrable_kernel_right x r μ hs)]
  have hu : Function.support (kernel r s x) = univ :=
    eq_univ_of_forall fun y => (kernel_pos _ _ _ hs).ne'
  simp [hu]

theorem D_gauss (s : ℝ) : D i (gauss s) x = -(x i)/s * gauss s x := by
  have he : gauss (d := d) s = fun y =>
      (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d * Real.exp ((-(2*s)⁻¹)*r2 y) := by
    funext y
    unfold gauss
    ring_nf
  rw [he,D_mul i x contDiff_const (by fun_prop),D_const,D_exp i x (by fun_prop),
    D_mul i x contDiff_const smooth_r2,D_const,D_r2]
  simp only [mul_inv_rev]
  ring

theorem D_affine {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    D i (fun z => f (x+r • z)) y = r * D i f (x+r • y) := by
  have h : HasFDerivAt (fun z => x+r • z) (r • ContinuousLinearMap.id ℝ _) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x
  have h₀ := (hf.differentiable (by simp) (x+r • y)).hasFDerivAt
  change fderiv ℝ (f ∘ (fun z => x+r • z)) y (e i) = _
  rw [(h₀.comp y h).fderiv]
  change fderiv ℝ f (x+r • y) (r • e i) = _
  rw [map_smul]
  rfl

theorem D_translate {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) :
    D i (fun z => f (z-y)) x = D i f (x-y) := by
  have h : HasFDerivAt (fun z => z-y) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have h₀ := (hf.differentiable (by simp) (x-y)).hasFDerivAt
  change fderiv ℝ (f ∘ (fun z => z-y)) x (e i) = _
  rw [(h₀.comp x h).fderiv]
  rfl

theorem D_kernel_left (s : ℝ) :
    D i (fun z => kernel r s z y) x = -(x i-r*y i)/s * kernel r s x y := by
  unfold kernel
  rw [D_translate i x _ (smooth_gauss _),D_gauss]
  rfl

theorem D_kernel_right (s : ℝ) :
    D i (kernel r s x) y = -r * D i (fun z => kernel r s z y) x := by
  unfold kernel
  have he : (fun z => gauss s (x-r • z)) = fun z => gauss s (x+(-r) • z) := by
    funext z
    rw [neg_smul,sub_eq_add_neg]
  rw [he,D_affine i x y _ (smooth_gauss _),D_translate i x _ (smooth_gauss _),neg_smul,
    sub_eq_add_neg]

theorem rot_kernel (s : ℝ) :
    rot i j (kernel r s x) y = -rot i j (fun z => kernel r s z y) x := by
  unfold rot
  rw [D_kernel_right,D_kernel_right,D_kernel_left,D_kernel_left]
  ring

end
end Landau.Velocity
