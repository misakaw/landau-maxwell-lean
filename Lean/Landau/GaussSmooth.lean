module

public import Landau.GaussTerms
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Differentiating a Gaussian convolution against any finite measure. -/

namespace Landau.Velocity
open MeasureTheory Filter Set Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {s : ℝ} {f : Space d → ℝ} (i j : Fin d)
  (x : Space d) (r : ℝ) (μ : Measure (Space d)) [IsFiniteMeasure μ]

theorem expand_direction (v : Space d) : ∑ i, v i • e i = v := by
  ext k
  simp [Finset.sum_apply,e]

theorem fderiv_apply_sum (f : Space d → ℝ) (v : Space d) :
    fderiv ℝ f x v = ∑ i, v i * D i f x := by
  conv_lhs => rw [← expand_direction v]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,D]

def average (μ : Measure (Space d)) (r : ℝ) (f : Space d → ℝ) (x : Space d) :=
  ∫ y, f (x-r • y) ∂μ

namespace GaussTerm
variable (h : GaussTerm f)
include h

theorem fderiv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  choose B hp hB using (fun i => (h.partialD i).bounded)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
  refine ⟨_,hn,fun x => ContinuousLinearMap.opNorm_le_bound _ hn fun v => ?_⟩
  rw [fderiv_apply_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_comm]
  exact mul_le_mul (hB i x) (norm_le_pi_norm v i) (norm_nonneg _) (hp i)

theorem fderiv_integrable :
    Integrable (fun y => fderiv ℝ f (x-r • y)) μ := by
  obtain ⟨C,_,hC⟩ := h.fderiv_bound
  exact (integrable_const C).mono' ((h.smooth.continuous_fderiv (by simp)).comp
    (show Continuous (fun y => x-r • y) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun _ => hC _)

theorem hasFDerivAt_average : HasFDerivAt (average μ r f)
    (∫ y, fderiv ℝ f (x-r • y) ∂μ) x := by
  obtain ⟨C,_,hC⟩ := h.fderiv_bound
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (s := univ) (F := fun z y => f (z-r • y))
    (F' := fun z y => fderiv ℝ f (z-r • y)) (bound := fun _ => C)
    univ_mem (Eventually.of_forall fun z => (h.affine_integrable μ z r).aestronglyMeasurable)
    (h.affine_integrable μ x r) (h.fderiv_integrable x r μ).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ => hC _) (integrable_const _) ?_
  refine ae_of_all _ fun y z _ => ?_
  have hc : HasFDerivAt (fun w => w-r • y) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).sub_const _
  exact ((h.smooth.differentiable (by simp) (z-r • y)).hasFDerivAt.comp z hc)

theorem D_average : D i (average μ r f) = average μ r (D i f) := by
  funext x
  unfold D
  rw [(h.hasFDerivAt_average x r μ).fderiv,
    ContinuousLinearMap.integral_apply (h.fderiv_integrable x r μ)]
  rfl

theorem smooth_average : ContDiff ℝ ∞ (average μ r f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (average μ r f) from
      fun x => (h.hasFDerivAt_average x r μ).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (h.hasFDerivAt_average x r μ).differentiableAt,by simp,?_⟩
    intro v
    simp_rw [fderiv_apply_sum]
    apply ContDiff.sum
    intro i _
    rw [h.D_average i r μ]
    exact contDiff_const.mul (ih (h.partialD i))

end GaussTerm

@[fun_prop] theorem smooth_mix (hs : 0 < s) : ContDiff ℝ ∞ (mix μ r s) :=
  (GaussTerm.normal hs).smooth_average r μ

theorem D_mix (hs : 0 < s) :
    D i (mix μ r s) x = ∫ y, D i (fun z => kernel r s z y) x ∂μ := by
  change D i (average μ r (gauss s)) x = _
  rw [(GaussTerm.normal hs).D_average i r μ]
  unfold average kernel
  simp_rw [fun y : Space d => D_translate i x (r • y) (smooth_gauss s)]

theorem DD_mix (hs : 0 < s) :
    D i (D j (mix μ r s)) x = ∫ y, D i (D j (fun z => kernel r s z y)) x ∂μ := by
  change D i (D j (average μ r (gauss s))) x = _
  rw [(GaussTerm.normal hs).D_average j r μ,
    ((GaussTerm.normal hs).partialD j).D_average i r μ]
  unfold average kernel
  have he (y : Space d) : D j (fun z => gauss s (z-r • y)) =
      fun z => D j (gauss s) (z-r • y) := funext fun z => D_translate j z _ (smooth_gauss s)
  simp_rw [he,fun y : Space d => D_translate i x (r • y) (smooth_D j (smooth_gauss s))]

end
end Landau.Velocity
