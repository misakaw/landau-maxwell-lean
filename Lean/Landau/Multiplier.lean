module

public import Landau.SourceIntegral

@[expose] public section

/-!
# Cutoff errors for the forward generator

The second derivatives of the dilated cutoff can be bounded by scaling a
single compactly supported function. The dilation vector field commutes
with this scaling, and rotations annihilate every cutoff exactly.
-/

namespace Landau.Velocity
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {d : ℕ} {f : Space d → ℝ} (i : Fin d) (x : Space d) (n : ℕ)

def shrink (n : ℕ) := Real.sqrt (scale n)

theorem shrink_sq : shrink n ^ 2 = scale n := Real.sq_sqrt (scale_pos n).le
theorem shrink_limit : Tendsto shrink atTop (𝓝 0) := by
  unfold shrink
  simpa only [Real.sqrt_zero] using scale_tendsto.sqrt

theorem cut_dilation : cut n x = cut 0 (shrink n • x) := by
  have h : r2 (shrink n • x) = scale n * r2 x := by
    simp only [r2,Pi.smul_apply,smul_eq_mul,mul_pow,shrink_sq,Finset.mul_sum]
  unfold cut
  rw [h,show scale 0 = 1 by norm_num [scale],one_mul]

theorem D_dilation (r : ℝ) (hf : ContDiff ℝ ∞ f) :
    D i (fun y => f (r • y)) x = r * D i f (r • x) := by
  let A : Space d →L[ℝ] Space d := r • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (f ∘ A) x (e i) = _
  rw [fderiv_comp x (hf.differentiable (by simp) _) A.differentiableAt,A.hasFDerivAt.fderiv]
  change fderiv ℝ f (r • x) (r • e i) = _
  rw [map_smul]
  rfl

theorem DD_cut : D i (D i (cut n)) x = scale n * D i (D i (cut 0)) (shrink n • x) := by
  have he : D i (cut n) = fun y => shrink n * D i (cut 0) (shrink n • y) := by
    rw [show cut n = fun y : Space d => cut 0 (shrink n • y) from funext fun y => cut_dilation y n]
    exact funext fun y => D_dilation i y _ (smooth_cut 0)
  have hs : ContDiff ℝ ∞ (fun y => D i (cut 0) (shrink n • y)) :=
    by fun_prop
  rw [he,D_mul i x contDiff_const hs,D_const,D_dilation i x (shrink n) (smooth_D i (smooth_cut 0)),
    zero_mul,zero_add,← mul_assoc,← pow_two,shrink_sq]

theorem euler_cut : euler (cut n) x = euler (cut 0) (shrink n • x) := by
  unfold euler
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show cut n = fun y : Space d => cut 0 (shrink n • y) from funext fun y => cut_dilation y n,
    D_dilation j x _ (smooth_cut 0)]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem euler_compact (hf : HasCompactSupport f) : HasCompactSupport (euler f) := by
  apply hf.mono'
  intro y hy
  by_contra hc
  apply Function.mem_support.mp hy
  refine Finset.sum_eq_zero fun k _ => ?_
  have hv : fderiv ℝ f y = 0 := by
    by_contra hn
    exact hc (tsupport_fderiv_subset ℝ
      (subset_tsupport _ (Function.mem_support.mpr hn)))
  simp [D,hv]

def multiplier (M : Fin d → ℝ) (n : ℕ) (x : Space d) :=
  (∑ i, M i * D i (D i (cut n)) x) - euler (cut n) x

theorem multiplier_limit (M : Fin d → ℝ) :
    Tendsto (fun n => multiplier M n x) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => shrink n • x) atTop (𝓝 (0:Space d)) := by
    simpa using shrink_limit.smul_const x
  have hg (k : Fin d) : Tendsto (fun n => M k * D k (D k (cut n)) x) atTop (𝓝 0) := by
    have hu := ((smooth_D k (smooth_D k (smooth_cut 0))).continuous.tendsto 0).comp ht
    have hm := (scale_tendsto.mul hu).const_mul (M k)
    rw [zero_mul,mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun n => congrArg (M k * ·) (DD_cut k x n).symm)
  have hh := tendsto_finsetSum Finset.univ (fun k _ => hg k)
  have he := ((smooth_euler (smooth_cut 0)).continuous.tendsto 0).comp ht
  have h₀ : euler (cut 0) (0:Space d) = 0 := by simp [euler]
  have hl := hh.sub he
  rw [h₀,sub_zero,Finset.sum_const_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply,multiplier]
  rw [euler_cut x n]

theorem multiplier_bound (d : ℕ) :
    ∃ C : ℝ, ∀ M : Fin d → ℝ, (∀ i, 0 ≤ M i) → (∑ i, M i = (d:ℝ)) →
      ∀ n x, |multiplier M n x| ≤ C := by
  have hb (k : Fin d) : ∃ b : ℝ, ∀ x, ‖D k (D k (cut 0)) x‖ ≤ b :=
    (((cut_compact 0).fderiv_apply ℝ (e k)).fderiv_apply ℝ (e k)).exists_bound_of_continuous
      (smooth_D k (smooth_D k (smooth_cut 0))).continuous
  choose B hB using hb
  have hpos (k : Fin d) : 0 ≤ B k := (norm_nonneg _).trans (hB k 0)
  obtain ⟨c,hc⟩ := (euler_compact (cut_compact (d := d) 0)).exists_bound_of_continuous
    (smooth_euler (smooth_cut 0)).continuous
  refine ⟨(d:ℝ)*(∑ k, B k)+c, fun M hp hm n x => ?_⟩
  unfold multiplier
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (k : Fin d) : |D k (D k (cut n)) x| ≤ ∑ k, B k := by
      rw [DD_cut,abs_mul,abs_of_pos (scale_pos n)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (scale_le n)).trans ?_
      rw [← Real.norm_eq_abs]
      exact (hB k _).trans (Finset.single_le_sum (fun l _ => hpos l) (Finset.mem_univ k))
    calc
      _ ≤ ∑ k, M k * ∑ l, B l := Finset.sum_le_sum fun k _ => by
        rw [abs_mul,abs_of_nonneg (hp k)]
        exact mul_le_mul_of_nonneg_left (hh k) (hp k)
      _ = _ := by rw [← Finset.sum_mul,hm]
  · rw [euler_cut,← Real.norm_eq_abs]
    exact hc _

end
end Landau.Velocity
