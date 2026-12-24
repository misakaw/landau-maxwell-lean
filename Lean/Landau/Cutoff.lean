module

public import Landau.Velocity
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-!
# Smooth radial exhaustion of velocity space

The square radius, rather than the Euclidean norm, is used at the origin.
The parameter n corresponds to a cutoff radius of order √(n+1).
-/

namespace Landau.Velocity
open Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ}

def r2 (x : Space d) := ∑ i, (x i)^2
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def scale (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
def cut (n : ℕ) (x : Space d) := bump (scale n * r2 x)

theorem smooth_bump : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le (n : ℕ) : scale n ≤ 1 := by
  unfold scale
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold scale
  simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp h)

@[fun_prop] theorem smooth_r2 : ContDiff ℝ ∞ (r2 (d := d)) := by
  unfold r2
  fun_prop

theorem D_r2 (i : Fin d) (x : Space d) : D i r2 x = 2*x i := by
  unfold r2
  rw [D_sum i x _ (fun j (v : Space d) => (v j)^2) (by intros; fun_prop)]
  simp (disch := fun_prop) [D_pow, D_coord]

theorem r2_nonneg (x : Space d) : 0 ≤ r2 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_bound (i : Fin d) (x : Space d) : |x i| ≤ 1 + r2 x := by
  have h : x i ^ 2 ≤ r2 x :=
    Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have ht := sq_nonneg (|x i| - 1/2)
  nlinarith only [h,ht,sq_abs (x i)]

@[fun_prop] theorem smooth_cut (n : ℕ) : ContDiff ℝ ∞ (cut (d := d) n) :=
  smooth_bump.comp (contDiff_const.mul smooth_r2)

theorem D_cut (i : Fin d) (n : ℕ) (x : Space d) :
    D i (cut n) x = deriv (bump : ℝ → ℝ) (scale n*r2 x) * (scale n * (2*x i)) := by
  let u : Space d → ℝ := fun v => scale n * r2 v
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul smooth_r2
  have hc := ((smooth_bump.differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt x
    (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  have hm : D i (cut n) x = deriv (bump : ℝ → ℝ) (u x) * D i u x := by
    change fderiv ℝ ((bump : ℝ → ℝ) ∘ u) x (e i) = _
    rw [hc]
    rfl
  rw [hm]
  unfold u
  rw [D_mul i x contDiff_const smooth_r2, D_const, D_r2, zero_mul, zero_add]

theorem rot_cut (i j : Fin d) (n : ℕ) (x : Space d) : rot i j (cut n) x = 0 := by
  unfold rot
  rw [D_cut, D_cut]
  ring

theorem cut_compact (n : ℕ) : HasCompactSupport (cut (d := d) n) := by
  have hs := scale_pos n
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space d) (1+2/scale n)) ?_
  intro x hx
  have hv : scale n * r2 x ∈ Metric.ball (0:ℝ) bump.rOut := by
    rw [← bump.support_eq]
    exact hx
  have ht : scale n * r2 x < 2 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hs.le (r2_nonneg _))] at hv
    exact hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact (coord_bound i x).trans (add_le_add le_rfl ((le_div_iff₀ hs).mpr
    (by linarith only [ht])))

theorem cut_limit (x : Space d) : Tendsto (fun n => cut n x) atTop (𝓝 1) := by
  have h : Tendsto (fun n => scale n * r2 x) atTop (𝓝 0) := by
    simpa using scale_tendsto.mul_const (r2 x)
  have h₀ : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simpa only [h₀,cut,Function.comp_def] using (smooth_bump.continuous.tendsto 0).comp h

theorem D_cut_limit (i : Fin d) (x : Space d) : Tendsto (fun n => D i (cut n) x) atTop (𝓝 0) := by
  have h : Tendsto (fun n => scale n * r2 x) atTop (𝓝 0) := by
    simpa using scale_tendsto.mul_const (r2 x)
  have hd := ((smooth_bump.continuous_deriv (by simp)).tendsto 0).comp h
  simp only [D_cut]
  simpa only [Function.comp_def,zero_mul,mul_zero] using hd.mul (scale_tendsto.mul_const (2*x i))

theorem D_cut_bound : ∃ C : ℝ, ∀ (i : Fin d) (n : ℕ) (x : Space d), |D i (cut n) x| ≤ C := by
  obtain ⟨C,hC⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (smooth_bump.continuous_deriv (by simp))
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C*6, ?_⟩
  intro i n x
  rw [D_cut, abs_mul]
  have hs := (scale_pos n).le
  by_cases h : deriv (bump : ℝ → ℝ) (scale n * r2 x) = 0
  · rw [h,abs_zero,zero_mul]
    positivity
  have ht : scale n * r2 x ∈ tsupport (bump : ℝ → ℝ) :=
    support_deriv_subset (Function.mem_support.mpr h)
  rw [bump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hs (r2_nonneg _))] at ht
  have ht' : scale n * r2 x ≤ 2 := ht
  apply mul_le_mul _ _ (abs_nonneg _) hp
  · simpa only [Real.norm_eq_abs] using hC (scale n*r2 x)
  · rw [abs_mul, abs_of_nonneg hs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left (coord_bound i x) hs, scale_le n, ht']

end
end Landau.Velocity
