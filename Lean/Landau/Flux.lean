module

public import Landau.Cutoff

@[expose] public section

/-!
# Divergences with a common radial cutoff

The limit of each cut-off integral can vanish even if the corresponding
derivative is not integrable globally. We combine the derivatives first,
and use global integrability only for the combined expression. This is
important in the identities involving the mixed third derivatives.
-/

namespace Landau.Velocity
open Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {f g : Space d → ℝ}

def truncated (f : Space d → ℝ) (n : ℕ) := ∫ x, cut n x * f x

structure Vanishes (f : Space d → ℝ) : Prop where
  cont : Continuous f
  tend : Tendsto (truncated f) atTop (𝓝 0)

theorem cut_integrable (n : ℕ) (h : Continuous f) :
    Integrable (fun x => cut n x * f x) :=
  ((smooth_cut n).continuous.mul h).integrable_of_hasCompactSupport
    ((cut_compact n).mul_right (f' := f))

theorem truncated_parts (i : Fin d) (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    truncated (D i f) n = -∫ x, D i (cut n) x * f x := by
  have hd : HasCompactSupport (D i (cut n)) := (cut_compact n).fderiv_apply ℝ (e i)
  have hi : Integrable (fun x => D i (cut n) x * f x) :=
    ((smooth_D i (smooth_cut n)).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (hd.mul_right (f' := f))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := cut n) (g := f) (v := e i) hi (cut_integrable n (smooth_D i hf).continuous)
    (cut_integrable n hf.continuous) (fun x _ => (smooth_cut n).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)

theorem truncated_tendsto (hf : Integrable f) :
    Tendsto (truncated f) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (F := fun n x => cut n x * f x)
    (fun x => ‖f x‖) (fun n => (smooth_cut n).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hf.norm
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (cut n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg bump.nonneg).le.trans bump.le_one)
  · exact ae_of_all _ fun x => by simpa using (cut_limit x).mul_const (f x)

theorem Vanishes.integral_zero (h : Vanishes f) (hi : Integrable f) : (∫ x, f x) = 0 :=
  tendsto_nhds_unique (truncated_tendsto hi) h.tend

theorem Vanishes.congr (h : Vanishes f) (he : ∀ x, f x = g x) : Vanishes g :=
  (funext he : f = g) ▸ h

theorem Vanishes.add (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, ?_⟩
  have ht := hf.tend.add hg.tend
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold truncated
  simp only [mul_add]
  exact (integral_add (cut_integrable n hf.cont) (cut_integrable n hg.cont)).symm

theorem Vanishes.sub (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun x => f x - g x) := by
  refine ⟨hf.cont.sub hg.cont, ?_⟩
  have ht := hf.tend.sub hg.tend
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold truncated
  simp only [mul_sub]
  exact (integral_sub (cut_integrable n hf.cont) (cut_integrable n hg.cont)).symm

theorem Vanishes.const_mul (a : ℝ) (hf : Vanishes f) : Vanishes (fun x => a*f x) := by
  refine ⟨continuous_const.mul hf.cont, ?_⟩
  have ht := hf.tend.const_mul a
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold truncated
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)

theorem Vanishes.sum {ι : Type*} {s : Finset ι} {F : ι → Space d → ℝ}
    (hf : ∀ i ∈ s, Vanishes (F i)) : Vanishes (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, by unfold truncated; simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Cartesian derivatives require the flux itself, but not its derivative, to be integrable. -/
theorem vanish_D (i : Fin d) (hf : ContDiff ℝ ∞ f) (hi : Integrable f) :
    Vanishes (D i f) := by
  refine ⟨(smooth_D i hf).continuous, ?_⟩
  obtain ⟨C,hC⟩ := D_cut_bound (d := d)
  have hz : Tendsto (fun n => ∫ x, D i (cut n) x * f x) atTop (𝓝 (∫ _ : Space d, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C*‖f x‖) (fun n =>
      (smooth_D i (smooth_cut n)).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (hi.norm.const_mul C) ?_ ?_
    · refine fun n => ae_of_all _ fun x => ?_
      rw [norm_mul,Real.norm_eq_abs (D i (cut n) x)]
      exact mul_le_mul_of_nonneg_right (hC i n x) (norm_nonneg _)
    · exact ae_of_all _ fun x => by simpa using (D_cut_limit i x).mul_const (f x)
  rw [integral_zero] at hz
  have ht := hz.neg
  rw [neg_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (truncated_parts i n hf).symm)

/-- Rotation fields annihilate the cutoff, without a growth assumption on the flux. -/
theorem truncated_rotation (i j : Fin d) (n : ℕ) (hf : ContDiff ℝ ∞ f) :
    truncated (rot i j f) n = 0 := by
  have h₁ : ContDiff ℝ ∞ (fun x => x i * f x) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x => x j * f x) := by fun_prop
  have he : rot i j f = fun x => D j (fun v => v i*f v) x - D i (fun v => v j*f v) x := by
    funext x
    simp (disch := fun_prop) only [D_mul, D_coord, rot]
    simp only [eq_comm (a := j) (b := i)]
    ring
  rw [he]
  have he' (u v : Space d → ℝ) (hu : Continuous u) (hv : Continuous v) :
      truncated (fun x => u x - v x) n = truncated u n - truncated v n := by
    unfold truncated
    simp only [mul_sub]
    exact integral_sub (cut_integrable n hu) (cut_integrable n hv)
  rw [he' _ _ (smooth_D j h₁).continuous (smooth_D i h₂).continuous,
    truncated_parts j n h₁, truncated_parts i n h₂, sub_eq_zero]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [D_cut, D_cut]
  ring

theorem vanish_rot (i j : Fin d) (hf : ContDiff ℝ ∞ f) : Vanishes (rot i j f) :=
  ⟨(smooth_rot i j hf).continuous,
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (truncated_rotation i j n hf).symm)⟩

end
end Landau.Velocity
