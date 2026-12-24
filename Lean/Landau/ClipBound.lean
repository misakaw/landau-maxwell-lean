module

public import Landau.Clip

@[expose] public section

/-! Uniform bounds and convergence for cutoff Gaussian tests. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {f : Space d → ℝ} {x : Space d} {r : ℝ} {M : Fin d → ℝ}

structure Allowed (M : Fin d → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ M i
  trace : ∑ i, M i = (d:ℝ)

theorem Standard.allowed {μ : Measure (Space d)} (h : Standard μ) (hd : 2 ≤ d) :
    Allowed (diffusivity μ) := ⟨h.diffusivity_nonneg hd,h.sum_diffusivity hd⟩

theorem Allowed.combination (h : Allowed M) {C : ℝ} {g : Fin d → ℝ} (hb : ∀ i, ‖g i‖ ≤ C) :
    ‖∑ i, M i * g i‖ ≤ (d:ℝ)*C := by
  refine (norm_sum_le _ _).trans ?_
  rw [← h.trace,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul,Real.norm_eq_abs (M i),abs_of_nonneg (h.nonneg i)]
    exact mul_le_mul_of_nonneg_left (hb i) (h.nonneg i)

theorem uniform_bound_fin {α : Type*} {g : Fin d → α → ℝ}
    (hb : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖g i a‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ‖g i a‖ ≤ C := by
  choose B hB hu using hb
  exact ⟨_,Finset.sum_nonneg (s := Finset.univ) (fun i _ => hB i),fun i y => (hu i y).trans
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i))⟩

namespace Translated
variable (h : Translated x r f)
include h

theorem bound_backward :
    ∃ C : ℝ, ∀ M : Fin d → ℝ, Allowed M → ∀ y, ‖backward M f y‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := uniform_bound_fin (g := fun i => D i (D i f))
    (fun i => ((h.partialD i).partialD i).bounded)
  obtain ⟨B,_,hB⟩ := (h.backward_test 0).bounded
  refine ⟨d*C+B,fun M hm y => ?_⟩
  rw [backward_decompose]
  exact (norm_add_le _ _).trans (add_le_add (hm.combination (fun i => hC i y)) (hB y))

theorem bound_clip :
    ∃ C : ℝ, ∀ M : Fin d → ℝ, Allowed M → ∀ n y, ‖backward M (clip n f) y‖ ≤ C := by
  obtain ⟨A,hA⟩ := multiplier_bound d
  obtain ⟨B,_,hB⟩ := h.bounded
  obtain ⟨C,hC⟩ := D_cut_bound (d := d)
  obtain ⟨E,_,hE⟩ := uniform_bound_fin (g := fun i => D i f) (fun i => (h.partialD i).bounded)
  obtain ⟨K,hK⟩ := h.bound_backward
  refine ⟨K+A*B+‖(2:ℝ)‖*((d:ℝ)*(C*E)),fun M hm n y => ?_⟩
  have hx : ‖clipCross M n f y‖ ≤ (d:ℝ)*(C*E) := by
    unfold clipCross
    apply hm.combination
    intro i
    rw [norm_mul,Real.norm_eq_abs (D i (cut n) y)]
    exact mul_le_mul (hC i n y) (hE i y) (norm_nonneg _) ((abs_nonneg _).trans (hC i n y))
  rw [backward_clip M n y h.smooth]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul,Real.norm_eq_abs (cut n y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg bump.nonneg).le.trans
      bump.le_one)).trans (hK _ hm y)
  · rw [norm_mul,Real.norm_eq_abs (multiplier M n y)]
    have hm' := hA M hm.nonneg hm.trace n y
    exact mul_le_mul hm' (hB y) (norm_nonneg _) ((abs_nonneg _).trans hm')
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem limit_clip (M : Fin d → ℝ) (y : Space d) :
    Tendsto (fun n => backward M (clip n f) y) atTop (𝓝 (backward M f y)) := by
  have ht (i : Fin d) : Tendsto (fun n => M i * (D i (cut n) y * D i f y)) atTop (𝓝 0) := by
    simpa using ((D_cut_limit i y).mul_const (D i f y)).const_mul (M i)
  have hx : Tendsto (fun n => clipCross M n f y) atTop (𝓝 0) := by
    simpa only [clipCross,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  have hh := (((cut_limit y).mul_const (backward M f y)).add
    ((multiplier_limit y M).mul_const (f y))).add (hx.const_mul 2)
  simp only [fun n => backward_clip M n y h.smooth]
  simpa using hh

theorem limit_backward_pair {μ : Measure (Space d)} [IsFiniteMeasure μ] (hm : Allowed M) :
    Tendsto (fun n => pairing μ (backward M (clip n f))) atTop (𝓝 (pairing μ (backward M f))) := by
  obtain ⟨C,hC⟩ := h.bound_clip
  have hc (n : ℕ) : Continuous (backward M (clip n f)) :=
    (smooth_laplace _ (clip_smooth n h.smooth)).continuous.sub
      (smooth_euler (clip_smooth n h.smooth)).continuous
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hC _ hm n)) (ae_of_all _ (h.limit_clip M))

end Translated
end
end Landau.Velocity
