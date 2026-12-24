module

public import Landau.WalkLaw

@[expose] public section

/-!
# Uniform affine bounds on the rescaled processes

Compactness of the parameter interval, time interval and unit ball
suffices. All Lipschitz constants are independent of the mesh size.
-/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000



variable {d : ℕ} {f g : Space d → Space d} {B ε : ℝ}

def Aff (f : Space d → Space d) : Prop :=
  ∀ x y : Space d, ∀ c : ℝ, f (x+c • y) - f x = c • (f y - f 0)

theorem Aff.sub (h : Aff f) (k : Aff g) : Aff (fun x => f x - g x) := by
  intro x y c
  simp only [sub_sub_sub_comm (f _) (g _),h x y c,k x y c,smul_sub]

theorem r2_triangle (x y : Space d) : r2 (x+y) ≤ 2*(r2 x+r2 y) := by
  linarith [symmetric_cost x y,r2_nonneg (x-y)]

theorem r2_diff (x y : Space d) : r2 (x-y) ≤ 2*(r2 x+r2 y) := by
  linarith [symmetric_cost x y,r2_nonneg (x+y)]

theorem Aff.lip (h : Aff f) (hb : ∀ x, ‖x‖ ≤ 1 → r2 (f x) ≤ B) (x y : Space d) :
    r2 (f x-f y) ≤ 4*B * r2 (x-y) := by
  have h₀ := hb 0 (by simp)
  have hp := (r2_nonneg _).trans h₀
  by_cases hx : x-y = 0
  · rw [sub_eq_zero.mp hx,sub_self]
    simp [r2]
  let z := ‖x-y‖⁻¹ • (x-y)
  have hn : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : y+‖x-y‖ • z = x := by
    rw [show ‖x-y‖ • z = x-y from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _,add_sub_cancel]
  have hz : r2 (f z-f 0) ≤ 4*B := by linarith only [r2_diff (f z) (f 0),hb z hn,h₀]
  have hh := h y z ‖x-y‖
  rw [he] at hh
  rw [hh,r2_smul,mul_comm]
  exact mul_le_mul hz (norm_sq _) (sq_nonneg _) (by positivity)

theorem Aff.growth (h : Aff f) (hb : ∀ x, ‖x‖ ≤ 1 → r2 (f x) ≤ B) (x : Space d) :
    r2 (f x) ≤ 8*B * weight x := by
  have h₀ := hb 0 (by simp)
  have hp := (r2_nonneg _).trans h₀
  have h₁ := r2_triangle (f x-f 0) (f 0)
  rw [sub_add_cancel] at h₁
  have h₂ := h.lip hb x 0
  rw [sub_zero] at h₂
  unfold weight
  linarith only [h₁,h₂,h₀,hp]

abbrev Family (d : ℕ) := ℝ → ℝ → Space d → Space d
def unitSet (d : ℕ) := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : Space d) 1

theorem compact_unit (d : ℕ) : IsCompact (unitSet d) := isCompact_Icc.prod (isCompact_closedBall _ _)

structure AffineFamily (F : Family d) : Prop where
  joint : Continuous (fun z : ℝ × Phase d => F z.1 z.2.1 z.2.2)
  affine : ∀ h t, Aff (F h t)

variable {F : Family d}

theorem AffineFamily.local_bound (hf : AffineFamily F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      ‖x‖ ≤ 1 → r2 (F h t x) ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := 1)).prod (compact_unit d)).exists_bound_of_continuousOn
    (smooth_r2.continuous.comp hf.joint).continuousOn
  refine ⟨|C|,abs_nonneg C,fun h hh t ht x hx => ?_⟩
  exact (le_abs_self _).trans ((hC (h,t,x) ⟨hh,ht,by simpa using hx⟩).trans (le_abs_self _))

theorem AffineFamily.local_limit (hf : AffineFamily F) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      ‖x‖ ≤ 1 → r2 (F h t x - F 0 t x) ≤ ε := by
  let g := fun z : ℝ × Phase d => r2 (F z.1 z.2.1 z.2.2 - F 0 z.2.1 z.2.2)
  have hg : Continuous g :=
    smooth_r2.continuous.comp (hf.joint.sub (hf.joint.comp (continuous_const.prodMk continuous_snd)))
  obtain ⟨δ,hδ,hu⟩ := compact_modulus (isCompact_Icc (a := 0) (b := 1)) (compact_unit d) hg he
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hδ)] with h hh
  intro t ht x hx
  have hb := hu h ⟨hh.1.le,(lt_min_iff.mp hh.2).1.le⟩ 0 ⟨le_rfl,zero_le_one⟩
    (by rw [Real.dist_eq,sub_zero,abs_of_pos hh.1]; exact (lt_min_iff.mp hh.2).2)
    (t,x) ⟨ht,by simpa using hx⟩
  have hz : g (0,t,x) = 0 := by simp [g,r2]
  rw [hz,sub_zero] at hb
  exact (le_abs_self _).trans hb

end
end Landau.Velocity.Walk
