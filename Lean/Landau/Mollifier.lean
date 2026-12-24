module

public import Landau.BVLimit
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

/-! Compactly supported averaging kernels and their action on densities. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}


structure Kernel (K : Space d → ℝ) (R : ℝ) : Prop where
  cont : Continuous K
  nonneg : ∀ y, 0 ≤ K y
  compact : HasCompactSupport K
  support : ∀ y, K y ≠ 0 → ‖y‖ ≤ R
  unit : (∫ y, K y) = 1

theorem kernel_exists (d : ℕ) (hr : 0 < R) : ∃ K : Space d → ℝ, Kernel K R := by
  let b : ContDiffBump (0 : Space d) := ⟨R/2,R,half_pos hr,half_lt_self hr⟩
  refine ⟨b.normed volume,b.continuous_normed,b.nonneg_normed,b.hasCompactSupport_normed,?_,
    b.integral_normed⟩
  intro y hy
  have hx : y ∈ Function.support (b.normed volume) := hy
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at hx
  exact hx.le

def average (K f : Space d → ℝ) (x : Space d) := ∫ v, f v * K (v-x)
def increment (K f : Space d → ℝ) (y x : Space d) := K y * (f (x+y) - f x)

variable {K : Space d → ℝ}

theorem Kernel.integrable (hk : Kernel K R) : Integrable K :=
  hk.cont.integrable_of_hasCompactSupport hk.compact

theorem Kernel.test (hk : Kernel K R) (x : Space d) :
    Continuous (fun y => K (y-x)) ∧ HasCompactSupport (fun y => K (y-x)) :=
  ⟨hk.cont.comp (by fun_prop),hk.compact.comp_homeomorph (Homeomorph.subRight x)⟩

theorem Kernel.average_meas (hk : Kernel K R) (hf : Measurable f) :
    Measurable (average K f) := by
  have hm : Measurable (fun z : Space d × Space d => f z.2 * K (z.2-z.1)) :=
    (hf.comp measurable_snd).mul (hk.cont.measurable.comp (measurable_snd.sub measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem average_bound (hf : Density f) (hu : (∫ v, f v) ≤ 1)
    (hb : ∀ y, ‖K y‖ ≤ B) (x : Space d) : ‖average K f x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (hf.integrable.mul_const B)
    (ae_of_all _ fun v => ?_)).trans ?_
  · rw [norm_mul,Real.norm_eq_abs (f _),abs_of_nonneg (hf.nonneg v)]
    exact mul_le_mul_of_nonneg_left (hb _) (hf.nonneg _)
  rw [integral_mul_const]
  exact mul_le_of_le_one_left ((norm_nonneg _).trans (hb 0)) hu

theorem Kernel.average_diff (hk : Kernel K R) (hf : Integrable f) (x : Space d) :
    average K f x - f x = ∫ y, increment K f y x := by
  obtain ⟨B,hb⟩ := hk.compact.exists_bound_of_continuous hk.cont
  have hi : Integrable (fun y => K y * f (x+y)) := by
    refine ((hf.comp_add_left x).norm.const_mul B).mono'
      (hk.cont.aestronglyMeasurable.mul (hf.comp_add_left x).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  simp only [increment,mul_sub]
  rw [integral_sub hi (hk.integrable.mul_const _),integral_mul_const,hk.unit,one_mul,
    average,← integral_add_left_eq_self (fun v => f v * K (v-x)) x]
  simp only [add_sub_cancel_left,mul_comm (K _)]

theorem Kernel.increment_integral (hk : Kernel K R)
    (hs : ShiftBound f C) (hc : 0 ≤ C) (y : Space d) :
    (∫ x, ‖increment K f y x‖) ≤ K y * (C*R) := by
  simp only [increment,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hk.nonneg _),integral_const_mul]
  by_cases hy : K y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left ((hs y).trans (mul_le_mul_of_nonneg_left
    (hk.support y hy) hc)) (hk.nonneg y)

end
end Landau.Velocity.LocalLimit
