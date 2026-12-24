module

public import Landau.Motion

@[expose] public section

/-! Conjugacy of the actual Itô sums, not only of their infinitesimal
generators. We read the rescaled process back in physical time. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → Space d} {B : Axis d → ℝ → Ω → ℝ} {s : ℝ}

def stretchCost (μ : Measure (Space d)) (h : ℝ) := 1 + ∑ i, width μ h i ^ 2

theorem stretchCost_pos (μ : Measure (Space d)) (h : ℝ) : 0 < stretchCost μ h :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem stretch_le (μ : Measure (Space d)) (h : ℝ) (x : Space d) :
    r2 (stretch μ h x) ≤ stretchCost μ h * r2 x := by
  simp only [r2,stretch,mul_pow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun j => width μ h j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (sq_nonneg _)

theorem stretch_bound (μ : Measure (Space d)) (h : ℝ) {Y : Ω → Space d}
    (hm : Measurable Y) (hi : Integrable (fun w => r2 (Y w)) P) :
    Integrable (fun w => r2 (stretch μ h (Y w))) P ∧
    (∫ w, r2 (stretch μ h (Y w)) ∂P) ≤ stretchCost μ h * ∫ w, r2 (Y w) ∂P := by
  have hu := hi.const_mul (stretchCost μ h)
  have hv : Integrable (fun w => r2 (stretch μ h (Y w))) P := by
    refine hu.mono' ((smooth_r2.continuous.measurable.comp
      (stretch_smooth μ h).continuous.measurable).comp hm).aestronglyMeasurable ?_
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_of_nonneg (r2_nonneg _)]
    exact stretch_le _ _ _
  exact ⟨hv,(integral_mono hv hu fun _ => stretch_le _ _ _).trans_eq (integral_const_mul _ _)⟩

theorem stretch_sum {ι : Type} (μ : Measure (Space d)) (h : ℝ) (s : Finset ι)
    (v : ι → Space d) : stretch μ h (∑ i ∈ s, v i) = ∑ i ∈ s, stretch μ h (v i) := by
  ext i
  simp [stretch,Finset.sum_apply,Finset.mul_sum]

theorem Compatible.stretch_K (hz : Compatible μ z) (hh : 0 < h) (a : Axis d)
    (t : ℝ) (x : Space d) :
    stretch μ h (localK μ z h a t x) =
      Real.sqrt h • physicalK μ a (h*t) (fromAtom μ z h x) := by
  cases a with
  | inl i =>
    rw [localK,fields,stretch_basis,physicalK,fields,smul_smul,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_left_comm (width μ h i),
      width_sqrt μ hh,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_left_comm]
  | inr p =>
    rw [localK,fields,stretch_smul,hz.spin_eq hh.le,physicalK,fields,smul_comm]

def unscaled (μ : Measure (Space d)) (z : Space d) (h : ℝ)
    (X : ℝ → Ω → Space d) (t : ℝ) (w : Ω) :=
  fromAtom μ z h (X (h⁻¹*t) w)

omit [MeasurableSpace Ω] in
theorem Compatible.step_ito (hz : Compatible μ z) (hh : 0 < h)
    (X : ℝ → Ω → Space d) (B : Axis d → ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :
    stretch μ h (itoStep (scaledDrift μ z h) (localK μ z h) B X (h⁻¹*s) (h⁻¹*t) w) =
      itoStep drag (physicalK μ) (accelerated B h⁻¹) (unscaled μ z h X) s t w := by
  rw [itoStep,itoStep,stretch_add,stretch_smul,stretch_drift μ z hh.le,smul_smul,
    ← mul_sub,mul_comm _ h,mul_inv_cancel_left₀ hh.ne',stretch_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [stretch_smul,hz.stretch_K hh,mul_inv_cancel_left₀ hh.ne',smul_smul]
  simp only [unscaled,accelerated,Real.sqrt_inv,inv_inv,sub_mul,mul_comm (Real.sqrt h)]

omit [MeasurableSpace Ω] in
theorem Compatible.residual_ito (hz : Compatible μ z) (hh : 0 < h)
    (X : ℝ → Ω → Space d) (B : Axis d → ℝ → Ω → ℝ) (T : ℝ) (π : ℕ → ℝ) (N : ℕ) (w : Ω) :
    unscaled μ z h X T w -
      itoSum drag (physicalK μ) (accelerated B h⁻¹) (unscaled μ z h X) (fun _ => z) π N w =
    stretch μ h (X (h⁻¹*T) w - itoSum (scaledDrift μ z h) (localK μ z h) B X (fun _ => 0)
      (fun i => h⁻¹ * π i) N w) := by
  simp only [itoSum,zero_add,stretch_sub,stretch_sum,hz.step_ito hh]
  exact add_sub_add_left_eq_sub _ _ _


end
end Landau.Velocity.Atom
