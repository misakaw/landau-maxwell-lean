module

public import Landau.Mollifier

@[expose] public section

/-! Averaging has an L¹ error controlled by the radius, independent of the profile. -/

namespace Landau.Velocity.LocalLimit
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {d : ℕ} {C B R ε : ℝ} {f g u : Space d → ℝ}


variable {K : Space d → ℝ}

theorem product_of_majorant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} [SFinite n] {F : X → Y → ℝ} {b : X → ℝ}
    (hm : Measurable (Function.uncurry F)) (hf : ∀ x, Integrable (F x) n)
    (hi : Integrable b m) (hb : ∀ x, (∫ y, ‖F x y‖ ∂n) ≤ b x) :
    Integrable (Function.uncurry F) (m.prod n) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ hf,?_⟩
  apply hi.mono' (hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hb x

theorem Kernel.increment_int (hk : Kernel K R) (hf : Integrable f) (hm : Measurable f)
    (hs : ShiftBound f C) (hc : 0 ≤ C) :
    Integrable (Function.uncurry (increment K f)) (volume.prod volume) := by
  have hi : Measurable (Function.uncurry (increment K f)) :=
    (hk.cont.measurable.comp measurable_fst).mul
      ((hm.comp (measurable_snd.add measurable_fst)).sub (hm.comp measurable_snd))
  exact product_of_majorant hi (fun y => ((hf.comp_add_right y).sub' hf).const_mul (K y))
    (hk.integrable.mul_const (C*R)) (hk.increment_integral hs hc)

theorem Kernel.error (hk : Kernel K R) (hf : Integrable f) (hm : Measurable f)
    (hs : ShiftBound f C) (hc : 0 ≤ C) : gap (average K f) f ≤ C*R := by
  have hi := hk.increment_int hf hm hs hc
  have h₁ : Integrable (fun x => average K f x - f x) := by
    simp_rw [hk.average_diff hf]
    exact hi.integral_prod_right
  refine (integral_mono h₁.abs hi.norm.integral_prod_right (fun x => ?_)).trans ?_
  · rw [hk.average_diff hf,← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  · change (∫ x, ∫ y, ‖increment K f y x‖) ≤ _
    rw [integral_integral_swap (f := fun x y => ‖increment K f y x‖) hi.norm.swap]
    refine (integral_mono hi.norm.integral_prod_left (hk.integrable.mul_const (C*R))
      (hk.increment_integral hs hc)).trans_eq ?_
    rw [integral_mul_const,hk.unit,one_mul]

theorem Kernel.average_integrable (hk : Kernel K R) (hf : Integrable f) (hm : Measurable f)
    (hs : ShiftBound f C) (hc : 0 ≤ C) : Integrable (average K f) := by
  have hi := hk.increment_int hf hm hs hc
  apply (hi.integral_prod_right.add hf).congr
  exact ae_of_all _ fun x => sub_eq_iff_eq_add.mp (hk.average_diff hf x) |>.symm

end
end Landau.Velocity.LocalLimit
