module
public import Sharp.EntropyCell
public import Sharp.CellJensen

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The row-log cross term is integrable, even when the row means approach zero.
The bound follows from the boundedness of `r log r` on `(0,L]`. -/
theorem row_log_integrable (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) {L : ℝ}
    (hpos : ∀ x y, 0 < f x y) (hb : ∀ x y, f x y ≤ L) :
    Integrable (fun z : ℝ × ℝ => f z.1 z.2 * Real.log (∫ y, f z.1 y ∂Q)) (P.prod Q) := by
  let A : ℝ → ℝ := fun x => ∫ y, f x y ∂Q
  have hAm : Measurable A := by
    dsimp [A]
    exact hf.stronglyMeasurable.integral_prod_right.measurable
  have hAr (x : ℝ) : A x ∈ Ioc (0:ℝ) L := by
    dsimp [A]
    exact cell_range Q (f x) (hf.comp (show Measurable (fun y => (x,y)) by fun_prop))
      (fun y => hpos x y) (fun y => hb x y)
  obtain ⟨C, hC⟩ := cell_bound L
  let g : ℝ × ℝ → ℝ := fun z => f z.1 z.2 * Real.log (A z.1)
  have hgm : Measurable g := by
    dsimp [g]
    exact hf.mul
      ((Real.measurable_log.comp hAm).comp measurable_fst)
  have hgi : Integrable g (P.prod Q) := by
    apply (integrable_prod_iff hgm.aestronglyMeasurable).2
    constructor
    · filter_upwards with x
      have hfx : Integrable (f x) Q := by
        refine (integrable_const L).mono' (hf.comp (show Measurable (fun y => (x,y)) by fun_prop)).aestronglyMeasurable ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_pos (hpos x y)]
        exact hb x y
      exact hfx.mul_const (Real.log (A x))
    · have hmNorm : AEStronglyMeasurable
          (fun x => ∫ y, ‖g (x,y)‖ ∂Q) P :=
        hgm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      refine (integrable_const C).mono' hmNorm ?_
      filter_upwards with x
      have hpoint : (∫ y, ‖g (x,y)‖ ∂Q) = A x * |Real.log (A x)| := by
        dsimp [g, A]
        calc
          (∫ y, ‖f x y * Real.log (∫ y, f x y ∂Q)‖ ∂Q) =
              ∫ y, f x y * |Real.log (∫ y, f x y ∂Q)| ∂Q := by
                apply integral_congr_ae
                filter_upwards with y
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x y)]
          _ = (∫ y, f x y ∂Q) * |Real.log (∫ y, f x y ∂Q)| := by
                rw [integral_mul_const]
      rw [hpoint, Real.norm_eq_abs, abs_mul, abs_of_pos (hAr x).1, abs_abs]
      have h := hC (A x) (hAr x).1 (hAr x).2
      rw [etaCell, Real.norm_eq_abs, abs_mul, abs_of_pos (hAr x).1] at h
      exact h
  exact hgi

end
end Landau.Sharp
