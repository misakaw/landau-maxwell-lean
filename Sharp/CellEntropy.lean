module
public import Sharp.CellGibbs
public import Sharp.CellJensen
public import Sharp.CellLog
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem cell_entropy (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) {L : ℝ}
    (hpos : ∀ x y, 0 < f x y) (hb : ∀ x y, f x y ≤ L) :
    let A := fun x => ∫ y, f x y ∂Q
    let B := fun y => ∫ x, f x y ∂P
    (∫ x, etaCell (A x) ∂P) + (∫ y, etaCell (B y) ∂Q) ≤
      (∫ x, ∫ y, etaCell (f x y) ∂Q ∂P) + etaCell (∫ x, A x ∂P) := by
  let A := fun x => ∫ y, f x y ∂Q
  let B := fun y => ∫ x, f x y ∂P
  let F := Function.uncurry f
  let c := ∫ x, A x ∂P
  have hA (x) : A x ∈ Ioc (0:ℝ) L := cell_range Q (f x)
    (hf.comp (show Measurable (fun y => (x,y)) by fun_prop)) (hpos x) (hb x)
  have hB (y) : B y ∈ Ioc (0:ℝ) L := cell_range P (fun x => f x y)
    (hf.comp (show Measurable (fun x => (x,y)) by fun_prop)) (fun x => hpos x y)
      (fun x => hb x y)
  have hc : 0 < c := (cell_range P A hf.stronglyMeasurable.integral_prod_right.measurable
    (fun x => (hA x).1) (fun x => (hA x).2)).1
  have hi : Integrable F (P.prod Q) := by
    apply (integrable_const L).mono' hf.aestronglyMeasurable
    filter_upwards with z
    change ‖f z.1 z.2‖ ≤ L
    rw [Real.norm_eq_abs,abs_of_pos (hpos z.1 z.2)]
    exact hb _ _
  have ht : Integrable (fun z => F z * Real.log (F z)) (P.prod Q) := by
    obtain ⟨C,hC⟩ := cell_bound L
    apply (integrable_const C).mono' (hf.mul (Real.measurable_log.comp hf)).aestronglyMeasurable
    exact ae_of_all _ fun z => hC _ (hpos z.1 z.2) (hb z.1 z.2)
  have h₁ : (∫ z, F z ∂P.prod Q) = c := integral_prod _ hi
  have h₂ : (∫ y, B y ∂Q) = c := (integral_prod_symm _ hi).symm.trans h₁
  have h₃ : Mean (P.prod Q) (c*c) (fun z => A z.1 * B z.2) :=
    (show Mean P c A from ⟨hi.integral_prod_left,rfl⟩).product
      (show Mean Q c B from ⟨hi.integral_prod_right,h₂⟩)
  have hrow := row_log_integrable P Q f hf hpos hb
  have hswap := row_log_integrable Q P (fun y x => f x y)
    (hf.comp measurable_swap) (fun _ _ => hpos _ _) (fun _ _ => hb _ _)
  have hcol : Integrable (fun z : ℝ × ℝ => f z.1 z.2 * Real.log (B z.2)) (P.prod Q) :=
    hswap.swap
  have hh := gibbs_average (P.prod Q) (A := fun z => A z.1) (B := fun z => B z.2)
    (fun z => hpos z.1 z.2) (fun z => (hA z.1).1) (fun z => (hB z.2).1)
    hc hi ht hrow hcol h₃.integrable h₁ h₃.value
  rw [entropy_row f A (fun _ => rfl) hrow,entropy_column f B (fun _ => rfl) hcol] at hh
  have hi' : Integrable (fun z : ℝ × ℝ => f z.1 z.2 * Real.log (f z.1 z.2)) (P.prod Q) := ht
  rw [integral_prod _ hi'] at hh
  exact hh

#print axioms cell_entropy

end
end Landau.Sharp
