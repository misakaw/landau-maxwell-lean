module
public import Sharp.Transition
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem shift_average (P : Measure ℝ) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (hm : Measurable f) (hi : Integrable f volume) :
    Integrable (fun z => ∫ x, f (z-x) ∂P) volume ∧
      (∫ z, ∫ x, f (z-x) ∂P) = ∫ z, f z := by
  let F : ℝ × ℝ → ℝ := fun p => f (p.1-p.2)
  have hFm : Measurable F := by
    dsimp [F]
    exact hm.comp (by fun_prop)
  have hF : Integrable F (volume.prod P) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).2
    constructor
    · filter_upwards with x
      have h := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hi
      simpa [F, Function.comp_def] using h
    · have hconst : Integrable (fun _ : ℝ => ∫ z, ‖f z‖) P := integrable_const _
      apply hconst.congr
      filter_upwards with x
      have hmp := measurePreserving_sub_right volume x
      have he : MeasurableEmbedding (fun z : ℝ => z-x) := measurableEmbedding_subRight x
      have hnorm := hmp.integral_comp he (fun z => ‖f z‖)
      simpa [F] using hnorm.symm
  have hAvg : Integrable (fun z => ∫ x, f (z-x) ∂P) volume := by
    simpa [F] using hF.integral_prod_left
  have hfirst : (∫ z, ∫ x, f (z-x) ∂P) = ∫ p, F p ∂(volume.prod P) := by
    symm
    exact integral_prod F hF
  have hsecond : (∫ x, ∫ z, f (z-x) ∂volume ∂P) =
      ∫ p, F p ∂(volume.prod P) := by
    symm
    simpa [F] using (integral_prod_symm F hF)
  have hinner : ∀ x : ℝ, (∫ z, f (z-x) ∂volume) = ∫ z, f z := by
    intro x
    have hmp := measurePreserving_sub_right volume x
    have he : MeasurableEmbedding (fun z : ℝ => z-x) := measurableEmbedding_subRight x
    exact hmp.integral_comp he f
  have hEq : (∫ z, ∫ x, f (z-x) ∂P) = ∫ z, f z := by
    calc
      (∫ z, ∫ x, f (z-x) ∂P) = ∫ p, F p ∂(volume.prod P) := hfirst
      _ = ∫ x, ∫ z, f (z-x) ∂volume ∂P := hsecond.symm
      _ = ∫ x, ∫ z, f z ∂volume ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hinner
      _ = ∫ z, f z := by simp
  exact ⟨hAvg, hEq⟩

theorem double_shift_average (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (f : ℝ → ℝ) (hm : Measurable f)
    (hi : Integrable f volume) :
    Integrable (fun z => ∫ x, ∫ y, f (z-x-y) ∂Q ∂P) volume ∧
      (∫ z, ∫ x, ∫ y, f (z-x-y) ∂Q ∂P) = ∫ z, f z := by
  let g : ℝ → ℝ := fun z => ∫ y, f (z-y) ∂Q
  have hQ := shift_average Q f hm hi
  have hFm : Measurable (fun p : ℝ × ℝ => f (p.1-p.2)) := by
    exact hm.comp (by fun_prop)
  have hgm : Measurable g := by
    exact hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hP := shift_average P g hgm hQ.1
  refine ⟨?_, ?_⟩
  · simpa [g] using hP.1
  · calc
      (∫ z, ∫ x, ∫ y, f (z-x-y) ∂Q ∂P) = ∫ z, g z := by simpa [g] using hP.2
      _ = ∫ z, f z := hQ.2

#print axioms shift_average
#print axioms double_shift_average
end
end Landau.Sharp
