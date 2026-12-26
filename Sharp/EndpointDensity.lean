module
public import Sharp.RawConditional
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


theorem gauss_eq_prod_gaussianPDFReal (q : ℕ) (x : Space q) :
    gauss 2 x = ∏ i, gaussianPDFReal 0 2 (x i) := by
  simp only [gauss, r2, gaussianPDFReal_def, sub_zero, NNReal.coe_ofNat,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [show Real.pi*(2*2) = 2*Real.pi*2 by ring]

private theorem oneGaussian (s : Set ℝ) (hs : MeasurableSet s) :
    gaussianReal 0 2 s = ENNReal.ofReal (∫ y in s, gaussianPDFReal 0 2 y) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2:ℝ≥0) ≠ 0), withDensity_apply _ hs,
    gaussianPDF_def]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 2).integrableOn
    (ae_of_all _ (gaussianPDFReal_nonneg _ _))).symm

theorem endpoint_density (q : ℕ) :
    Measure.pi (fun _ : Fin q => gaussianReal 0 2) =
    (volume : Measure (Space q)).withDensity (fun x => ENNReal.ofReal (gauss 2 x)) := by
  apply Measure.pi_eq
  intro s hs
  have hg : IntegrableOn (gauss 2) (univ.pi s) volume :=
    (integrable_gauss q (by norm_num)).integrableOn
  have hp : (∫ x in univ.pi s, gauss 2 x) = ∏ i, ∫ y in s i, gaussianPDFReal 0 2 y := by
    simp_rw [gauss_eq_prod_gaussianPDFReal q]
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 2)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x =>
      (gauss_pos x (by norm_num)).le), hp, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => (oneGaussian (s i) (hs i)).symm
  · exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

end
end Landau.Sharp
