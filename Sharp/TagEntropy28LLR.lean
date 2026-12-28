module
public import Sharp.TagEntropy28Contract
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

/-- For strictly positive Lebesgue densities, the log-likelihood ratio is the
difference of their ordinary logarithms. -/
theorem llr_densityMeasure_of_pos
    (f g : Space d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x) :
    llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x => Real.log (f x) - Real.log (g x) := by
  have hbase : (densityMeasure f).rnDeriv volume =ᵐ[volume]
      fun x => ENNReal.ofReal (f x) := by
    unfold densityMeasure
    exact Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp hf)
  have hratio0 : (densityMeasure f).rnDeriv (densityMeasure g) =ᵐ[volume]
      fun x => (ENNReal.ofReal (g x))⁻¹ * (densityMeasure f).rnDeriv volume x := by
    unfold densityMeasure
    exact Measure.rnDeriv_withDensity_right
      (μ := volume.withDensity (fun x => ENNReal.ofReal (f x)))
      (ν := volume) (f := fun x => ENNReal.ofReal (g x))
      (ENNReal.measurable_ofReal.comp hg).aemeasurable
      (Filter.Eventually.of_forall fun x =>
        ne_of_gt (ENNReal.ofReal_pos.mpr (hgpos x)))
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_ne_top)
  have hratio : (densityMeasure f).rnDeriv (densityMeasure g) =ᵐ[volume]
      fun x => (ENNReal.ofReal (g x))⁻¹ * ENNReal.ofReal (f x) := by
    filter_upwards [hratio0, hbase] with x hx hxbase
    rw [hx, hxbase]
  have hac : densityMeasure f ≪ volume := density_ac f
  filter_upwards [hac.ae_le hratio, hac.ae_le hbase] with x hxratio hxbase
  change Real.log ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal = _
  rw [hxratio]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hfpos x).le,
    ENNReal.toReal_ofReal (hgpos x).le]
  rw [mul_comm, ← div_eq_mul_inv,
    Real.log_div (ne_of_gt (hfpos x)) (ne_of_gt (hgpos x))]

#print axioms llr_densityMeasure_of_pos

end
end Landau.Sharp
