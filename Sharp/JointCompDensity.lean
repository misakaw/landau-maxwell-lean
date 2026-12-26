module
public import Sharp.ConditionalChannel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {g : X → ℝ} {p : X → ℝ → ℝ} {κ : Kernel X ℝ} [IsMarkovKernel κ]

theorem joint_comp_density (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hp : Measurable (fun z : X × ℝ => p z.1 z.2))
    (hk : ∀ᵐ x ∂μ, κ x = lineLaw (p x))
    (hμ : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (g x))) :
    (μ.withDensity (fun x => ENNReal.ofReal (g x))) ⊗ₘ κ =
      (μ.prod volume).withDensity (fun z => ENNReal.ofReal (g z.1 * p z.1 z.2)) := by
  apply Measure.ext_prod
  intro s t hs ht
  have hm : Measurable (fun z : X × ℝ => ENNReal.ofReal (g z.1 * p z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp ((hg.comp measurable_fst).mul hp)
  rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
    setLIntegral_prod _ hm.aemeasurable, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
      (Kernel.measurable_coe κ ht)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hk] with x hx
  rw [Pi.mul_apply, hx, lineLaw, withDensity_apply _ ht]
  simp only [ENNReal.ofReal_mul (hg0 x)]
  have hm' : Measurable (fun y => ENNReal.ofReal (p x y)) :=
    ENNReal.measurable_ofReal.comp (hp.comp measurable_prodMk_left)
  rw [lintegral_const_mul _ hm']

end
end Landau.Sharp
