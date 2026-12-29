module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Soft

open MeasureTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C ε t : ℝ}

/-- Only an eventual bound on second moments is needed. -/
theorem square_limit
    (hf : ∀ j, Integrable (fun w => f j w ^ 2) P)
    (hb : ∀ᶠ j in atTop, (∫ w, f j w ^ 2 ∂P) ≤ C)
    (ht : ∀ᵐ w ∂P, Tendsto (fun j => f j w) atTop (𝓝 (g w))) :
    Integrable (fun w => g w ^ 2) P := by
  have hlim : ∀ᵐ w ∂P, Tendsto (fun j => f j w ^ 2) atTop (𝓝 (g w ^ 2)) := by
    filter_upwards [ht] with w hw using hw.pow 2
  have hm := fun j => (hf j).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hm hlim,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let F j w := ENNReal.ofReal ‖f j w ^ 2‖
  have he : (fun w => ENNReal.ofReal ‖g w ^ 2‖) =ᵐ[P]
      (fun w => liminf (fun j => F j w) atTop) := by
    filter_upwards [hlim] with w hw
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw.norm).liminf_eq.symm
  have hi : ∀ j, AEMeasurable (F j) P := fun j => (hm j).aemeasurable.norm.ennreal_ofReal
  have hu : ∀ᶠ j in atTop, (∫⁻ w, F j w ∂P) ≤ ENNReal.ofReal C := by
    filter_upwards [hb] with j hj
    simp only [F,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f j _))]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (ae_of_all _ fun w => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hj
  rw [lintegral_congr_ae he]
  have hs : liminf (fun j => ∫⁻ w, F j w ∂P) atTop ≤
      limsup (fun j => ∫⁻ w, F j w ∂P) atTop := Filter.liminf_le_limsup
  exact (lintegral_liminf_le' hi).trans_lt
    ((hs.trans (Filter.limsup_le_of_le (by isBoundedDefault) hu)).trans_lt ENNReal.ofReal_lt_top)

#print axioms square_limit

end Soft
end
end Landau.Sharp
