module
public import Sharp.FourierBridge
public import Sharp.LevyExistence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.MeasurableIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open ProbabilityTheory

/-- Weak continuity of a family follows from pointwise continuity of its
characteristic functions. Evaluation on open half-lines is then lower
semicontinuous, giving measurability as a probability kernel. -/
theorem measurable_fourier_family (μ : ℝ × ℝ → Measure ℝ)
    (hp : ∀ z, IsProbabilityMeasure (μ z))
    (hc : ∀ ξ, Continuous (fun z => charFun (μ z) ξ)) :
    Measurable μ := by
  let P : ℝ × ℝ → ProbabilityMeasure ℝ := fun z => ⟨μ z, hp z⟩
  have h : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    exact fun ξ => ((hc ξ).tendsto z).comp hu
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ)) isPiSystem_Ioi
  rintro _ ⟨x, rfl⟩
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_le_liminf]
  exact fun z => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (h.tendsto z) isOpen_Ioi

theorem measurable_smoothed_family {μ : ℝ → ℝ → Measure ℝ}
    (hp : ∀ r l, IsProbabilityMeasure (μ r l))
    (hc : ∀ ξ, Continuous (fun z : ℝ × ℝ => charFun (μ z.1 z.2) ξ))
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => smoothedLine μ f z.1.1 z.1.2 z.2) := by
  let κ : Kernel ((ℝ × ℝ) × ℝ) ℝ :=
    ⟨fun z => μ z.1.1 z.1.2,
      (measurable_fourier_family (fun z => μ z.1 z.2) (fun z => hp _ _) hc).comp
        measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun z => hp _ _⟩
  let g := fun (z : (ℝ × ℝ) × ℝ) (x : ℝ) => f (z.2-x)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.snd.sub measurable_snd)
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := g)
    hg.stronglyMeasurable).measurable


end
end Landau.Sharp
