module
public import Sharp.SpectralBridge
public import Mathlib.Probability.BrownianMotion.Basic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Finite quadratures on [0,1] used for Gaussian process integrals.
The nodes depend only on the mesh index, never on the sample path. -/
def timeSample (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id (Icc (0:ℝ) 1) 0 (left_mem_Icc.mpr zero_le_one) n

def timeNodes (n : ℕ) := (timeSample n).range

def timeWeight (n : ℕ) (t : ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).real (timeSample n ⁻¹' {t})

theorem timeSample_mem (n : ℕ) (x : ℝ) : timeSample n x ∈ Icc (0:ℝ) 1 :=
  SimpleFunc.approxOn_mem measurable_id (left_mem_Icc.mpr zero_le_one) n x

theorem timeNode_mem {n : ℕ} {t : ℝ} (ht : t ∈ timeNodes n) : t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp ht
  exact timeSample_mem _ _

theorem timeSample_limit {x : ℝ} (h : x ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => timeSample n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (left_mem_Icc.mpr zero_le_one)
    (subset_closure (Ioc_subset_Icc_self h))

theorem time_quadrature (n : ℕ) (f : ℝ → ℝ) :
    (∑ t ∈ timeNodes n, timeWeight n t * f t) =
    ∫ x in Ioc (0:ℝ) 1, f (timeSample n x) := by
  classical
  let F := fun t => (timeSample n ⁻¹' {t}).indicator (fun _ => f t)
  have hf (t : ℝ) : Integrable (F t) (volume.restrict (Ioc (0:ℝ) 1)) :=
    (integrable_const _).indicator ((timeSample n).measurableSet_fiber t)
  have hs (x : ℝ) : f (timeSample n x) = ∑ t ∈ timeNodes n, F t x := by
    simp [F, Set.indicator_apply, timeNodes, (timeSample n).mem_range_self x]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun t _ => hf t)]
  apply Finset.sum_congr rfl
  intro t _
  unfold F
  rw [integral_indicator ((timeSample n).measurableSet_fiber t),
    setIntegral_const, smul_eq_mul]
  rfl

theorem time_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ t ∈ timeNodes n, timeWeight n t * f t)
      atTop (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  simp_rw [time_quadrature, intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0:ℝ) 1))
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hf.measurable.comp (timeSample n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => hC _ (timeSample_mem n x)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (hf.tendsto x).comp (timeSample_limit hx)

theorem time_double_limit (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun n => ∑ s ∈ timeNodes n, timeWeight n s *
      ∑ t ∈ timeNodes n, timeWeight n t * f s t) atTop
      (𝓝 (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, f s t)) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F := fun n (x : ℝ × ℝ) => f (timeSample n x.1) (timeSample n x.2)
  have hm (n : ℕ) : Measurable (F n) :=
    hf.measurable.comp (((timeSample n).measurable.comp measurable_fst).prodMk
      ((timeSample n).measurable.comp measurable_snd))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn (s := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)))
  have ha : ∀ᵐ x ∂μ.prod μ, x ∈ (Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) 1) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨hx, hy⟩
  have hi (n : ℕ) : Integrable (F n) (μ.prod μ) :=
    (integrable_const C).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun x =>
      hC (timeSample n x.1,timeSample n x.2) ⟨timeSample_mem _ _, timeSample_mem _ _⟩)
  have hj : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ha] with x hx
    exact hC x ⟨Ioc_subset_Icc_self hx.1, Ioc_subset_Icc_self hx.2⟩
  have hl : Tendsto (fun n => ∫ x, F n x ∂μ.prod μ) atTop
      (𝓝 (∫ x, Function.uncurry f x ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => hC (timeSample n x.1,timeSample n x.2) ⟨timeSample_mem _ _, timeSample_mem _ _⟩) ?_
    filter_upwards [ha] with x hx
    exact (hf.tendsto x).comp ((timeSample_limit hx.1).prodMk_nhds (timeSample_limit hx.2))
  simp_rw [fun n => integral_prod _ (hi n), integral_prod _ hj] at hl
  simp_rw [intervalIntegral.integral_of_le zero_le_one, time_quadrature]
  exact hl


end
end Landau.Sharp
