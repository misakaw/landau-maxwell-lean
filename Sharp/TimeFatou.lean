module
public import Sharp.TimeQuadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → ℝ}

theorem real_fatou_bound {g : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (f ω)))
    (hi : ∀ n, Integrable (g n) P) (hn : ∀ n ω, 0 ≤ g n ω)
    (ht : Tendsto (fun n => ∫ ω, g n ω ∂P) atTop (𝓝 b)) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ b := by
  have hf := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hi n).aemeasurable) h
  have hp : 0 ≤ᵐ[P] f := by
    filter_upwards [h] with ω hω
    exact ge_of_tendsto hω (Eventually.of_forall fun n => hn n ω)
  have hb : 0 ≤ b :=
    ge_of_tendsto ht (Eventually.of_forall fun n => integral_nonneg (hn n))
  let G := fun n ω => ENNReal.ofReal (g n ω)
  have hs : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal b := by
    have hl : (fun ω => ENNReal.ofReal (f ω)) =ᵐ[P]
        fun ω => liminf (fun n => G n ω) atTop := by
      filter_upwards [h] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hl]
    refine (lintegral_liminf_le' (f := G) (fun n =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable)).trans ?_
    have hlim : Tendsto (fun n => ∫⁻ ω, G n ω ∂P) atTop (𝓝 (ENNReal.ofReal b)) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp ht).congr fun n =>
        ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))
    exact hlim.liminf_eq.le
  have hin := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hp).mp
    (ne_of_lt (hs.trans_lt ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal hin hp] at hs
  exact ⟨hin,(ENNReal.ofReal_le_ofReal_iff hb).mp hs⟩

/-- An upper bound from the finite-dimensional second moments without
postulating joint path measurability or integrability of the maximum. -/
theorem path_energy_le (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {m : ℝ → ℝ} (hm : Continuous m)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun ω => X t ω ^ 2) P)
    (he : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ^ 2 ∂P) = m t) :
    Integrable (fun ω => ∫ t in (0:ℝ)..1, X t ω ^ 2) P ∧
      (∫ ω, ∫ t in (0:ℝ)..1, X t ω ^ 2 ∂volume ∂P) ≤ ∫ t in (0:ℝ)..1, m t := by
  let F := fun n t ω => timeWeight n t * X t ω ^ 2
  have hF (n : ℕ) (t : ℝ) (ht : t ∈ timeNodes n) : Integrable (F n t) P :=
    (hi t (timeNode_mem ht)).const_mul _
  apply real_fatou_bound (g := fun n ω => ∑ t ∈ timeNodes n, F n t ω)
  · filter_upwards [hx] with ω hω
    exact time_limit _ (hω.pow 2)
  · intro n
    exact integrable_finsetSum _ (hF n)
  · intro n ω
    exact Finset.sum_nonneg fun t _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  · refine (time_limit m hm).congr fun n => ?_
    rw [integral_finsetSum _ (hF n)]
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold F
    rw [integral_const_mul, he t (timeNode_mem ht)]


end
end Landau.Sharp
