module
public import Sharp.TimeFatou
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Equality in a pathwise series bound from matching expected energy.
The pointwise total is obtained from the finite bounds. -/
theorem energy_exhaustion {Y : ℕ → Ω → ℝ} {E : Ω → ℝ} {b : ℝ}
    (hi : Integrable E P) (he : (∫ ω, E ω ∂P) ≤ b)
    (hy : ∀ i, Integrable (Y i) P)
    (hn : ∀ i ω, 0 ≤ Y i ω)
    (ht : HasSum (fun i => ∫ ω, Y i ω ∂P) b)
    (hb : ∀ᵐ ω ∂P, ∀ N, ∑ i ∈ Finset.range N, Y i ω ≤ E ω) :
    ∀ᵐ ω ∂P, HasSum (fun i => Y i ω) (E ω) := by
  let S := fun N ω => ∑ i ∈ Finset.range N, Y i ω
  let T := fun ω => ∑' i, Y i ω
  have hS (N : ℕ) : Integrable (S N) P :=
    integrable_finsetSum _ fun i _ => hy i
  have hsum : ∀ᵐ ω ∂P, Summable (fun i => Y i ω) := by
    filter_upwards [hb] with ω h
    exact summable_of_sum_range_le (fun i => hn i ω) h
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => S N ω) atTop (𝓝 (T ω)) := by
    filter_upwards [hsum] with ω h
    exact h.hasSum.tendsto_sum_nat
  have hle : T ≤ᵐ[P] E := by
    filter_upwards [hb,hlim] with ω h hl
    exact le_of_tendsto hl (Eventually.of_forall h)
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hS n).aemeasurable) hlim
  have htI : Integrable T P := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [hle] with ω h
    rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ T ω from tsum_nonneg fun i => hn i ω)]
  have heq : (∫ ω, T ω ∂P) = b := by
    have hdom : ∀ N, ∀ᵐ ω ∂P, ‖S N ω‖ ≤ E ω := by
      intro N
      filter_upwards [hb] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ S N ω from
        Finset.sum_nonneg fun i _ => hn i ω)]
      exact h N
    apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence E
      (fun n => (hS n).aestronglyMeasurable) hi hdom hlim)
    exact ht.tendsto_sum_nat.congr fun n =>
      (integral_finsetSum _ (fun i _ => hy i)).symm
  have hfinal := (integral_eq_iff_of_ae_le htI hi hle).mp
    (le_antisymm (integral_mono_ae htI hi hle) (he.trans_eq heq.symm))
  filter_upwards [hfinal, hsum] with ω h hω
  rw [← h]
  exact hω.hasSum

end
end Landau.Sharp
