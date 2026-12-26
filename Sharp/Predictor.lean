module
public import Sharp.KernelObserved
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

def predictorCost (P : Measure Ω) (μ : Measure (Space d)) (Y V : Ω → Space d)
    (A : Fin d → ℝ) (b : ℝ) (F G : Fin d → BTest d) :=
  (∑ i, ∫ ω, G i (Y ω) ∂P) +
    displacementCost P μ Y (fun ω i => V ω i-F i (Y ω)) A b

theorem predictor_zero (P : Measure Ω) (μ : Measure (Space d)) (Y V : Ω → Space d)
    (A : Fin d → ℝ) (b : ℝ) :
    predictorCost P μ Y V A b 0 0 = displacementCost P μ Y V A b := by
  simp [predictorCost]

theorem forced_predictor (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (B : ℝ) {K : ℝ} (hk : K < dissipationAt ν t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Ω → Space d,
      MeasurePreserving (travel Y V h) P (ν (t+h)) →
      speedSq P V ≤ B → ∀ (A : Fin d → ℝ) (δ : ℝ), MinDiffusion (ν 0) δ →
      ∀ F G : Fin d → BTest d, (∀ i, KernelPair (.inl i) (F i) (G i)) →
        K < predictorCost P (ν t) Y V A (bandClock d δ t) F G := by
  obtain ⟨U,hu,hc⟩ := (score_minimum hv.dim hv ht hy).1
  have hn := hv.normal t ht.le
  have := hn.prob
  obtain ⟨_,he,_⟩ := hv.regular (static_estimate hv.dim) ht
  have ha : ν t ≪ volume := by rw [he]; exact density_ac _
  filter_upwards [forced_raw_work hv ht hy hu hc B hk,self_mem_nhdsWithin] with h hF hh
  intro V hz hb A δ hm F G hfg
  rw [predictorCost,displacementCost,← Finset.sum_add_distrib]
  apply (hF V hz hb).trans_le
  apply Finset.sum_le_sum
  intro i _
  have hw := step_velocity_mem hv ht hy hh hz i
  rw [corrected_work hy hu (hfg i) hw]
  refine add_le_add le_rfl ?_
  exact projected_work (hn.diagonal_pos i ha) (hu (.inl i)).1
    (hn.velocity i |>.comp_measurePreserving hy) (hw.sub ((test_mem (ν t) (F i)).comp_measurePreserving hy))
    (score_coordinate hn hy hu i) ((hn.mean_second i).preserving hy).value
    (score_clock hv ht hy hu hc hm i) (A i)

end
end Landau.Sharp
