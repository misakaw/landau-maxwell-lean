module
public import Sharp.PinEnergy
public import Sharp.ShiftedGaussian
public import Sharp.BridgeTrace
public import Sharp.NormalTest
public import Sharp.EnergyExhaustion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}

def coeffVector (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (i : Fin N) := Y i ω

structure NormalCoeffs (Y : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ N, AEMeasurable (coeffVector Y N) P
  law : ∀ N, P.map (coeffVector Y N) = Measure.pi (fun _ : Fin N => gaussianReal 0 1)

def modePower (z w : ℝ) (n : ℕ) (x : ℝ) :=
  bridgeScale n * (x + sineShift z w n)^2

theorem coeff_law (hY : NormalCoeffs Y P) (n : ℕ) :
    AEMeasurable (Y n) P ∧ P.map (Y n) = gaussianReal 0 1 := by
  let i : Fin (n+1) := ⟨n,by omega⟩
  have hm : Measurable (Function.eval i : (Fin (n+1) → ℝ) → ℝ) := measurable_pi_apply i
  refine ⟨hm.comp_aemeasurable (hY.measurable (n+1)),?_⟩
  change P.map (Function.eval i ∘ coeffVector Y (n+1)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hY.measurable _), hY.law]
  exact (measurePreserving_eval (fun _ : Fin (n+1) => gaussianReal 0 1) i).map_eq

theorem mode_mean (hY : NormalCoeffs Y P) (z w : ℝ) (n : ℕ) :
    Integrable (fun ω => modePower z w n (Y n ω)) P ∧
      (∫ ω, modePower z w n (Y n ω) ∂P) = bridgeScale n * (1 + sineShift z w n ^ 2) := by
  have hg : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  obtain ⟨hi,he⟩ := shifted_square hg integral_id_gaussianReal (sineShift z w n) 1
  rw [covariance_self hg.aemeasurable, variance_id_gaussianReal] at he
  have hf : (fun x => modePower z w n x) =
      (fun x => bridgeScale n * (sineShift z w n + 1 * id x)^2) := by
    funext x; simp [modePower, add_comm]
  have hm : Measurable (modePower z w n) := by unfold modePower; fun_prop
  obtain ⟨hmY,hY'⟩ := coeff_law hY n
  change Integrable (modePower z w n ∘ Y n) P ∧ _
  rw [← integrable_map_measure hm.aestronglyMeasurable hmY,
    ← integral_map hmY hm.aestronglyMeasurable, hY']
  change Integrable (fun x => modePower z w n x) _ ∧ (∫ x, modePower z w n x ∂_) = _
  rw [hf]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul, he]
  simp [add_comm]

theorem powers_exhaust (hY : NormalCoeffs Y P) {z w : ℝ} {E : Ω → ℝ}
    (hi : Integrable E P) (he : (∫ ω, E ω ∂P) ≤ z^2 + z*w + w^2/3 + 1/3)
    (hb : ∀ᵐ ω ∂P, ∀ N, ∑ n ∈ Finset.range N, modePower z w n (Y n ω) ≤ E ω) :
    ∀ᵐ ω ∂P, HasSum (fun n => modePower z w n (Y n ω)) (E ω) := by
  refine energy_exhaustion hi he (fun n => (mode_mean hY z w n).1)
    (fun n _ => mul_nonneg (scales_bridge.nonneg n) (sq_nonneg _)) ?_ hb
  simp_rw [fun n => (mode_mean hY z w n).2]
  exact bridge_trace z w

end
end Landau.Sharp
