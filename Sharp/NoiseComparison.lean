module
public import Sharp.NoiseIncrease
public import Sharp.CellEntropy
public import Sharp.BridgeAverage
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem noise_submodular {f : ℝ → ℝ} (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hf : EntropyDensity f)
    (hP : EntropyDensity (shiftNoise P f))
    (hQ : EntropyDensity (shiftNoise Q f))
    (hPQ : EntropyDensity (shiftNoise P (shiftNoise Q f))) :
    lineEntropy (shiftNoise P (shiftNoise Q f)) - lineEntropy (shiftNoise Q f) ≤
    lineEntropy (shiftNoise P f) - lineEntropy f := by
  obtain ⟨L,hL⟩ := hf.bounded
  have h₁ := shift_average P _ hQ.energy_measurable hQ.finite
  have h₂ := shift_average Q _ hP.energy_measurable hP.finite
  have h₃ := double_shift_average P Q _ hf.energy_measurable hf.finite
  have hu := integral_mono (h₁.1.add h₂.1) (h₃.1.add hPQ.finite)
  have h : (∫ z, (∫ x, lineEnergy (shiftNoise Q f) (z-x) ∂P) +
      ∫ y, lineEnergy (shiftNoise P f) (z-y) ∂Q) ≤
      ∫ z, (∫ x, ∫ y, lineEnergy f (z-x-y) ∂Q ∂P) +
        lineEnergy (shiftNoise P (shiftNoise Q f)) z := by
    apply hu
    intro z
    have ht : Measurable (Function.uncurry (fun x y : ℝ => f (z-x-y))) :=
      hf.measurable.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
    have hcell := cell_entropy P Q (fun x y => f (z-x-y)) ht (L := L)
      (fun _ _ => hf.positive _) (fun _ _ => hL _)
    have he (y : ℝ) : (∫ x, f (z-x-y) ∂P) = shiftNoise P f (z-y) := by
      unfold shiftNoise
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [sub_right_comm])
    dsimp only at hcell
    simp only [he] at hcell
    exact hcell
  rw [integral_add h₁.1 h₂.1,integral_add h₃.1 hPQ.finite,h₁.2,h₂.2,h₃.2] at h
  unfold lineEntropy
  linarith only [h]

theorem noise_diminishing {p : ℝ → ℝ → ℝ → ℝ} (hp : NoiseFamily p) :
    DiminishingGain (noiseEntropy p) := by
  intro r s l t hr hs hl ht
  obtain ⟨P,hP,hp₁⟩ := hp.first r s hr hs
  obtain ⟨Q,hQ,hp₂⟩ := hp.second l t hl ht
  have ht' := hl.trans ht
  have hs' := hr.trans hs
  have hf := hp.density r l hr hl
  have h₁ := hp.density s l hs' hl
  have h₂ := hp.density r t hr ht'
  have h₃ := hp.density s t hs' ht'
  rw [hp₁ l hl] at h₁
  rw [hp₁ t ht'] at h₃
  unfold noiseEntropy
  rw [hp₁ t ht',hp₁ l hl]
  refine ⟨sub_nonneg.mpr (noise_increase h₂ h₃),?_⟩
  rw [hp₂ r hr] at h₂ h₃ ⊢
  exact noise_submodular P Q hf h₁ h₂ h₃

#print axioms noise_submodular
#print axioms noise_diminishing

end
end Landau.Sharp
