module
public import Sharp.NoiseFamily
public import Sharp.ShiftAverage
public import Sharp.CellJensen
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem noise_increase {f : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hf : EntropyDensity f) (hP : EntropyDensity (shiftNoise P f)) :
    lineEntropy f ≤ lineEntropy (shiftNoise P f) := by
  obtain ⟨L,hL⟩ := hf.bounded
  have ht := shift_average P _ hf.energy_measurable hf.finite
  unfold lineEntropy
  apply neg_le_neg
  rw [← ht.2]
  refine integral_mono hP.finite ht.1 fun z => ?_
  exact cell_jensen P (fun x => f (z-x))
    (hf.measurable.comp (measurable_const.sub measurable_id))
    (fun x => hf.positive _) (fun x => hL _)

#print axioms noise_increase

end
end Landau.Sharp
