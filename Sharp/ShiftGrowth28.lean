module
public import Sharp.ShiftWork28
public import Sharp.ShiftEntropy28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

def energy (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (z : ℝ) :=
  Moving.H (law (field ρ q Y V z))

theorem Model.growth (h : Model ρ q Y V) (hd : 2 ≤ d)
    (hY : ∀ i, MemLp (fun w => Y w i) 2 ρ) (z : ℝ) :
    HasDerivAt (energy ρ q Y V) (total ρ q Y V z).val z := by
  have hs := sq_pos_of_pos h.pos
  have := normalNoise_prob d hs
  have : IsProbabilityMeasure (samples ρ q d) := by unfold samples; infer_instance
  exact logMix_entropy_derivative (P := samples ρ q d) (R := centers ρ q Y V)
    hd _ hs h.centers_prob (h.centers_second hY) (readout q Y V) (rate q V)
    (readout_sub q Y V) h.readout_law _ h.continuous_total (h.work hY) z

theorem flat_even {H : ℝ → ℝ} {g : ℝ} (hh : HasDerivAt H g 0)
    (he : ∀ z, H (-z) = H z) : g = 0 := by
  have h₀ : HasDerivAt H g (-(0:ℝ)) := by simpa using hh
  have hk : HasDerivAt (fun z => H (-z)) (g * (-1)) 0 :=
    h₀.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  rw [show (fun z => H (-z)) = H from funext he] at hk
  linarith only [hh.unique hk]

theorem Model.full (h : Model ρ q Y V) (hd : 2 ≤ d)
    (hY : ∀ i, MemLp (fun w => Y w i) 2 ρ) {H : ℝ → ℝ} {B : ℝ}
    (hB : quota d (moment6 ρ V) ≤ B)
    (hH : energy ρ q Y V = H) (he : ∀ z, H (-z) = H z) :
    Control H (fun z => (total ρ q Y V z).val) (fun z => (total ρ q Y V z).first) B := by
  have hg := h.growth hd hY
  rw [hH] at hg
  exact h.control hB hg (flat_even (hg 0) he)

#print axioms Model.full

end Shift

end
end Landau.Sharp
