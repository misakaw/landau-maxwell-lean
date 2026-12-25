module
public import Sharp.Dominant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



/-- All entropy integrals are with respect to Lebesgue measure on the line. -/
def lineEnergy (f : ℝ → ℝ) (z : ℝ) := f z * Real.log (f z)
def lineEntropy (f : ℝ → ℝ) := -(∫ z, lineEnergy f z)
def shiftNoise (P : Measure ℝ) (f : ℝ → ℝ) (z : ℝ) := ∫ x, f (z-x) ∂P

structure EntropyDensity (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  positive : ∀ x, 0 < f x
  bounded : ∃ L, ∀ x, f x ≤ L
  finite : Integrable (lineEnergy f) volume

theorem EntropyDensity.energy_measurable {f : ℝ → ℝ} (h : EntropyDensity f) :
    Measurable (lineEnergy f) :=
  h.measurable.mul (Real.measurable_log.comp h.measurable)

/-- Each of the two parameters acts by adding independent noise.
No entropy order or sign condition appears in these premises. -/
structure NoiseFamily (p : ℝ → ℝ → ℝ → ℝ) : Prop where
  density : ∀ r l, 0 ≤ r → 0 ≤ l → EntropyDensity (p r l)
  first : ∀ r s, 0 ≤ r → r ≤ s → ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    ∀ l, 0 ≤ l → p s l = shiftNoise P (p r l)
  second : ∀ l t, 0 ≤ l → l ≤ t → ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
    ∀ r, 0 ≤ r → p r t = shiftNoise Q (p r l)

def noiseEntropy (p : ℝ → ℝ → ℝ → ℝ) (r l : ℝ) := lineEntropy (p r l)

end
end Landau.Sharp
