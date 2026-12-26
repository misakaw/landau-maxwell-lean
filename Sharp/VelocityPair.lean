module
public import Sharp.PositiveInformation
public import Sharp.ObservationCross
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

omit [IsProbabilityMeasure P] in
/-- Cost of replacing an optimal score by its observation through a
Gaussian channel, tested against any square-integrable velocity. -/
theorem velocity_pair_error {U S V : Ω → ℝ} (hu : MemLp U 2 P) (hs : MemLp S 2 P)
    (hv : MemLp V 2 P)
    (h₀ : Mean P a (fun z => U z ^ 2)) (h₁ : Mean P b (fun z => S z ^ 2))
    (hc : Mean P (-r*b) (fun z => U z * S z)) :
    |(∫ z, U z * V z ∂P) + (∫ z, S z * (r * V z) ∂P)| ≤
      Real.sqrt (a-r^2*b) * Real.sqrt (∫ z, V z ^ 2 ∂P) := by
  have hm : Mean P (a-r^2*b) (fun z => (U z + r * S z)^2) := by
    refine (((h₀.add (hc.scale (2*r))).add (h₁.scale (r^2))).change_value
      (by ring : a+2*r*(-r*b)+r^2*b = a-r^2*b)).congr fun z => ?_
    ring
  have h : MemLp (fun z => U z + r*S z) 2 P := hu.add (hs.const_mul r)
  have h₂ := integral_mul_cauchy_schwarz h hv
  have he : (∫ z, (U z+r*S z)*V z ∂P) =
      (∫ z, U z * V z ∂P) + (∫ z, S z * (r * V z) ∂P) := by
    have hA : Integrable (fun z => U z*V z) P := hu.integrable_mul hv
    have hB : Integrable (fun z => S z*(r*V z)) P := hs.integrable_mul (hv.const_mul r)
    rw [← integral_add hA hB]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [he,hm.value] at h₂
  exact h₂

end
end Landau.Sharp
