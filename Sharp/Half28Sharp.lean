module
public import Sharp.Half28Path
public import Sharp.Half28Orth
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

variable [IsProbabilityMeasure P]

/-- An affine variation of the mixing centers. The Gaussian component
is sampled independently and the score estimate is taken after mixing. -/
theorem affine (hd : 2 ≤ d) (hb : 0 < β) {R : Curve d} {F : ℝ → ℝ}
    (Y : ℝ → Ω → Space d) (W : Ω → Space d)
    (hp : ∀ z, IsProbabilityMeasure (R z)) (hm : ∀ z, SecondMoments (R z))
    (hl : ∀ z, MeasurePreserving (Y z) P (R z))
    (he : ∀ z, Moving.H (law (logMix (R z) 1 β)) = F z)
    (hv : ∀ p q w, Y q w - Y p w = (q-p) • W w)
    (hf : DifferentiableAt ℝ F a) :
    (2*deriv F a)^2 ≤ d*β⁻¹*speedSq P W := by
  rw [pair hd hb Y W hp hm hl he hv hf]
  let scores (i : Fin d) :=
    2*∫ x, D i (logMix (R a) 1 β) (observe (Y a) 1 x)*W x.1 i ∂P.prod (normalNoise d β)
  have hh (i : Fin d) : scores i ^ 2 ≤ β⁻¹*(∫ x, (W x i)^2 ∂P) :=
    coordinate (hm a) (hl a) hb (speed_mem Y W hm hl hv i) i
  unfold workPair
  rw [Finset.mul_sum]
  change (∑ i, scores i)^2 ≤ _
  calc
    _ ≤ (d:ℝ) * ∑ i, scores i^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=scores))
    _ ≤ (d:ℝ) * ∑ i, β⁻¹*(∫ x, (W x i)^2 ∂P) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hh i) (by positivity)
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc,speedSq]

#print axioms affine

end Half

end
end Landau.Sharp
