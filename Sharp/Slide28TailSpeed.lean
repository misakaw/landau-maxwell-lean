module
public import Sharp.Slide28Window
public import Sharp.ShiftVelocity28
public import Sharp.ScaleCov28Formula

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Prompt
namespace Slide

/-- Exact squared fluctuation of the common-record response to a fixed
label displacement.  The deterministic part of the response is
`exp (-2*t) * z`; after centering, the coordinate variances sum to the
isotropic amount `exp (-2*t) * scale t * |z|^2`. -/
theorem residual_speed_sq (E : Experiment 3) (μ₀ : Measure (Space 3))
    (hn : Standard μ₀) {t : ℝ} (ht : 0 < t) (z : Space 3) :
    (∑ i : Fin 3, ∫ w : Records 3,
      (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) =
        Real.exp (-2*t) * scale t * r2 z := by
  have hrate : clockRate t t = 2*t := by
    unfold clockRate
    rw [Real.mul_self_sqrt ht.le]
    ring
  have haxis : clockAxisRate 3 t t = 2*(2+(order 3)⁻¹)*t := by
    unfold clockAxisRate
    rw [Real.mul_self_sqrt ht.le]
    ring
  have haxis' : clockAxisRate 3 t t = 5*t := by
    rw [haxis]
    norm_num [order]
  let A : ℝ := (Real.exp (-clockRate t t)-Real.exp (-clockAxisRate 3 t t))/3
  let B : ℝ := Real.exp (-clockAxisRate 3 t t)-Real.exp (-2*t)*Real.exp (-2*t)
  have hmoment (i : Fin 3) :
      (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) =
        A*r2 z+B*(z i)^2 := by
    have h := Shift.sectionResidual_mean E (by omega) hn z i t t ht ht
    calc
      (∫ w : Records 3, (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) =
          (Real.exp (-clockRate t t)-Real.exp (-clockAxisRate 3 t t))/3*r2 z +
            (Real.exp (-clockAxisRate 3 t t)-Real.exp (-2*t)*Real.exp (-2*t))*(z i)^2 := by
        norm_num at h ⊢
        simpa only [pow_two] using h.value
      _ = A*r2 z+B*(z i)^2 := by rfl
  calc
    (∑ i : Fin 3, ∫ w : Records 3,
        (Shift.sectionResidual E μ₀ t i w z)^2 ∂E.P) =
      ∑ i : Fin 3, (A*r2 z+B*(z i)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hmoment i
    _ = 3*A*r2 z+B*r2 z := by
      simp [Finset.sum_add_distrib, r2, ← Finset.mul_sum]
      ring
    _ = Real.exp (-2*t)*scale t*r2 z := by
      dsimp [A,B]
      rw [hrate,haxis']
      unfold scale
      ring_nf

end Slide
end Prompt
end Dual
end
end Landau.Sharp
