module
public import Sharp.ScalarRisk29Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false

namespace ScalarRisk

variable {q : ℕ} {k : Fin (q+1)}

theorem side_dot (v w : Space (q+1)) :
    v ⬝ᵥ w = v k * w k + Tangent.side k v ⬝ᵥ Tangent.side k w := by
  rw [dotProduct]
  rw [Fin.sum_univ_succAbove (fun i : Fin (q+1) => v i * w i) k]
  simp [Tangent.side, dotProduct]

theorem direction_dot_ambient (O : FrameLaw.Frame k) (x z : Space (q+1))
    (hx : x k = 0) (hz : z k = 0) :
    direction O x ⬝ᵥ Tangent.side k z =
      (FrameLaw.matrix O *ᵥ x) ⬝ᵥ z := by
  have hu : (FrameLaw.matrix O *ᵥ x) k = 0 := by
    rw [Hinge.Fixed.coord (FrameLaw.fixed O)]
    exact hx
  rw [direction]
  rw [side_dot (k:=k) (v:=FrameLaw.matrix O *ᵥ x) (w:=z)]
  rw [hu, hz]
  simp

theorem side_radius (x : Space (q+1)) (hx : x k = 0) :
    r2 (Tangent.side k x) = r2 x := by
  have h := Tangent.side_r2 k x
  rw [hx] at h
  simpa using h.symm

theorem axes_mean_inner {T : ℝ} {μ : Measure (FrameLaw.Frame k)}
    [IsProbabilityMeasure μ] (ho : FrameLaw.Axes T μ)
    (x : Space (q+1)) (hx : x k = 0) :
    (∫ O, direction O x ⬝ᵥ Tangent.side k x ∂μ) =
      Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T * r2 x := by
  have hp : ∀ O : FrameLaw.Frame k,
      direction O x ⬝ᵥ Tangent.side k x =
        (FrameLaw.matrix O *ᵥ x) ⬝ᵥ x :=
    fun O => direction_dot_ambient O x x hx hx
  rw [integral_congr_ae (ae_of_all _ hp), ho.first x hx x]
  have hdot : x ⬝ᵥ x = r2 x := by simp [r2, dotProduct, pow_two]
  rw [hdot]

theorem axes_second_inner {T : ℝ} {μ : Measure (FrameLaw.Frame k)}
    [IsProbabilityMeasure μ] (ho : FrameLaw.Axes T μ)
    (x : Space (q+1)) (hx : x k = 0) :
    (∫ O, (direction O x ⬝ᵥ Tangent.side k x)^2 ∂μ) =
      (Vista.rho (Dual.SplitHeat.BeamModel.beta (q+1)) T ^ 2 +
        Vista.deviation (Dual.SplitHeat.BeamModel.beta (q+1)) T) * (r2 x)^2 := by
  have hp : ∀ O : FrameLaw.Frame k,
      (direction O x ⬝ᵥ Tangent.side k x)^2 =
        ((FrameLaw.matrix O *ᵥ x) ⬝ᵥ x)^2 := by
    intro O
    rw [direction_dot_ambient O x x hx hx]
  rw [integral_congr_ae (ae_of_all _ hp), ho.second x hx]
  have hdot : x ⬝ᵥ x = r2 x := by simp [r2, dotProduct, pow_two]
  rw [hdot]
  unfold Vista.deviation
  ring

end ScalarRisk
end
end Landau.Sharp
