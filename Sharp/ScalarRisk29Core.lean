module
public import Sharp.FrameLaw29Assemble
public import Sharp.ShadowLaw29Rates
public import Sharp.TangentGap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false

namespace ScalarRisk

variable {q : ℕ} {k : Fin (q+1)}

def direction (O : FrameLaw.Frame k) (x : Space (q+1)) : Space q :=
  Tangent.side k (FrameLaw.matrix O *ᵥ x)

def observation (S : ℝ) (O : FrameLaw.Frame k) (x : Space (q+1))
    (w : Space q) : Space q :=
  direction O x + Real.sqrt (S/2) • w

def linearPredictor (ρ R : ℝ) (ξ y : Space q) : ℝ :=
  ρ * (ξ ⬝ᵥ y) + R * (1-ρ^2)

def radialPredictor (q : ℕ) (S R : ℝ) (y : Space q) : ℝ :=
  (y ⬝ᵥ y + R - (q:ℝ)*S) / 2

@[fun_prop] theorem linearPredictor_continuous (ρ R : ℝ) (ξ : Space q) :
    Continuous (linearPredictor ρ R ξ) := by
  unfold linearPredictor
  fun_prop

@[fun_prop] theorem radialPredictor_continuous (q : ℕ) (S R : ℝ) :
    Continuous (radialPredictor q S R) := by
  unfold radialPredictor
  fun_prop

theorem direction_norm_sq (O : FrameLaw.Frame k) (x : Space (q+1))
    (hx : x k = 0) : r2 (direction O x) = r2 x := by
  have hcoord : (FrameLaw.matrix O *ᵥ x) k = 0 := by
    rw [Hinge.Fixed.coord (FrameLaw.fixed O)]
    exact hx
  have hside := Tangent.side_r2 k (FrameLaw.matrix O *ᵥ x)
  rw [hcoord] at hside
  simp at hside
  calc
    r2 (direction O x) = r2 (FrameLaw.matrix O *ᵥ x) := by
      simpa [direction] using hside.symm
    _ = r2 x := by
      simpa [r2, dotProduct, pow_two] using Hinge.Fixed.dot (FrameLaw.fixed O) x x

end ScalarRisk
end
end Landau.Sharp
