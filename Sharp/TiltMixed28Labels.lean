module
public import Sharp.TiltMixed28Discrete
public import Sharp.PlaneBlend28Labels
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


variable {m : ℕ} {A : Cloud (Fin m) 2} {i j : Fin 2} {y : ℝ}

def axial (A : Cloud (Fin m) 2) (j : Fin 2) (k : Fin m) : ℝ := A.z k j
def lateral (A : Cloud (Fin m) 2) (i : Fin 2) (t : ℝ) (k : Fin m) : ℝ :=
  A.z k i / Real.sqrt (scale t)

structure Labels (p a z : Fin m → ℝ) (D y : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  mass : ∑ k, p k = 1
  first : ∑ k, p k*(a k)^2 = D
  side : ∑ k, p k*(z k)^2 = y
  cross : ∑ k, p k*(a k*z k) = 0

/-- The axial second moment and the transverse second moment here
always come from the terminal cloud. -/
theorem cloud_labels (ha : Standard A.start) (hj : i ≠ j) (ht : 0 < t)
    (hy : scale t*y = diffusivity A.start j) :
    Labels A.p (axial A j) (lateral A i t) (2-scale t*y) y := by
  have h := (scale_range ht).1
  refine ⟨fun k => (A.positive k).le,A.total,?_,?_,?_⟩
  · unfold axial
    rw [← A.diagonal_start,hy,Blur.Plane.temp_two rfl]
  · unfold lateral
    simp only [div_pow,Real.sq_sqrt h.le,← mul_div_assoc,← Finset.sum_div]
    rw [← A.diagonal_start,Blur.plane_side ha j i hj,← hy,mul_div_cancel_left₀ _ h.ne']
  unfold lateral axial
  simp only [← mul_div_assoc,← Finset.sum_div]
  have hi := ha.diagonalized j i hj.symm
  rw [rawMoment,A.integral_start] at hi
  rw [hi,zero_div]

#print axioms cloud_labels

end TiltMixed

end
end Landau.Sharp
