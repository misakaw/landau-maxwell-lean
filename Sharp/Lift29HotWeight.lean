module
public import Sharp.Lift29HotShift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

abbrev Form (d : ℕ) := Scalar d →ₗ[ℝ] ℝ

/-- A bound on the second moment of the scalar weight. Only polynomial
tests are needed to move the energy. -/
def Capacity (μ : Measure (Space d)) (W : Form d) (F : ℝ) : Prop :=
  ∀ {n : ℕ} {f : Scalar d}, Poly n f → ∀ l : ℝ, 0 < l →
    0 ≤ (1/l)*(∫ x, (f x)^2 ∂μ) + 2*W f + l*F

variable {W : Form d} {F : ℝ}

theorem cap_of_square (h : ∀ {n : ℕ} {f : Scalar d}, Poly n f →
    (W f)^2 ≤ F*(∫ x, (f x)^2 ∂μ)) (hF : 0 < F) : Capacity μ W F := by
  intro n f hf l hl
  apply le_of_mul_le_mul_left _ (mul_pos hl hF)
  rw [mul_zero]
  field_simp
  nlinarith only [h hf,sq_nonneg (W f + l*F)]

theorem form_current (W : Form d) (k i : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) :
    W (current i k p c f) = W (rot k i (D i f)) -
      p i*((1/p k)*W (D k f) + c/2*W (fun x => x k)) := by
  have hs : current i k p c f =
      rot k i (D i f) - p i • ((1/p k) • D k f + (c/2) • (fun x => x k)) := rfl
  rw [hs,map_sub,map_smul,map_add,map_smul,map_smul]
  rfl

theorem reverse_one (hw : Capacity μ W F) (hl : 0 < p i)
    (hi : i ≠ k) (hf : Poly n f) (c : ℝ) :
    0 ≤ (∫ x, axialBox i p c f x k ∂μ) + 2*W (rot k i (D i f)) +
      p i*(F - 2*(1/p k)*W (D k f) - c*W (fun x => x k)) := by
  have h := hw (current_poly i k p c hf) _ hl
  simp_rw [axialBox_eq (Ne.symm hi)]
  rw [integral_const_mul]
  rw [form_current] at h
  linarith only [h]

#print axioms reverse_one

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
