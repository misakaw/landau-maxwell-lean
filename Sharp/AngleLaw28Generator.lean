module
public import Landau.Backward
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AngleLaw28

open Landau.Angular

theorem rot_reverse (f : Space 2 → ℝ) (v : Space 2) :
    rot 1 0 f v = -rot 0 1 f v := by
  unfold rot
  ring

theorem rot_diagonal (f : Space 2 → ℝ) (i : Fin 2) (v : Space 2) :
    rot i i f v = 0 := by
  unfold rot
  ring

theorem rot_neg (f : Space 2 → ℝ) (i j : Fin 2) (v : Space 2) :
    rot i j (fun x => -f x) v = -rot i j f v := by
  unfold rot
  simp [D]
  ring

theorem half_rotation2 (f : Space 2 → ℝ) (v : Space 2) :
    (1 / order 2) * half (fun i j => rot i j (rot i j f) v) =
      rot 0 1 (rot 0 1 f) v := by
  have horder : order 2 = 1 := by norm_num [order]
  have hhalf : half (fun i j => rot i j (rot i j f) v) =
      rot 0 1 (rot 0 1 f) v := by
    unfold half
    simp only [Fin.sum_univ_two]
    have h00 : rot 0 0 (rot 0 0 f) v = 0 := by simp [rot_diagonal]
    have h01 : rot 0 1 (rot 0 1 f) v = rot 0 1 (rot 0 1 f) v := rfl
    have h10 : rot 1 0 (rot 1 0 f) v = rot 0 1 (rot 0 1 f) v := by
      calc
        rot 1 0 (rot 1 0 f) v = rot 1 0 (fun x => -rot 0 1 f x) v := by
          rw [show rot 1 0 f = fun x => -rot 0 1 f x from funext (rot_reverse f)]
        _ = -rot 1 0 (rot 0 1 f) v := rot_neg _ _ _ _
        _ = rot 0 1 (rot 0 1 f) v := by rw [rot_reverse]; ring
    have h11 : rot 1 1 (rot 1 1 f) v = 0 := by simp [rot_diagonal]
    rw [h00, h01, h10, h11]
    ring
  rw [horder, hhalf]
  norm_num

/-- In two dimensions the rotational part of the Maxwell backward
generator is exactly the second angular derivative. -/
theorem backward_planar (M : Fin 2 → ℝ) (f : Space 2 → ℝ)
    (v : Space 2) :
    backward M f v =
      (∑ i, M i * D i (D i f) v) + rot 0 1 (rot 0 1 f) v -
        (v 0 * D 0 f v + v 1 * D 1 f v) := by
  unfold backward
  rw [laplace_weights, half_rotation2]
  simp only [Fin.sum_univ_two, euler]

#print axioms backward_planar

end AngleLaw28
end
end Landau.Sharp
