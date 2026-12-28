module
public import Sharp.Poly28Product
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def form (M : Space d) (f : Scalar d) (x : Space d) :=
  (∑ i, M i * (D i f x)^2) + 1/order d * half (fun i j => (rot i j f x)^2)

theorem X_square (a : Channel d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    X a (X a (fun v => f v ^ 2)) x = 2 * f x * X a (X a f) x + 2 * (X a f x)^2 := by
  have he : X a (fun v => f v ^ 2) =
      fun v => X a f v * f v + f v * X a f v := by
    funext v
    simp only [pow_two]
    exact X_mul a hf hf v
  rw [he,X_add a (by fun_prop) (by fun_prop),X_mul a (smooth_X a hf) hf,
    X_mul a hf (smooth_X a hf)]
  ring

theorem product_square (M : Space d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Velocity.backward M (fun v => f v ^ 2) x =
      2 * f x * Velocity.backward M f x + 2 * form M f x := by
  let w := weights M (order d)
  have ht : (∑ a, w a * (X a f x)^2) = form M f x := by
    unfold w
    rw [sum_weights]
    rfl
  have he : laplace w (fun v => f v ^ 2) x =
      2 * f x * laplace w f x + 2 * form M f x := by
    rw [← ht]
    simp only [laplace,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [X_square _ hf]
    ring
  have hu : Velocity.euler (fun v => f v ^ 2) x = 2 * f x * Velocity.euler f x := by
    simp only [pow_two]
    rw [euler_mul hf hf]
    ring
  unfold Velocity.backward
  rw [he,hu]
  dsimp [w]
  ring

#print axioms product_square

end Dual

end
end Landau.Sharp
