module
public import Sharp.Quadrature29Normal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quadrature
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {p q : Space d → ℝ} {U : Readout d}
    {x y : Space d} {k i j : Fin d}
open ProbabilityTheory
open scoped NNReal
variable {R : Rule d}

theorem std_first (i : Fin d) : (standard d).eval (fun x => x i) = 0 := by
  have he := (standard_wick d).coord (Poly.const 0 1) i
  have hz (j : Fin d) : D j (fun _ : Space d => (1:ℝ)) = fun _ => 0 :=
    funext fun x => D_const j x 1
  simpa only [mul_one,hz,Pi.zero_apply,zero_mul,Readout.zero,mul_zero,
    Finset.sum_const_zero,zero_add] using he

theorem std_second (i j : Fin d) :
    (standard d).eval (fun x => x i*x j) = if i=j then 1 else 0 := by
  have he := (standard_wick d).coord (Poly.variable j) i
  have hz (l : Fin d) : D l (fun x : Space d => x j) =
      fun _ => if l=j then 1 else 0 := funext fun x => D_coord l j x
  simp only [hz,(standard_wick d).const,Pi.zero_apply,zero_mul,zero_add] at he
  simpa [Matrix.one_apply] using he

def formula (d n : ℕ) := (exists_exact (standard d) (n+2)).choose

abbrev Node (d n : ℕ) := ↥(formula d n).nodes

def weight (d n : ℕ) := (formula d n).weight

theorem integrate (n : ℕ) (hm : m ≤ n+2) (hp : Poly m p) :
    (∑ x : Node d n, weight d n x*p x) = (standard d).eval p :=
  (exists_exact (standard d) (n+2)).choose_spec.apply hm hp

theorem mass (d n : ℕ) : ∑ x, weight d n x = 1 :=
  (exists_exact (standard d) (n+2)).choose_spec.mass ((standard_wick d).const 1)

theorem centered (n : ℕ) (i : Fin d) :
    (∑ x : Node d n, weight d n x * x.val i) = 0 :=
  (integrate n (by omega) (Poly.variable i)).trans (std_first i)

theorem isotropic (n : ℕ) (i j : Fin d) :
    (∑ x : Node d n, weight d n x * (x.val i * x.val j)) = if i=j then 1 else 0 :=
  (integrate n (by omega) ((Poly.variable i).mul (Poly.variable j))).trans (std_second i j)

theorem linear_mean (n : ℕ) (x : Space d) :
    (∑ u : Node d n, weight d n u * (x ⬝ᵥ u.val)) = 0 := by
  simp only [dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (weight d n _) (x _),← Finset.mul_sum,centered,
    mul_zero,Finset.sum_const_zero]

theorem bilinear (n : ℕ) (x y : Space d) :
    (∑ u : Node d n, weight d n u * ((x ⬝ᵥ u.val)*(y ⬝ᵥ u.val))) = x ⬝ᵥ y := by
  have he (u : Node d n) :
      weight d n u * ((x ⬝ᵥ u.val)*(y ⬝ᵥ u.val)) =
      ∑ i, ∑ j, x i*y j*(weight d n u*(u.val i*u.val j)) := by
    rw [dotProduct,dotProduct,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [Finset.sum_comm,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,isotropic]
  simp

#print axioms std_second
#print axioms bilinear

end Quadrature
end
end Landau.Sharp
