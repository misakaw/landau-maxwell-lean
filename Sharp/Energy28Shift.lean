module
public import Sharp.Poly28Bill
public import Sharp.Poly28Quad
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

/-- A potential with prescribed diagonal-affine gradient. -/
def offset (q z : Space d) : Scalar d := fun x => quad q x + ∑ i, z i * x i

theorem offset_poly (q z : Space d) : Poly 2 (offset q z) :=
  (quad_poly q).add (Poly.sum (F:=fun i x => z i * x i) Finset.univ fun i _ =>
    ((Poly.variable i).smul (z i)).step)

theorem offset_D (q z : Space d) (i : Fin d) :
    D i (offset q z) = fun x => q i * x i + z i := by
  funext x
  have hl : ContDiff ℝ ∞ (fun x : Space d => ∑ i, z i * x i) := by fun_prop
  unfold offset
  rw [D_add i x (quad_poly q).smooth hl,quad_D,D_sum i x _ (fun j v => z j * v j)
    (by intros; fun_prop)]
  simp only [linear_D,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem offset_DD (q z : Space d) (i j : Fin d) (x : Space d) :
    D i (D j (offset q z)) x = if i=j then q j else 0 := by
  rw [offset_D,D_add i x (f:=fun y => q j * y j) (by fun_prop) contDiff_const,
    D_const,add_zero,linear_D]

theorem offset_L (hd : 2 ≤ d) (M q z : Space d) (x : Space d) :
    Velocity.backward M (offset q z) x =
      ∑ i, (q i * M i + ((1/order d)*others q i - 2*q i) * (x i)^2 - 2*z i*x i) := by
  rw [backward_split hd M (offset_poly q z).smooth]
  have he (i : Fin d) :
      ∑ j, x i * rot i j (D j (offset q z)) x = (x i)^2 * others q i := by
    have hj (j : Fin d) : x i * rot i j (D j (offset q z)) x =
        (x i)^2 * (q j-(if i=j then q j else 0)) := by
      rw [rot,offset_DD,offset_DD,ite_eq_left rfl]
      split
      · next h => subst j; ring
      ring
    simp only [hj,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,others]
  unfold heat radialSpin Velocity.euler
  simp_rw [he,offset_DD,ite_true,offset_D]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms offset_D
#print axioms offset_L

end Dual

end
end Landau.Sharp
