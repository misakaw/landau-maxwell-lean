module
public import Sharp.SplitHeat29Beam
public import Sharp.SplitHeat29OrbitComparison
public import Sharp.Line28Actual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem combine {f : Fin d → ℝ} {A B : ℝ} (k : Fin d)
    (ha : f k = A) (hb : ∀ i, i ≠ k → f i = B) :
    ∑ i, f i = A+order d*B := by
  rw [← axis_sum k A B]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [axis]
  split
  · next h => subst i;exact ha
  next h => exact hb i h

theorem rsum (k i : Fin d) (u v : ℝ) :
    row (star k) (axis k u v) i = axis k (order d*v) u i := by
  unfold row
  rw [← star_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [star_symm k j,mul_comm]

theorem square_row (k i : Fin d) (u v : ℝ) :
    rowSq (star k) (axis k u v) i = axis k (order d*v) u i := by
  simp only [rowSq,star_sq]
  exact rsum k i u v

theorem source_pair (hd : 2 ≤ d) (k : Fin d) (r l c : ℝ) :
    force (star k) (axis k r l) c =
      axis k (c*(l-2*r)) (c*((1/order d)*r-(1+1/order d)*l)) := by
  have hq := order_pos hd
  funext i
  rw [force,rsum,axis_drift hd]
  unfold axis Axial.n
  split <;> field_simp

theorem price_pair (k : Fin d) (e m H D r l c x z : ℝ) :
    cost (star k) (axis k e m) (axis k H D) (axis k r l) c x (axis k z e) =
      r*(c*e+x*H)^2/(2*e)+(1/order d)*c^2/2*(order d*l)*z+
      order d*(l*(c*m+x*D)^2/(2*m)+(1/order d)*c^2/2*r*e) := by
  unfold cost
  apply combine k
  · simp only [square_row,axis,ite_true]
  intro i hi
  simp only [square_row,axis,ite_eq_right hi]

theorem linear_pair (k : Fin d) {M V : Space d} {H D : ℝ}
    (h : changeRate M V = axis k H D) (r l : ℝ) :
    driftBill M (axis k r l) V = r*H+order d*(l*D) := by
  rw [driftBill_alt]
  change (∑ i, axis k r l i * changeRate M V i) = _
  rw [h]
  apply combine k
  · simp only [axis,ite_true]
  intro i hi
  simp only [axis,ite_eq_right hi]

#print axioms price_pair
#print axioms linear_pair

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
