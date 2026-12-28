module
public import Sharp.Poly28Squares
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

/-- Keep the whole set of pairs through one coordinate. The half in
the ordered angular sum disappears since the two orientations agree. -/
theorem axis_form (i : Fin d) (f : Scalar d) (x : Space d) :
    (∑ k, (rot k i f x)^2) ≤ half (fun k j => (rot k j f x)^2) := by
  let R := fun k j => (rot k j f x)^2
  have hz : R i i = 0 := by simp [R,rot]
  have hb (k : Fin d) : R k i ≤ ∑ j, R k j :=
    Finset.single_le_sum (f:=R k) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hr : ∑ j, R i j = ∑ k, R k i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold R rot
    ring
  have he : ∑ k ∈ Finset.univ.erase i, R k i = ∑ k, R k i :=
    by simpa only [hz,zero_add] using
      Finset.add_sum_erase _ (fun k => R k i) (Finset.mem_univ i)
  have hu := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun k _ => hb k)
  rw [he] at hu
  change (∑ k, R k i) ≤ (∑ k, ∑ j, R k j)/2
  rw [← Finset.add_sum_erase _ (fun k => ∑ j, R k j) (Finset.mem_univ i),hr]
  linarith only [hu]

theorem retain_diagonal (hd : 2 ≤ d) {M : Space d} (hm : ∀ i, 0 ≤ M i)
    (i : Fin d) (f : Scalar d) (x : Space d) :
    M i * (D i f x)^2 + (1/order d) * (∑ k, (rot k i f x)^2) ≤ form M f x := by
  have hq := order_pos hd
  exact add_le_add (Finset.single_le_sum (f:=fun k => M k * (D k f x)^2)
    (fun k _ => mul_nonneg (hm k) (sq_nonneg _)) (Finset.mem_univ i))
    (mul_le_mul_of_nonneg_left (axis_form i f x) (by positivity))

theorem retain_weighted (hd : 2 ≤ d) {M W : Space d} (hm : ∀ i, 0 ≤ M i)
    (hw : ∀ i, 0 ≤ W i) (f : Scalar d) (x : Space d) :
    (∑ i, ((2 * W i * M i) * (D i (D i f) x)^2 +
      (2 * (1/order d)) * ∑ j, W j * (rot i j (D j f) x)^2)) ≤
      ∑ i, 2 * W i * form M (D i f) x := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (retain_diagonal hd hm i (D i f) x)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hw i))
  apply le_trans _ h
  apply le_of_eq
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem heat_square {m a r g : ℝ} (hm : 0 < m) (hr : 0 < r) :
    2*a*g ≤ 2*(1/r)*m*g^2 + r*a^2/(2*m) := by
  field_simp
  nlinarith only [sq_nonneg (2*m*g-r*a)]

theorem spin_square {g k r : ℝ} (hr : 0 < r) :
    2*k*g ≤ (1/r)*g^2 + r*k^2 := by
  field_simp
  nlinarith only [sq_nonneg (g-r*k)]

#print axioms retain_weighted
#print axioms heat_square
#print axioms spin_square

end Dual

end
end Landau.Sharp
