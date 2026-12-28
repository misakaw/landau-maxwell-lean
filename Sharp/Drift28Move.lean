module
public import Sharp.Drift28Spin
public import Sharp.Poly28Scheme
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

namespace Delta

variable {S : Set ℝ} {F : ℝ → Scalar d} {M q : Space d}

theorem lap_poly (hf : Poly n f) : Poly n (lap f) :=
  Poly.sum (F:=fun i x => D i (D i f) x) Finset.univ fun i _ => (hf.dx i).dx i

theorem lap_quad (q : Space d) (x : Space d) : lap (quad q) x = ∑ i, q i := by
  simp only [lap,quad_D,linear_D,ite_true]

theorem lap_sub (hf : Poly n f) (hg : Poly m g) (x : Space d) :
    lap (fun x => f x - g x) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : D i (fun y => f y - g y) = fun y => D i f y - D i g y :=
    funext fun y => D_sub i y hf.smooth hg.smooth
  rw [he,D_sub i x (hf.dx i).smooth (hg.dx i).smooth]

theorem transport (hd : 2 ≤ d)
    (hj : Jet S t F (-Velocity.backward M (F t) + quad q)) :
    Change M S t (fun s => lap (F s)) (fun x => 2*lap (F t) x + ∑ i, q i) := by
  have hf := (hj.poly t).choose_spec
  let g := -Velocity.backward M (F t) + quad q
  refine ⟨lap g,Jet.sum (F:=fun i s => D i (D i (F s))) (f:=fun i => D i (D i g))
    Finset.univ (fun i _ => (hj.dx i).dx i),?_⟩
  intro x
  have he : g = fun x => quad q x - Velocity.backward M (F t) x := by
    funext y
    exact neg_add_eq_sub _ _
  rw [he,lap_sub (quad_poly q) (hf.backward M),lap_quad]
  linear_combination commute hd M hf x

def offset (N : Space d) (u w : ℝ) : Space d := fun i => N i + w/u

theorem heat_offset (N : Space d) (u w : ℝ) (f : Scalar d) (x : Space d) :
    heat (offset N u w) f x = heat N f x + w/u * lap f x := by
  simp only [heat,offset,lap,add_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem work_offset (M N p q : Space d) (c u h a : ℝ) (hu : u ≠ 0)
    (f : Scalar d) (x : Space d) :
    work M N p q c u f x - (2*a*lap f x + 2*h*(2*lap f x + ∑ i, q i)) =
      work M (offset N u (a+2*h)) p q c u f x - 2*h * ∑ i, q i := by
  rw [work,work,heat_offset]
  field_simp
  ring

#print axioms transport
#print axioms work_offset

end Delta

end Dual

end
end Landau.Sharp
