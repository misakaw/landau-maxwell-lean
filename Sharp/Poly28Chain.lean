module
public import Sharp.Poly28Change
public import Sharp.Poly28Quad
public import Sharp.Poly28Local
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

variable {p M : ℝ → Space d} {q N : Space d} {S : Set ℝ} {F : ℝ → Scalar d}

/-- Along a forced backward solution, the two powers of the
generator in the product rule cancel exactly. -/
theorem move_generator
    (h : Jet S t F (-Velocity.backward (M t) (F t) + quad q))
    (hM : ∀ i, HasDerivWithinAt (fun t => M t i) (N i) S t) :
    Change (M t) S t (fun s => Velocity.backward (M s) (F s))
      (fun v => heat N (F t) v + Velocity.backward (M t) (quad q) v) := by
  obtain ⟨n,hf⟩ := h.poly t
  refine ⟨_,h.velocity hM, fun v => ?_⟩
  rw [neg_add_eq_sub]
  change Velocity.backward (M t) (fun x => quad q x - Velocity.backward (M t) (F t) x) v +
    _ + _ = _
  rw [backward_sub (M t) (quad_poly q) (hf.backward _)]
  ring

def contribution (M q : Space d) (f : Scalar d) (i : Fin d) (x : Space d) :=
  Velocity.backward M (D i f) x - D i (Velocity.backward M f) x + q i*x i

theorem move_coordinate
    (h : Jet S t F (-Velocity.backward (M t) (F t) + quad q)) (i : Fin d) :
    Change (M t) S t (fun s x => (D i (F s) x)^2)
      (fun x => 2*D i (F t) x*contribution (M t) q (F t) i x +
        2*form (M t) (D i (F t)) x) := by
  refine ⟨_,(h.dx i).sq, fun v => ?_⟩
  rw [neg_add_eq_sub,product_square (M t) (smooth_D i (h.smooth t))]
  have he : D i (quad q - Velocity.backward (M t) (F t)) v =
      D i (quad q) v - D i (Velocity.backward (M t) (F t)) v :=
    D_sub i v (quad_poly q).smooth (smooth_backward _ (h.smooth t))
  rw [he,quad_D]
  unfold contribution
  ring

def budget (M p : Space d) (u : ℝ) (f : Scalar d) (x : Space d) :=
  (∑ i, (1/p i)*(D i f x)^2) - 2*u * Velocity.backward M f x

def work (M N p q : Space d) (c u : ℝ) (f : Scalar d) (x : Space d) :=
  gradWork M p q f x - (2*c*Velocity.backward M f x +
    2*u*(heat N f x + Velocity.backward M (quad q) x))

theorem move_all {u : ℝ → ℝ} {c : ℝ}
    (h : Jet S t F (-Velocity.backward (M t) (F t) + quad q))
    (hM : ∀ i, HasDerivWithinAt (fun t => M t i) (N i) S t)
    (hp : ∀ i, HasDerivWithinAt (fun t => 1 / p t i) (slope (p t) i) S t)
    (hu : HasDerivWithinAt u c S t) :
    Change (M t) S t (fun s => budget (M s) (p s) (u s) (F s))
      (work (M t) N (p t) q c (u t) (F t)) := by
  have h₁ := Change.sum (fun i => (move_coordinate h i).scale (hp i))
  have h₂ := (move_generator h hM).scale (hu.const_mul 2)
  convert h₁.sub h₂ using 1
  · rfl
  funext v
  unfold work gradWork
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold contribution
  ring

#print axioms move_generator
#print axioms move_coordinate
#print axioms move_all

end Dual

end
end Landau.Sharp
