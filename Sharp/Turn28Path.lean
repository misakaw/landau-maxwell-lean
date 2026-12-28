module
public import Sharp.Turn28Commute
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

namespace Turn

variable {A : Scheme d} {T : ℝ} {F : ℝ → Scalar d} {S : Set ℝ} {M : Space d}

def dirichlet (p : Space d) (f : Scalar d) (x : Space d) := ∑ k, (1/p k)*(D k f x)^2

def test (p : Space d) (i j : Fin d) (r : ℝ) (f : Scalar d) (x : Space d) :=
  dirichlet p f x - 2*r*rot i j f x

def residual (M p : Space d) (i j : Fin d) (r : ℝ) (f : Scalar d) (x : Space d) :=
  gradWork M p 0 f x - 2*r*(2*(M i-M j)*D i (D j f) x)

theorem zero_quad (d : ℕ) : quad (0 : Space d) = 0 := by
  funext x
  simp [quad]

theorem rot_change (h : Jet S t F (-Velocity.backward M (F t) + quad 0)) (i j : Fin d) :
    Change M S t (fun s => rot i j (F s)) (fun x => 2*(M i-M j)*D i (D j (F t)) x) := by
  refine ⟨_,h.spin i j,fun x => ?_⟩
  rw [zero_quad,add_zero]
  have he : -Velocity.backward M (F t) = fun x => (-1:ℝ)*Velocity.backward M (F t) x := by
    funext v
    simp
  rw [he,rot_const_mul _ _ _ _ (smooth_backward _ (h.smooth t))]
  linear_combination rotate_gap M i j (h.smooth t) x

theorem move (h : A.Valid T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b)
    (hf : Jet (Icc a b) t F (-Velocity.backward (A.M t) (F t) + quad 0))
    (i j : Fin d) (r : ℝ) :
    Change (A.M t) (Icc a b) t (fun s => test (A.p s) i j r (F s))
      (residual (A.M t) (A.p t) i j r (F t)) := by
  have hu := Icc_subset_Icc ha hb ht
  have hv := move_all (p:=A.p) (M:=A.M) hf
    (fun k => (h.matrix t hu k).hasDerivWithinAt)
    (fun k => (h.adjoint t hu k).hasDerivWithinAt)
    ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt)
  have hm := hv.sub ((rot_change hf i j).scale (hasDerivAt_const t (2*r)).hasDerivWithinAt)
  simp only [budget,work,zero_mul,mul_zero,zero_add,sub_zero] at hm
  exact hm

#print axioms move

end Turn

end Dual

end
end Landau.Sharp
