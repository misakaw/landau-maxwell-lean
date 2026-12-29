module
public import Sharp.Energy28Shift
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

variable {p' A : ℝ → Space d} {q N : Space d} {S : Set ℝ} {F : ℝ → Scalar d}

/-- Contribution of a label-dependent linear summand of the source. -/
def kick (p z : Space d) (u : ℝ) (f : Scalar d) (x : Space d) :=
  ∑ i, (2*(1/p i)*D i f x*z i + 4*u*z i*x i)

theorem kick_poly (p z : Space d) (u : ℝ) (hf : Poly n f) : Poly (n+1) (kick p z u f) := by
  have he : kick p z u f = fun x => ∑ i,
      (z i*(2*(1/p i)*D i f x) + 4*u*z i*x i) := by
    funext x
    unfold kick
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  exact Poly.sum (F:=fun i x => z i*(2*(1/p i)*D i f x) + 4*u*z i*x i) _
    fun i _ => (((hf.dx i).step.smul _).smul _).add (((Poly.variable i).mono (by omega)).smul _)

theorem kick_generator
    (h : Jet S t F (-Velocity.backward (A t) (F t) + Dual.offset q z))
    (hM : ∀ i, HasDerivWithinAt (fun t => A t i) (N i) S t) :
    Change (A t) S t (fun s => Velocity.backward (A s) (F s))
      (fun v => heat N (F t) v + Velocity.backward (A t) (Dual.offset q z) v) := by
  obtain ⟨n,hf⟩ := h.poly t
  refine ⟨_,h.velocity hM, fun v => ?_⟩
  rw [neg_add_eq_sub]
  change Velocity.backward (A t) (fun x => Dual.offset q z x - Velocity.backward (A t) (F t) x) v +
    _ + _ = _
  rw [backward_sub (A t) (offset_poly q z) (hf.backward _)]
  ring

theorem kick_coordinate
    (h : Jet S t F (-Velocity.backward (A t) (F t) + Dual.offset q z)) (i : Fin d) :
    Change (A t) S t (fun s x => (D i (F s) x)^2)
      (fun x => 2*D i (F t) x*(contribution (A t) q (F t) i x + z i) +
        2*form (A t) (D i (F t)) x) := by
  refine ⟨_,(h.dx i).sq, fun v => ?_⟩
  rw [neg_add_eq_sub,product_square (A t) (smooth_D i (h.smooth t))]
  have he : D i (Dual.offset q z - Velocity.backward (A t) (F t)) v =
      D i (Dual.offset q z) v - D i (Velocity.backward (A t) (F t)) v :=
    D_sub i v (offset_poly q z).smooth (smooth_backward _ (h.smooth t))
  rw [he,offset_D]
  unfold contribution
  ring

theorem kick_all (hd : 2 ≤ d) {u : ℝ → ℝ}
    (h : Jet S t F (-Velocity.backward (A t) (F t) + Dual.offset q z))
    (hM : ∀ i, HasDerivWithinAt (fun t => A t i) (N i) S t)
    (hp : ∀ i, HasDerivWithinAt (fun t => 1 / p' t i) (slope (p' t) i) S t)
    (hu : HasDerivWithinAt u c S t) :
    Change (A t) S t (fun s => budget (A s) (p' s) (u s) (F s))
      (fun x => work (A t) N (p' t) q c (u t) (F t) x + kick (p' t) z (u t) (F t) x) := by
  have h₁ := Change.sum (fun i => (kick_coordinate h i).scale (hp i))
  have h₂ := (kick_generator h hM).scale (hu.const_mul 2)
  convert h₁.sub h₂ using 1
  · rfl
  funext x
  unfold work gradWork kick
  have he (i : Fin d) : slope (p' t) i * (D i (F t) x)^2 +
      1/p' t i*(2*D i (F t) x*(contribution (A t) q (F t) i x + z i) +
        2*form (A t) (D i (F t)) x) =
      (slope (p' t) i*(D i (F t) x)^2 + 2*(1/p' t i)*D i (F t) x*
        contribution (A t) q (F t) i x + 2*(1/p' t i)*form (A t) (D i (F t)) x) +
      2*(1/p' t i)*D i (F t) x*z i := by ring
  have hl : (∑ i, 4*u t*z i*x i) = 2*u t*(∑ i, 2*z i*x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [offset_L hd,quad_L hd,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib,contribution,hl]
  ring

#print axioms kick_all

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
