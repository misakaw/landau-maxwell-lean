module
public import Sharp.Arc28Neighborhood
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

def tensorDot (F : ℝ → Sym) (x : ℝ) : Sym :=
  ⟨deriv (fun r => (F r).a) x,deriv (fun r => (F r).b) x,deriv (fun r => (F r).c) x⟩

theorem TensorDeriv.dot {F : ℝ → Sym} {B : Sym} (h : TensorDeriv x F B) :
    tensorDot F x = B := by
  unfold tensorDot
  rw [h.a.deriv,h.b.deriv,h.c.deriv]

theorem TensorSmooth.tensor {F : ℝ → Sym} (h : TensorSmooth x F) :
    TensorDeriv x F (tensorDot F x) :=
  ⟨(h.a.differentiableAt (by simp)).hasDerivAt,(h.b.differentiableAt (by simp)).hasDerivAt,
    (h.c.differentiableAt (by simp)).hasDerivAt⟩

theorem continuous_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ContDiffAt ℝ ∞ f x) : ContinuousAt (deriv f) x :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

variable {n : ℕ}

theorem local_derivative_bounds {P : ℝ → Fin n → Sym} {Y : ℝ → Fin n → Point2}
    (hs : ∀ i, TensorSmooth x (fun r => P r i))
    (hy : ∀ i, ContDiffAt ℝ ∞ (fun r => Y r i) x) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ r ∈ Icc (x-ε) (x+ε), ∀ i,
      let B := tensorDot (fun t => P t i) r
      |B.a| + |B.b| + |B.c| + ‖deriv (fun t => Y t i) r‖ ≤ C := by
  let F := fun r i =>
    let B := tensorDot (fun t => P t i) r
    |B.a| + |B.b| + |B.c| + ‖deriv (fun t => Y t i) r‖
  have hf (i : Fin n) : ContinuousAt (fun r => F r i) x :=
    ((((continuous_dot (hs i).a).abs.add (continuous_dot (hs i).b).abs).add
      (continuous_dot (hs i).c).abs).add (continuous_dot (hy i)).norm)
  obtain ⟨C,hc,he⟩ := local_finite_bound hf
  obtain ⟨ε,hε,hh⟩ := closed_radius he
  exact ⟨ε,C,hε,hc,hh⟩

#print axioms TensorDeriv.dot
#print axioms local_derivative_bounds

end Arc

end
end Landau.Sharp
