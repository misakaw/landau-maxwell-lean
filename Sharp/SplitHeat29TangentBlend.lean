module
public import Sharp.SplitHeat29TangentFace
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem entry_sum (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (t a b u v : ℝ) :
    (∑ i, entry μ k t ((gauge t (diffusivity μ k)).shift k t) (target k t)
      (axis k a b) (axis k u v) i) =
      hotFace d t (diffusivity μ k) a u + order d*coldFace d t (diffusivity μ k) b v := by
  let F := fun z => quad (coldWeight t) b v (slopeC d t) (E d t+Vc d t*z)
      (Bc t*z) (coldTerm d t (diffusivity μ k) z)
  refine combine_affine hd hs k F ?_ ?_ ?_ ?_
  · rw [entry,term_hot hd hs,beta_hot,hot_mean hd,hot_var hd]
    simp only [hotFace,target,axis,ite_true]
  · intro i hi
    rw [entry,term_cold hd hs hi,beta_cold hd hi,cold_mean,cold_var]
    simp only [F,target,axis,ite_eq_right hi]
  · intro x
    simp only [F,quad,coldTerm]
    ring
  dsimp only [F,coldFace]
  rw [coldTerm_diag hd]

/-- Use the same quadratic slope as on the line even when the actual
variance is different. -/
theorem linear_face {p V A α h : ℝ} (hp : 0 < p) (hv : 0 < V)
    (hm : 1/p = 2*h) (ha : A = α+h/V) (m β v b N Y δ : ℝ)
    (hy : Y = N+β*b) :
    quad p (p*A-1/V) (-(p*A-1/V)+p*β) β (V+v*δ) (m+b*δ)
      (α*V+h+β*m+Y*δ) =
      2*α-p*(A^2*V+β^2*m)+
        δ*(2*(N-α*v)/V - p*(2*A*N-A^2*v+β^2*b)) := by
  have he : h = 1/(2*p) := by field_simp at hm ⊢;linarith
  rw [quad,ha,hy,he]
  field_simp
  ring

#print axioms entry_sum
#print axioms linear_face

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
