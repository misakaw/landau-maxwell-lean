module
public import Sharp.BlurGap28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


/-- Only the two scalar reference costs at a rank-one beam remain in
the estimate, independently of the distribution of the input labels. -/
def ReferenceBounds (t : ℝ) : Prop :=
  ∀ j : Fin 2,
    clockResidual le_rfl (Beams.standard j) t j (clockProjection (Moving.frame j) t j) ≤
      (31/5)*t^2 ∧
    ∀ i : Fin 2, i ≠ j →
      clockResidual le_rfl (Beams.standard j) t i (clockProjection (Moving.frame j) t i) ≤
        11*t

theorem hot_residual_bound (ht : 0 < t) (hu : u = Real.exp (-2*t)) (h : 999/1000 ≤ u)
    (hj : δ = diffusivity η j) (hδ : 0 ≤ δ) (hd : δ ≤ scale t/10000)
    (hb : ReferenceBounds t) :
    (1-δ)*clockResidual le_rfl (Beams.standard j) t j (hot u) +
      extra η δ t j j (heat u) (hot u) ≤ (160/100)*(scale t)^2 := by
  obtain ⟨h₁,h₂⟩ := scale_range ht
  have he := (hb j).1
  rw [hot_project hu] at he
  have hx := hot_error ht hu hδ hj
  rw [show 1-u=scale t by rw [hu,scale] ] at hx
  have hp := time_upper h hu ht
  have ht2 := pow_le_pow_left₀ ht.le hp 2
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-δ by linarith)
  linarith only [ha,ht2,hx,mul_le_mul_of_nonneg_right hd h₁.le,
    mul_nonneg hδ (sq_nonneg t),sq_nonneg (scale t)]

theorem cold_residual_bound (ht : 0 < t) (hu : u = Real.exp (-2*t)) (h : 999/1000 ≤ u)
    (hs : Standard η) (hj : δ = diffusivity η j) (hδ : 0 ≤ δ)
    (hd : δ ≤ scale t/10000) (hb : ReferenceBounds t) (hi : i ≠ j) :
    (1-δ)*clockResidual le_rfl (Beams.standard j) t i (cold u) +
      extra η δ t j i (heat u) (cold u) ≤ (560/100)*scale t := by
  obtain ⟨h₁,h₂⟩ := scale_range ht
  have he := (hb j).2 i hi
  rw [cold_project hu hi] at he
  have hx := cold_error hs ht hu hδ hj hi
  have hp := time_upper h hu ht
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-δ by linarith)
  linarith only [ha,hp,hx,hd,h₁,mul_nonneg hδ ht.le]

#print axioms hot_residual_bound
#print axioms cold_residual_bound

end Blur.Plane

end
end Landau.Sharp
