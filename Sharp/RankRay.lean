module
public import Sharp.RayPsi
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}


/-- The Gaussian-bridge expression for the limiting entropy, along
    (b, λ) ↦ (x b, x² λ), with u = q λ / n. -/
def rankRay (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ)
    (n k : ℝ) (u : ℝ≥0) (b : Space q) (x : ℝ) :=
  (q:ℝ)/2 * Real.log k + 1/2 * Real.log (2*n/q) +
    rayPsi P B (2*q) u ((Real.sqrt k)⁻¹ • b) x

theorem rank_ray_loss (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (hq : 0 < q)
    {k n : ℝ} (hk : 0 < k) {b : Space q} {u : ℝ≥0} {x : ℝ} (hx : 1 ≤ x) :
    Real.log ((3:ℝ)*q+u+r2 b/k+(u:ℝ)*(x^2-1)) -
      Real.log ((3:ℝ)*q+u+r2 b/k) ≤
        2*(rankRay P B n k u b x - rankRay P B n k u b 1) := by
  have hc : (2:ℝ≥0)*q ≠ 0 := by positivity
  have hh := rayPsi_gain hB hi hc u ((Real.sqrt k)⁻¹ • b) hx
  have he : (((2:ℝ≥0)*q:ℝ≥0):ℝ) + u + q + r2 ((Real.sqrt k)⁻¹ • b) =
      (3:ℝ)*q+u+r2 b/k := by
    rw [scaled_radius,inv_pow,Real.sq_sqrt hk.le]
    push_cast
    ring
  rw [he] at hh
  unfold rankRay
  linarith only [hh]

theorem rank_ray_derivative (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (hq : 0 < q)
    {k n : ℝ} (hk : 0 < k) {b : Space q} {u : ℝ≥0} {a : ℝ}
    (ha : HasDerivWithinAt (rankRay P B n k u b) a (Ioi 1) 1) :
    (u:ℝ)/((3:ℝ)*q+u+r2 b/k) ≤ a := by
  have hv : 0 < (3:ℝ)*q+u+r2 b/k := by have := r2_nonneg b; positivity
  suffices 2*(u:ℝ)/((3:ℝ)*q+u+r2 b/k) ≤ 2*a by
    rw [mul_div_assoc] at this
    linarith only [this]
  apply log_gain_right hv ha
  intro y hy
  apply le_trans _ (rank_ray_loss hB hi hq hk hy.le (b := b) (n := n) (u := u))
  refine sub_le_sub ?_ le_rfl
  apply Real.log_le_log (by have := sub_pos.mpr hy; positivity)
  linarith only [mul_nonneg u.coe_nonneg (sq_nonneg (y-1))]

end
end Landau.Sharp
