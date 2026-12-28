module
public import Sharp.TriMoment28Residual
public import Sharp.TriMoment28Fourth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open TriMoment.Angular (angle angle_price)
open scoped Matrix
variable {N : ℕ}

theorem displacement (a : ℝ) (v : TriGauss.Point) :
    transverse (cold a *ᵥ v - v) ≤ a^2 * lengthSq v := by
  have he : transverse (cold a *ᵥ v - v) = 2*(1-Real.cos a)*transverse v := by
    simp [transverse,cold,dotProduct,Fin.sum_univ_succ]
    linear_combination (v 1^2+v 2^2) * Real.sin_sq_add_cos_sq a
  rw [he]
  exact mul_le_mul (by linarith only [Real.one_sub_sq_div_two_le_cos (x:=a)])
    (transverse_le v) (transverse_nonneg v) (sq_nonneg _)

theorem triangle_fourth (X Y : TriGauss.Point) :
    transverse (X+Y)^2 ≤ 8*transverse X^2+8*transverse Y^2 := by
  have ht := pow_le_pow_left₀ (transverse_nonneg _) (transverse_add X Y) 2
  linarith only [ht,sq_nonneg (transverse X-transverse Y)]

def swing (q a : ℝ) (v : TriGauss.Point) := q^3 • (cold a *ᵥ v - v)

theorem swing_bound (q a : ℝ) (v : TriGauss.Point) :
    transverse (swing q a v)^2 ≤ ((q^3)^4 * lengthSq v^2)*a^4 := by
  rw [swing,transverse_scale,mul_pow]
  have ht := pow_le_pow_left₀ (transverse_nonneg _) (displacement a v) 2
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (q^3)^4 by positivity)]

theorem swing_fourth (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (v : TriGauss.Point) :
    Arc.uniform (fun τ => transverse (swing q (angle q N τ) v)^2) ≤
      3/4*Estimates.width q ^ 2*lengthSq v^2 := by
  have hu := Angular.uniform_mono (fun τ => swing_bound q (angle q N τ) v)
  rw [Angular.uniform_scale] at hu
  unfold Estimates.width
  linarith only [hu,mul_le_mul_of_nonneg_right (angle_price hq hn) (sq_nonneg (lengthSq v))]

/-- The deterministic center q³v is the mean contraction of the reduced
transverse block in the limit. A finite tree need not have that exact mean. -/
def totalSide (q : ℝ) (N : ℕ) (σ : Pattern N) (a : ℝ) (v : TriGauss.Point) :=
  linear q N N σ *ᵥ (cold a *ᵥ v) - q^3 • v

theorem split_side (q : ℝ) (N : ℕ) (σ : Pattern N) (a : ℝ) (v : TriGauss.Point) :
    totalSide q N σ a v = centered q N σ (cold a *ᵥ v) + swing q a v := by
  rw [totalSide,centered,swing,smul_sub]
  abel

theorem group_fourth (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) (a : ℝ) :
    uniform (fun σ => transverse (totalSide q N σ a v)^2) ≤
      8*(Estimates.width q ^ 2 * lengthSq v^2) + 8*transverse (swing q a v)^2 := by
  simp only [split_side]
  have hu := uniform_mono (fun σ =>
    triangle_fourth (centered q N σ (cold a *ᵥ v)) (swing q a v))
  rw [uniform_add,uniform_scale,uniform_const] at hu
  have hb := centered_fourth hq hn (cold a *ᵥ v) (by rw [cold_hot,hv])
  rw [length_cold] at hb
  linarith only [hu,hb]

theorem total_fourth (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 5 ≤ N)
    (v : TriGauss.Point) (hv : v 0 = 0) :
    Arc.uniform (fun τ => uniform (fun σ => transverse (totalSide q N σ (angle q N τ) v)^2)) ≤
      56*Estimates.width q ^ 2 * (lengthSq v/2)^2 := by
  have hu := Angular.uniform_mono (fun τ => group_fourth hq hn v hv (angle q N τ))
  rw [Angular.uniform_add,Angular.uniform_const,Angular.uniform_scale] at hu
  linarith only [hu,swing_fourth hq (show 0 < N by omega) v]

end Rotation

#print axioms Rotation.total_fourth

end
end Landau.Sharp.TriMoment
