module
public import Sharp.LogPass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

theorem middle_quadratic {d E A B Y P : ℝ} (hd : 2 ≤ d) (he : 0 ≤ E) (ha : 0 ≤ A*E)
    (hk : d*(A*E)*(1+E)^2 ≤ (14/5)*E) (hb : B*(1+E)^2 ≤ 1/3)
    (hp : P/2+Y+Y^2/d ≤ A*Y+B) :
    2*E*Y+E^2*(Y+P/2) ≤ d+1 := by
  have hd₀ : 0 < d := by linarith
  have hE : 0 < (1+E)^2 := by positivity
  have hk' : d*(A*E) ≤ 7/10 := by
    apply le_of_mul_le_mul_right _ hE
    linarith only [hk,sq_nonneg (1-E)]
  have hm : A*E ≤ 1/2 := by linarith only [hk',mul_le_mul_of_nonneg_right hd ha]
  have hh : d*(A*E) + d*(A*E)^2/4 + B*E^2 ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_left hm (mul_nonneg hd₀.le ha)
    apply le_of_mul_le_mul_right _ hE
    linarith only [hk,mul_le_mul_of_nonneg_right ht hE.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg E),sq_nonneg (E-1),he]
  have h₀ := mul_le_mul_of_nonneg_left hp (sq_nonneg E)
  field_simp at h₀
  apply le_of_mul_le_mul_left _ hd₀
  linarith only [sq_nonneg (E*Y - d - d*A*E/2),h₀,mul_le_mul_of_nonneg_left hh hd₀.le]

def middleWidth (d : ℕ) := 2*order d/(3*(d:ℝ)^2)
def middleTemp (d : ℕ) := 1 + middleWidth d * order d

theorem middle_width (hd : 2 ≤ d) : 0 ≤ middleWidth d ∧ middleWidth d ≤ 1/6 := by
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  unfold middleWidth
  refine ⟨by positivity,?_⟩
  field_simp
  unfold order
  nlinarith

#print axioms middle_quadratic

end
end Landau.Sharp
