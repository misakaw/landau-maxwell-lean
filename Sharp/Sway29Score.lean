module
public import Sharp.Sway29Axis
public import Sharp.Glide29Upper
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → (Mat d)} {c : ℝ} {j : Fin d}

def axialScore (w : Fin n → ℝ) (C : Fin n → (Mat d)) (Y : Fin n → Space d)
    (j : Fin d) (X : Space d) :=
  observedNegativeScoreD w (kernel C Y) (field C Y) X j

theorem Proper.score_smooth (h : Proper w C) (Y : Fin n → Space d) (j : Fin d) :
    ContDiff ℝ ∞ (axialScore w C Y j) := by
  have ht := h.regular Y
  exact (Bayes.post_smooth ht.pos ht.smooth
    (T:=fun i X => field C Y i X j) (fun i => ht.scoreSmooth i j)).neg

theorem Proper.axial_value (h : Proper w C) (Y : Fin n → Space d)
    (j : Fin d) (X : Space d) :
    Glide.derivMass (law w C Y) (axialScore w C Y j) X =
      ∑ i, w i * (-(score (C i) (Y i) X j*normal (C i) (Y i) X)) := by
  have hp := (h.pos Y X).ne'
  change law w C Y X *
    (-(numerator w (kernel C Y) (fun i Z => field C Y i Z j) X / law w C Y X)) = _
  rw [mul_neg,mul_div_cancel₀ _ hp,numerator,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold kernel field; ring

theorem Proper.centered (h : Proper w C) (Y : Fin n → Space d) (j : Fin d) :
    Mean volume 0 (Glide.derivMass (law w C Y) (axialScore w C Y j)) := by
  have hh := Mean.univ fun i => (score_mean_one (h.spd i) (Y i) j).scale (-w i)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  apply hh.congr
  intro X
  rw [h.axial_value]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.floor (h : Proper w C) (Y : Fin n → Space d) (hc : ∀ i, (C i)⁻¹ j j ≤ c)
    (r : ℝ) (X : Space d) :
    law w C Y X + r*Glide.derivMass (law w C Y) (axialScore w C Y j) X -
      c*r^2/2 * law w C Y X ≤ law w C Y (X+r • e j) := by
  rw [h.axial_value]
  simp only [law,density,kernel,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left
      (axis_tangent (h.spd i) (Y i) X j r (hc i)) (h.wt i)]

#print axioms Proper.centered
#print axioms Proper.floor

end Sway
end
end Landau.Sharp
