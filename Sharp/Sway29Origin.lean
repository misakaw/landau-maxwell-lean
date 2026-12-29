module
public import Sharp.Sway29Track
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

variable {C : Fin n → (Mat d)} {L : Space d}

theorem action_center (w : Fin n → ℝ) (C : Fin n → (Mat d))
    (Y H : Fin n → Space d) (b : Space d) :
    action w C (fun i => Y i+b) H = action w C Y H := by
  let Z := fun i => Y i+b
  have h₁ (i : Fin n) (X : Space d) :
      kernel C Z i (X+b) = kernel C Y i X := by
    simp only [kernel,Z,normal,add_sub_add_right_eq_sub]
  have h₂ (i : Fin n) (X : Space d) :
      field C Z i (X+b) = field C Y i X := by
    simp only [field,Z,score,add_sub_add_right_eq_sub]
  let U := firstTermD w (kernel C Z) H (field C Z)
  refine (integral_add_right_eq_self U b).symm.trans (integral_congr_ae ?_)
  filter_upwards with X
  simp only [U,firstTermD,dotD,observedNegativeScoreD,AngleMix.posterior,AngleMix.numerator,AngleMix.density,h₁,h₂]

theorem axis_change (L : Space d) (j : Fin d) (H : Fin n → ℝ) :
    (fun i => changeVec L (aim j H i)) = L j • aim j H := by
  funext i k
  rw [change_coord]
  by_cases hk : j = k
  · simp [hk]
  simp [aim,hk]

theorem Proper.axis_affine (h : Proper w C) (hl : ∀ i, 0 < L i)
    (Y : Fin n → Space d) (H : Fin n → ℝ) (b : Space d) (j : Fin d) :
    L j * action w (fun i => changeCov L (C i))
      (fun i => changeVec L (Y i)+b) (aim j H) = action w C Y (aim j H) := by
  have he := h.change_action hl Y (aim j H)
  rw [axis_change,action_scale] at he
  rw [action_center]
  exact he

#print axioms action_center
#print axioms Proper.axis_affine

end Sway
end
end Landau.Sharp
