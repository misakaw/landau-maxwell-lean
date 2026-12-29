module
public import Sharp.Sway29Score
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

open TiltMixed
variable {C : Fin n → (Mat d)} {c : ℝ} {j : Fin d}

theorem fourth_marginal {R S : Fin n → Space d → ℝ} {X : Space d}
    (h : Positive w R X) :
    density w R X * (obs w R S X)^4 ≤
      numerator w R (fun i x => ((S i x)^2)^2) X := by
  let := h.prob
  have ht := jensen (fun i => S i X) (ρ:=bayes w R X) (discrete_lp _ _)
  have hu := jensen (fun i => (S i X)^2) (ρ:=bayes w R X) (discrete_lp _ _)
  rw [h.numerator_eq]
  refine mul_le_mul_of_nonneg_left ?_ h.pos.le
  rw [obs,← h.expect]
  exact (le_of_eq (by ring)).trans ((pow_le_pow_left₀ (sq_nonneg _) ht 2).trans hu)

theorem Proper.score_moment (h : Proper w C) (Y : Fin n → Space d)
    (hc : ∀ i, (C i)⁻¹ j j ≤ c) :
    Glide.Bound (Glide.quad (law w C Y) (axialScore w C Y j)) (3*c^2) := by
  let T := fun i X => field C Y i X j
  have hi := gaussian_axial_cost_integral C Y 0 w h.spd j 0
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add,mul_zero] at hi
  have hh : Glide.Bound (numerator w (kernel C Y) (fun i X => ((T i X)^2)^2)) (3*c^2) := by
    refine ⟨hi.1,hi.2.le.trans ?_⟩
    have he (i) := pow_le_pow_left₀ (h.spd i).inv.posSemidef.diag_nonneg (hc i) 2
    exact (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he i) (by norm_num : (0:ℝ) ≤ 3))
        (h.wt i)).trans_eq (by rw [← Finset.sum_mul,h.tot,one_mul])
  refine hh.mono ((h.smooth Y).continuous.mul
    ((h.score_smooth Y j).continuous.pow 4)).aestronglyMeasurable
    (fun x => mul_nonneg (h.pos Y x).le (by positivity)) ?_
  intro X
  exact fourth_marginal (S:=T) ((h.regular Y).pos X)

theorem Proper.score_regular (h : Proper w C) (Y : Fin n → Space d)
    (hc : ∀ i, (C i)⁻¹ j j ≤ c) :
    Glide.Regular j (law w C Y) (axialScore w C Y j) c (3*c^2) :=
  ⟨fun _ => (h.pos Y _).le,h.integrable Y,h.integral Y,
   (h.centered Y j).integrable,(h.centered Y j).value,fun r _ => h.floor Y hc r,
   h.score_moment Y hc⟩

#print axioms Proper.score_moment
#print axioms Proper.score_regular

end Sway
end
end Landau.Sharp
