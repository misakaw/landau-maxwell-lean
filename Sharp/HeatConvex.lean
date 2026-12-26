module
public import Sharp.BandCost

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
open scoped NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem heatRatio_pos {d : ℕ} (hd : 2 ≤ d) (t : ℝ) : 0 < heatRatio d t := by
  have hq := order_pos hd
  unfold heatRatio
  exact mul_pos (div_pos (by positivity) hq)
    (mul_pos (thermalFactor_pos d t) (sq_pos_of_pos (Real.exp_pos _)))

theorem heat_convex {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    heatRatio d t * (1 + 2 * (1 / order d) * scale t) ≤ (d : ℝ) / order d := by
  have hq : 0 < order d := order_pos hd
  have hs : scale t ≤ 2 * t := by
    unfold scale
    have he := Real.add_one_le_exp (-2 * t)
    linarith
  have hexponent : -(relaxationRate d) * t + (2 * t + 2 * t) = -4 * t / order d := by
    have hden : (d : ℝ) - 1 ≠ 0 := by
      have hq' := order_pos hd
      unfold order at hq'
      linarith
    unfold relaxationRate order
    field_simp [hden]
    ring
  have hid : thermalFactor d t * Real.exp (2 * t) ^ 2 =
      Real.exp (-4 * t / order d) := by
    unfold thermalFactor
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, hexponent]
  have hx : 0 ≤ 4 * t / order d := by positivity
  have he := Real.add_one_le_exp (4 * t / order d)
  have hfac : 1 + 2 * (1 / order d) * scale t ≤ 1 + 4 * t / order d := by
    have hdiv : scale t / order d ≤ (2 * t) / order d :=
      div_le_div_of_nonneg_right hs hq.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0 ≤ (2 : ℝ))
    have halg : 2 * (1 / order d) * scale t = 2 * (scale t / order d) := by
      field_simp [ne_of_gt hq]
    calc
      1 + 2 * (1 / order d) * scale t = 1 + 2 * (scale t / order d) := by rw [halg]
      _ ≤ 1 + 2 * ((2 * t) / order d) := by simpa [add_comm] using add_le_add_left hmul 1
      _ = 1 + 4 * t / order d := by ring
  have hprod : Real.exp (-4 * t / order d) *
      (1 + 2 * (1 / order d) * scale t) ≤ 1 := by
    calc
      Real.exp (-4 * t / order d) *
          (1 + 2 * (1 / order d) * scale t) ≤
          Real.exp (-4 * t / order d) * (1 + 4 * t / order d) :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
      _ = (1 + 4 * t / order d) / Real.exp (4 * t / order d) := by
        rw [show -4 * t / order d = -(4 * t / order d) by ring, Real.exp_neg]
        ring
      _ ≤ 1 := (div_le_one₀ (Real.exp_pos _)).2 (by simpa [add_comm] using he)
  unfold heatRatio
  rw [hid]
  calc
    (d : ℝ) / order d * Real.exp (-4 * t / order d) *
        (1 + 2 * (1 / order d) * scale t) =
      (d : ℝ) / order d *
        (Real.exp (-4 * t / order d) * (1 + 2 * (1 / order d) * scale t)) := by ring
    _ ≤ (d : ℝ) / order d * 1 :=
      mul_le_mul_of_nonneg_left hprod (div_nonneg (by positivity) hq.le)
    _ = (d : ℝ) / order d := by ring
end
end Landau.Sharp
