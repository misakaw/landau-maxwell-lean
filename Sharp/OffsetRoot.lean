module
public import Sharp.ThermalSource
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The positive solution of `k + k^2/d = 3 + 1/(2*order d)`. -/
def offsetRoot (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) *
    (Real.sqrt (1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d))) - 1)

theorem offsetRoot_pos {d : ℕ} (hd : 2 ≤ d) : 0 < offsetRoot d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  have hc : 0 < (3 : ℝ) + 1 / (2 * order d) := by positivity
  have hr : 1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d)) > 1 := by
    have : 0 < (4 / (d : ℝ)) * (3 + 1 / (2 * order d)) := by positivity
    linarith
  have hs2 := Real.sq_sqrt (by linarith :
    0 ≤ 1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d)))
  have hs : 1 < Real.sqrt (1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d))) := by
    by_contra h
    have hle : Real.sqrt (1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d))) ≤ 1 := le_of_not_gt h
    have hsn := Real.sqrt_nonneg (1 + (4 / (d : ℝ)) * (3 + 1 / (2 * order d)))
    nlinarith
  unfold offsetRoot
  positivity

theorem offsetRoot_eq {d : ℕ} (hd : 2 ≤ d) :
    offsetRoot d + (offsetRoot d)^2 / (d : ℝ) = 3 + 1 / (2 * order d) := by
  let D : ℝ := d
  let c : ℝ := 3 + 1 / (2 * order d)
  let z : ℝ := Real.sqrt (1 + (4 / D) * c)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (show 0 < d by omega)
  have hrad : 0 ≤ 1 + (4 / D) * c := by
    dsimp [D, c]
    have hq := order_pos hd
    positivity
  have hz : z^2 = 1 + (4 / D) * c := by
    dsimp [z]
    exact Real.sq_sqrt hrad
  have hzD : D * z^2 = D + 4*c := by
    have := congrArg (fun x : ℝ => D*x) hz
    field_simp at this ⊢
    nlinarith [this]
  have hmain : D / 2 * (z - 1) + (D / 2 * (z - 1))^2 / D = c := by
    field_simp [ne_of_gt hD]
    nlinarith [hzD]
  unfold offsetRoot
  dsimp [D, c, z] at hmain ⊢
  exact hmain

theorem offsetRoot_lt {d : ℕ} (hd : 2 ≤ d) : offsetRoot d < 3 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq := order_pos hd
  have hqeq : order d = (d : ℝ) - 1 := rfl
  have hcmp : (3 : ℝ) + 1 / (2 * order d) < 3 + 9 / (d : ℝ) := by
    rw [hqeq]
    have hfrac : (1 : ℝ) / (2 * ((d : ℝ) - 1)) < 9 / (d : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_lt_div_iff₀ (by nlinarith) hd']
      nlinarith
    linarith
  have hpos := offsetRoot_pos hd
  have heq := offsetRoot_eq hd
  by_contra hnot
  have hk : (3 : ℝ) ≤ offsetRoot d := le_of_not_gt hnot
  have hsq : (9 : ℝ) ≤ (offsetRoot d)^2 := by nlinarith
  have hsq' : 9 / (d : ℝ) ≤ (offsetRoot d)^2 / (d : ℝ) :=
    div_le_div_of_nonneg_right hsq hd'.le
  have hmono : (3 : ℝ) + 9 / (d : ℝ) ≤
      offsetRoot d + (offsetRoot d)^2 / (d : ℝ) := by linarith
  linarith

#print axioms offsetRoot_pos
#print axioms offsetRoot_eq
#print axioms offsetRoot_lt
end
end Landau.Sharp
