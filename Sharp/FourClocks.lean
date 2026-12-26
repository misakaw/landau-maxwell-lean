module
public import Sharp.CovCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def fourDen (x : ℝ) :=
  1 + 2*x + 3*x^2 + 12/5*x^3 + 9/5*x^4 + 6/5*x^5 + 3/5*x^6

theorem four_clocks {t : ℝ} (ht : 0 < t) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ scale t = 1-x^3 ∧
      heatRatio 4 t = 4/3*x^2 ∧ thermalFactor 4 t = x^8 ∧
      fisherClock 4 t = (1-x)^2*fourDen x := by
  let x := Real.exp (-2*t/3)
  have hxpos : 0 < x := Real.exp_pos _
  have hxlt : x < 1 := by
    dsimp [x]
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hx3 : x^3 = Real.exp (-2*t) := by
    dsimp [x]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hx8 : x^8 = thermalFactor 4 t := by
    unfold thermalFactor
    rw [show relaxationRate 4 = 16/3 by unfold relaxationRate order; norm_num]
    dsimp [x]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hs : scale t = 1-x^3 := by
    rw [scale, hx3]
  have hheat : heatRatio 4 t = 4/3*x^2 := by
    have hcancel : x^3 * Real.exp (2*t) = 1 := by
      rw [hx3, ← Real.exp_add]
      norm_num
    unfold heatRatio
    rw [hx8.symm]
    have hq : order 4 = 3 := by unfold order; norm_num
    rw [hq]
    calc
      4 / 3 * (x ^ 8 * Real.exp (2*t) ^ 2) =
          4 / 3 * (x ^ 2 * (x ^ 3 * Real.exp (2*t)) ^ 2) := by ring
      _ = 4 / 3 * x ^ 2 := by rw [hcancel]; norm_num
  have hclock : fisherClock 4 t = (1-x)^2*fourDen x := by
    have hq : order 4 = 3 := by unfold order; norm_num
    rw [fisherClock, hq, hx8.symm,
      show Real.exp (-2*t) = x^3 from hx3.symm]
    unfold fourDen
    norm_num
    ring
  exact ⟨x, hxpos, hxlt, hs, hheat, hx8.symm, hclock⟩

end
end Landau.Sharp
