module
public import Sharp.CovCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem clock_cold {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) :
    fisherClock d t ≤ scale t * (1-thermalFactor d t) := by
  have hq : 0 < order d := order_pos hd
  have hA : 0 < 1+2/order d := by positivity
  have hscale : scale t ≤ 2*t := by
    unfold scale
    have he := Real.add_one_le_exp (-2*t)
    linarith
  have hrate : relaxationRate d = 4 + 4/order d := by
    unfold relaxationRate order
    have hd' : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    have hq' : (d:ℝ)-1 ≠ 0 := by linarith
    field_simp [hq']
    ring
  have hratio : Real.exp (-2*t) = thermalFactor d t * Real.exp (2*(1+2/order d)*t) := by
    rw [thermalFactor, ← Real.exp_add]
    congr 1
    rw [hrate]
    ring
  have hlin := Real.add_one_le_exp (2*(1+2/order d)*t)
  have htpos : 0 ≤ 2*(1+2/order d)*t := by positivity
  have hR := thermalFactor_pos d t
  have hdiff : (1+2/order d)*scale t*thermalFactor d t ≤
      Real.exp (-2*t)-thermalFactor d t := by
    rw [hratio]
    nlinarith [mul_le_mul_of_nonneg_left hscale (mul_nonneg hA.le hR.le), htpos]
  have hdiv : scale t * thermalFactor d t ≤
      (Real.exp (-2*t)-thermalFactor d t) / (1+2/order d) := by
    apply (le_div_iff₀ hA).2
    calc
      scale t * thermalFactor d t * (1+2/order d) =
          (1+2/order d) * scale t * thermalFactor d t := by ring
      _ ≤ Real.exp (-2*t)-thermalFactor d t := hdiff
  unfold fisherClock scale at hdiv ⊢
  nlinarith [hdiv]

end
end Landau.Sharp
