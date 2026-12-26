module
public import Sharp.Scores
public import Landau.EntropyBalance

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem entropy_ratio {d : ℕ} (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) {s : ℝ}
    (hs : 0 < s) :
    Mean (law (logMix ν r s)) 1 (fun y => mix μ r s y / mix ν r s y) := by
  have hμ := mean_mix μ r hs
  have hνsmooth := smooth_logMix ν r hs
  have hpoint (y : Space d) :
      Real.exp (logMix ν r s y) * (mix μ r s y / mix ν r s y) = mix μ r s y := by
    rw [exp_logMix ν r hs y]
    field_simp [(mix_pos y r ν hs).ne']
  have hi : Integrable (fun y => mix μ r s y / mix ν r s y)
      (law (logMix ν r s)) := by
    rw [law_integrable hνsmooth]
    refine hμ.integrable.congr ?_
    exact Filter.Eventually.of_forall fun y => (hpoint y).symm
  refine ⟨hi, ?_⟩
  rw [law_integral hνsmooth]
  calc
    (∫ y, Real.exp (logMix ν r s y) * (mix μ r s y / mix ν r s y)) =
        ∫ y, mix μ r s y := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
    _ = 1 := hμ.value

theorem log_ratio_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log p - Real.log q ≤ p/q - 1 := by
  by_cases hpq : p = q
  · subst q
    simp [hp.ne']
  have hratio : p/q ≠ 1 := by
    intro h
    field_simp [hq.ne'] at h
    exact hpq h
  exact le_of_lt (calc
    Real.log p-Real.log q = Real.log (p/q) := by
      rw [Real.log_div hp.ne' hq.ne']
    _ < p/q-1 := Real.log_lt_sub_one_of_pos (div_pos hp hq) hratio
    )

end
end Landau.Sharp
