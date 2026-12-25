module

public import Landau.AtomicResult
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The logarithmic obstruction to a uniform production cap. The integrand
can depend on the lower endpoint, so the argument applies to a family of
different smooth initial data. -/

namespace Landau.Velocity.Twin
open MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false

theorem entropy_obstruction {A C : ℝ} (hC : 0 ≤ C)
    (h : ∃ K : ℝ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ g : ℝ → ℝ,
      IntegrableOn g (Icc u 1) ∧
      (∀ t ∈ Icc u 1, g t ≤ C / (Real.exp (2*t)-1)) ∧
      A/2 * Real.log (1/u) - K ≤ ∫ t in Icc u 1, g t) :
    A ≤ C := by
  obtain ⟨K,hK⟩ := h
  by_contra! hlt
  have hgap : 0 < (A-C)/2 := half_pos (sub_pos.mpr hlt)
  have hlog : Tendsto (fun u : ℝ => Real.log (1/u)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  obtain ⟨u,hu,hlarge,g,hg,hbound,hlow⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      ((hlog.eventually (eventually_gt_atTop (K/((A-C)/2)))).and hK)).exists
  have hcont : ContinuousOn (fun t : ℝ => C/2 * (1/t)) (Icc u 1) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun _ ht => (hu.1.trans_le ht.1).ne'))
  have hupper : (∫ t in Icc u 1, g t) ≤ C/2 * Real.log (1/u) := by
    calc
      _ ≤ ∫ t in Icc u 1, C/2 * (1/t) := by
        refine setIntegral_mono_on hg (hcont.integrableOn_Icc) measurableSet_Icc ?_
        intro t ht
        have ht0 := hu.1.trans_le ht.1
        refine (hbound t ht).trans ?_
        rw [← div_mul_eq_div_mul_one_div]
        exact div_le_div_of_nonneg_left hC (by positivity)
          (by linarith [Real.add_one_le_exp (2*t)])
      _ = C/2 * Real.log (1/u) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hu.2.le, integral_one_div_of_pos hu.1 zero_lt_one]
  have hgt := (div_lt_iff₀ hgap).mp hlarge
  linarith only [hlow, hupper, hgt]

end
end Landau.Velocity.Twin
