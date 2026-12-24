module

public import NewBounds.Charge

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}




variable {c : ℝ}



variable {C : ℝ}

theorem slice_limit (h : MomentFlow ν) (hC : 0 < C) (ht : 0 < t) :
    Tendsto (fun n => ratio C (smoothedProduction (ν t) (regR n) (regS n)))
      atTop (𝓝 (ratio C (dissipationAt ν t))) := by
  have he := h.toNormalizedWeak.toWeak.regular_normalized (static_estimate h.dim)
    (h.normal _ le_rfl).normalized ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) :=
    he.2.1 ▸ h.normal t ht.le
  have hi := he.1.regProd_limit hs h.dim he.2.2.2
  have hv : Tendsto (fun n => smoothedProduction (ν t) (regR n) (regS n))
      atTop (𝓝 (dissipationAt ν t)) := by
    unfold regProd at hi
    rw [← he.2.1] at hi
    exact hi
  exact hv.div (tendsto_const_nhds.add hv)
    (add_pos_of_pos_of_nonneg hC ENNReal.toReal_nonneg).ne'

/-- The same inequality applies between positive times of a normalized
measure solution, even if the initial law was singular. -/
theorem measures (h : MomentFlow ν) (hC : 0 < C) (hP : Penalized d C)
    (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) :
    ratio C (dissipationAt ν b) + charge C a c b (ratio C (dissipationAt ν a))
      (imbalance (diffusivity (ν b))) ≤
    Real.exp (-2*(b-a)) * ratio C (dissipationAt ν a) := by
  have hb := ha.trans_le (hac.trans hcb)
  have hz := slice_limit h hC ha
  have ht := slice_limit h hC hb
  have hu := smooth_limit h hb
  have hv : Tendsto (fun n => charge C a c b
      (ratio C (smoothedProduction (ν a) (regR n) (regS n)))
      (imbalance (flowCoeff ν (regR n) (regS n) b))) atTop
        (𝓝 (charge C a c b (ratio C (dissipationAt ν a))
          (imbalance (diffusivity (ν b))))) := by
    unfold charge
    exact (tendsto_const_nhds.mul ((hu.pow 2).div_const 128) |>.mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hz)).pow 2)).div_const _
  exact le_of_tendsto_of_tendsto (ht.add hv) (hz.const_mul _)
    (Eventually.of_forall fun n => general hC hP h ha.le hac hcb n
      (ratio_le hC (h.smoothed_nonneg (rescaling_reg n) ha.le)) le_rfl)

/-- The uniform cap retains a positive-time covariance penalty even
if no entropy production can be assigned to the initial law. -/
theorem measures_cap (h : MomentFlow ν) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : 0 < b) :
    ratio (bound d) (dissipationAt ν b) + charge (bound d) 0 c b 1
      (imbalance (diffusivity (ν b))) ≤ Real.exp (-2*b) := by
  have hC := positive h.dim
  have ht := slice_limit h hC hb
  have hu := smooth_limit h hb
  have hv : Tendsto (fun n => charge (bound d) 0 c b 1
      (imbalance (flowCoeff ν (regR n) (regS n) b))) atTop
        (𝓝 (charge (bound d) 0 c b 1 (imbalance (diffusivity (ν b))))) := by
    unfold charge
    exact ((tendsto_const_nhds.mul ((hu.pow 2).div_const 128)).mul_const _).div_const _
  apply le_of_tendsto (ht.add hv)
  refine Eventually.of_forall fun n => ?_
  have he := charged h le_rfl hc hcb n (R := 1) le_rfl
    (ratio_le hC (h.smoothed_nonneg (rescaling_reg n) le_rfl))
  rw [sub_zero,mul_one] at he
  exact he

end
end Landau.Velocity.Gap
