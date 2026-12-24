module

public import Landau.EntropyFrame
public import Landau.EndpointLimit

@[expose] public section

/-!
# Entropy balance for the canonical positive-time densities

The smoothed balance is passed to the endpoint by dominated convergence.
At each positive time, the regularized production converges to the closed
production; the time-uniform majorant comes from the positive-time cap.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open Dynamics
open scoped ContDiff Interval ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}

private theorem smoothed_production_integrable (h : MomentFlow ν)
    (hrs : Rescaling r s) (ha : 0 ≤ a) :
    Integrable (fun t => production (flowLog ν r s t) (flowCoeff ν r s t) (order d))
      (volume.restrict (Icc a b)) := by
  let sf := h.smoothed (b := b) hrs ha
  have hE : Integrable (energyDensity (flowCoeff ν r s) (flowLog ν r s))
      (slab a b) := sf.e_int
  have hEintegrable : Integrable (fun t =>
      ∫ x, energyDensity (flowCoeff ν r s) (flowLog ν r s) (t,x))
      (volume.restrict (Icc a b)) := hE.integral_prod_left
  have hinner : (fun t =>
      ∫ x, energyDensity (flowCoeff ν r s) (flowLog ν r s) (t,x)) =ᵐ[
        volume.restrict (Icc a b)]
      (fun t => fisher (flowLog ν r s t) (flowCoeff ν r s t) (order d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (sf.mean_energy_at ht).value
  have hfisher : Integrable
      (fun t => fisher (flowLog ν r s t) (flowCoeff ν r s t) (order d))
      (volume.restrict (Icc a b)) := hEintegrable.congr hinner
  have hsub := hfisher.sub (integrable_const (d:ℝ))
  change Integrable (fun t => fisher (flowLog ν r s t) (flowCoeff ν r s t)
    (order d) - (d:ℝ)) (volume.restrict (Icc a b))
  exact hsub.congr (ae_of_all _ fun t => by simp)

theorem MomentFlow.entropy_integrable_positive (h : MomentFlow ν)
    (hS : StaticEstimate d) {t : ℝ} (ht : 0 < t) :
    Integrable (entropyIntegrand (canonicalDensity (ν t))) := by
  obtain ⟨hf,he,_,_⟩ := h.regular hS ht
  obtain ⟨p,C,hp,_,hpow,_⟩ := h.endpoint_power hS ht hf he
  exact (hf.entropyControl_of_power (he ▸ h.normal t ht.le) hpow).integrable_entropy hp

/-- The integrated entropy identity for the canonical densities on every
positive-time interval. -/
theorem MomentFlow.entropy_balance_positive (h : MomentFlow ν)
    (hS : StaticEstimate d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    entropyAt ν a - entropyAt ν b =
      ∫ t in Icc a b, dissipationAt ν t := by
  have hA := h.entropy_regularization_endpoint hS ha
    (h.regular hS ha).1 (h.regular hS ha).2.1
  have hB := h.entropy_regularization_endpoint hS (ha.trans hab)
    (h.regular hS (ha.trans hab)).1 (h.regular hS (ha.trans hab)).2.1
  have hleft : Tendsto (fun n =>
      entropyValue ν (regR n) (regS n) a - entropyValue ν (regR n) (regS n) b)
      atTop (𝓝 (entropyAt ν a - entropyAt ν b)) := by
    simpa [entropyAt] using hA.sub hB
  have hlim : ∀ t ∈ Icc a b,
      Tendsto (fun n => production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d)) atTop (𝓝 (dissipationAt ν t)) := by
    intro t ht
    have htpos : 0 < t := ha.trans_le ht.1
    obtain ⟨hf,he,_,hdfin⟩ := h.regular hS htpos
    have hs : Standard (densityMeasure (canonicalDensity (ν t))) :=
      he ▸ h.normal t htpos.le
    have hreg := hf.regProd_limit hs h.dim hdfin
    have hprodEq : (fun n => production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d)) =ᶠ[atTop]
      (fun n => regProd (canonicalDensity (ν t)) n) := by
      filter_upwards with n
      change production (logMix (ν t) (regR n) (regS n))
        (smoothedCoeff (diffusivity (ν t)) (regR n) (regS n)) (order d) =
        production (logMix (densityMeasure (canonicalDensity (ν t))) (regR n) (regS n))
          (smoothedCoeff (diffusivity (densityMeasure (canonicalDensity (ν t))))
            (regR n) (regS n)) (order d)
      conv_lhs => rw [he]
    simpa [dissipationAt] using hreg.congr' hprodEq.symm
  have hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d)‖ ≤ decayCap (128*(d:ℝ)) a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htpos : 0 < t := ha.trans_le ht.1
    have hnonneg := h.smoothed_nonneg (rescaling_reg n) htpos.le
    have hcap := h.smoothed_cap hS (rescaling_reg n) htpos
    have hdena : 0 < Real.exp (2*a)-1 := by
      rw [← Real.exp_zero]
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hden : Real.exp (2*a)-1 ≤ Real.exp (2*t)-1 := by
      exact sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [ht.1])) 1
    have hC : 0 ≤ 128*(d:ℝ) := by positivity
    have hcaple : decayCap (128*(d:ℝ)) t ≤ decayCap (128*(d:ℝ)) a := by
      unfold decayCap
      exact div_le_div_of_nonneg_left hC hdena hden
    change |smoothedProduction (ν t) (regR n) (regS n)| ≤ decayCap (128*(d:ℝ)) a
    rw [abs_of_nonneg hnonneg]
    exact hcap.trans hcaple
  have hprodInt (n : ℕ) : Integrable
      (fun t => production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d))
      (volume.restrict (Icc a b)) :=
    smoothed_production_integrable h (rescaling_reg n) ha.le
  have hprodAEM (n : ℕ) : AEStronglyMeasurable
      (fun t => production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d))
      (volume.restrict (Icc a b)) := (hprodInt n).aestronglyMeasurable
  have hprodTendsto : Tendsto (fun n =>
      ∫ t in Icc a b, production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d)) atTop
      (𝓝 (∫ t in Icc a b, dissipationAt ν t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => decayCap (128*(d:ℝ)) a)
      (Filter.Eventually.of_forall hprodAEM)
      (Filter.Eventually.of_forall hbound)
      (integrable_const (decayCap (128*(d:ℝ)) a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hlim t ht
  have hbalance (n : ℕ) := h.entropy_balance (rescaling_reg n) ha.le hab.le
  have hleftEq : (fun n =>
      entropyValue ν (regR n) (regS n) a - entropyValue ν (regR n) (regS n) b) =ᶠ[atTop]
      (fun n => ∫ t in Icc a b, production (flowLog ν (regR n) (regS n) t)
        (flowCoeff ν (regR n) (regS n) t) (order d)) := by
    filter_upwards with n
    exact hbalance n
  have hleft' := hleft.congr' hleftEq
  exact tendsto_nhds_unique hleft' hprodTendsto

end
end Landau.Velocity
