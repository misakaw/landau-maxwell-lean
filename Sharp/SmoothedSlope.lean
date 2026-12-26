module
public import Landau.EntropyBalance
public import Landau.RateIdentity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

/-- An actual derivative at each positive time for the Gaussian
regularization, from the energy balance and continuity of production. -/
theorem smoothed_loss_slope (hv : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 < t) :
    Tendsto (fun h => (entropyValue ν r s t - entropyValue ν r s (t+h))/h)
      (𝓝[≠] (0 : ℝ)) (𝓝 (along (flowCoeff ν r s) (flowLog ν r s) t)) := by
  let F := along (flowCoeff ν r s) (flowLog ν r s)
  let G := rate (flowCoeff ν r s) (flowLog ν r s)
  have hb : 0 ≤ t+1 := by linarith
  have hf := hv.smoothed (b := t+1) hrs (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (hf.rate_integrable hb)
  have hc := (balance_derivative hb F G hi (fun _ hx => hf.balance hx)).1.continuousOn
  rw [uIcc_of_le hb] at hc
  have hm : Icc (0:ℝ) (t+1) ∈ 𝓝 t := Icc_mem_nhds ht (by linarith)
  have hx : ContinuousAt F t := hc.continuousAt hm
  have hd : HasDerivAt (fun u => ∫ x in t..u, F x) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      ⟨Icc 0 (t+1),hm,hc.aestronglyMeasurable measurableSet_Icc⟩ hx
  apply hd.tendsto_slope_zero.congr'
  have hu : ∀ᶠ h in 𝓝[≠] (0:ℝ), -t < h :=
    (lt_mem_nhds (neg_neg_of_pos ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hu] with h hh
  have hi' : entropyValue ν r s t - entropyValue ν r s (t+h) = ∫ x in t..t+h, F x := by
    rcases le_total t (t+h) with hp|hp
    · rw [hv.entropy_balance hrs ht.le hp,intervalIntegral.integral_of_le hp,
        ← integral_Icc_eq_integral_Ioc]
      rfl
    rw [← neg_sub, hv.entropy_balance hrs (by linarith : 0 ≤ t+h) hp,
      intervalIntegral.integral_symm,intervalIntegral.integral_of_le hp,
      ← integral_Icc_eq_integral_Ioc]
    rfl
  rw [hi', intervalIntegral.integral_same,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

end
end Landau.Sharp
