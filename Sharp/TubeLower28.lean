module
public import Sharp.TubeClass28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tube

open Landau.Dynamics Landau.Velocity.Atom

variable {f : ℝ → Space d → ℝ} {C δ : ℝ} {i : Fin d}

theorem regular_near (hv : MomentFlow ν) (hδ : diffusivity (ν 0) i = 0)
    (hr : Rescaling r s) (hs : s ≤ b) :
    Near (densityMeasure (flowDensity ν r s 0)) b := by
  apply near_self (i := i) (hv.smoothed_standard hr 0 le_rfl)
  unfold flowDensity
  rw [(hv.normal 0 le_rfl).coeff_mix hv.dim hr,smoothedCoeff,hδ,mul_zero,zero_add]
  exact hs

/-- Smooth, positive normalized witnesses can be taken with arbitrarily
small strictly positive axial diffusivity. No comparison at t=0 is used. -/
theorem singular_le (hv : MomentFlow ν) (hδ : diffusivity (ν 0) i = 0)
    (ht : 0 < t) (hb : 0 < b) :
    ScaledD ν t ≤ scaled d b t := by
  obtain ⟨hf,he⟩ := hv.canonical (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  have hung : closedD (canonicalDensity (ν t)) ≤ restrictedD d b t := by
    apply le_of_tendsto (hf.closedD_limit hs hv.dim)
    filter_upwards [tendsto_regS.eventually (gt_mem_nhds hb)] with n hn
    rw [regDensity,← he]
    exact le_iSup_of_le (flowDensity ν (regR n) (regS n))
      (le_iSup_of_le (Twin.flow_smooth hv (rescaling_reg n))
        (le_iSup_of_le (regular_near hv hδ (rescaling_reg n) hn.le) le_rfl))
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (restricted_finite hv.dim ht b) hung)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

theorem beam_zero (i : Fin d) : diffusivity (Beams.pair i).start i = 0 := by
  have he : diagonal (Beams.pair i).start i = d := by
    rw [Landau.Velocity.diagonal,rawMoment,Beams.integral_pair]
    simp only [Pi.neg_apply,neg_mul_neg,Beams.tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  rw [diffusivity,he,sub_self,zero_div]

theorem beam_below (hd : 2 ≤ d) {η : ℝ → ℝ} (hη : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < η t)
    {B : ℝ} (hb : B < (d:ℝ)+1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), B < scaled d (η t) t := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  have hl := (hv.toNormalizedWeak.toWeak.atomic (static_estimate hd)
    (Beams.standard i).normalized he).exponential
  rw [Beams.exceptional i hd] at hl
  have h₀ : diffusivity (ν 0) i = 0 := by rw [he,beam_zero]
  filter_upwards [self_mem_nhdsWithin,hl.eventually (lt_mem_nhds hb),hη] with t ht h hη'
  exact h.trans_le (singular_le hv h₀ ht hη')

#print axioms singular_le
#print axioms beam_below

end Tube

end
end Landau.Sharp
