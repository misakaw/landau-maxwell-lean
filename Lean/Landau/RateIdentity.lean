module

public import Landau.StaticRemainder

@[expose] public section

/-! Equation (21) for the actual closed cost after Gaussian regularization,
and the a.e. differential inequality (22), keeping both remainders. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Dynamics Landau.High
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}

def imbalance (N : Fin d → ℝ) := hotMass N / (1-hotMass N)

structure DifferentialEstimate (M : ℝ → Fin d → ℝ) (U : Path d) (a b : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval (along M U) a b
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt (along M U) (rate M U t) t ∧
      deriv (along M U) t + 2*along M U t + along M U t ^ 2 / (64*d)
        + imbalance (M t) ^ 2 / 128 ≤ 0

theorem SmoothedFlow.differential (h : SmoothedFlow M U a b) (hab : a ≤ b)
    (hs : d = 2 → PlanarSpectralEstimate) : DifferentialEstimate M U a b := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.rate_integrable hab)
  obtain ⟨ha,hd⟩ := balance_derivative hab (along M U) (rate M U) hi (fun _ ht => h.balance ht)
  refine ⟨ha,?_⟩
  have hg : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ (along M U) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le hab] using ha.ae_differentiableAt
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.regular_ae hab,
    ae_restrict_of_ae hd,hg] with t ht hr he ht'
  refine ⟨by rw [← he ht]; exact ht'.hasDerivAt,?_⟩
  let _ := h.probability t ht
  have hh := hr.estimate_with_remainder h.dim hs (h.trace t ht)
  rw [he ht,rate,along,h.diffusion_eq t ht,imbalance]
  rw [neg_div] at hh
  linarith only [hh]

def regularizedD (ν : Curve d) (r s : ℝ) (t : ℝ) := (closedD (mix (ν t) r s)).toReal
def regularizedF (ν : Curve d) (r s : ℝ) (t : ℝ) := (closedF (mix (ν t) r s)).toReal

theorem MomentFlow.closed_smoothed (h : MomentFlow ν) (hrs : Rescaling r s)
    (ht : 0 ≤ t) :
    regularizedF ν r s t = along (flowCoeff ν r s) (flowLog ν r s) t + d ∧
    regularizedD ν r s t = along (flowCoeff ν r s) (flowLog ν r s) t := by
  have hp := h.smoothed_nonneg hrs ht
  have hs := h.normal t ht
  have hu := h.prepared r hrs.2.1 ht
  rw [regularizedF,regularizedD,hs.closedF_mix h.dim hrs hu,hs.closedD_mix h.dim hrs hu,
    ENNReal.toReal_ofReal (add_nonneg hp (Nat.cast_nonneg _)),ENNReal.toReal_ofReal hp]
  exact ⟨rfl,rfl⟩

theorem MomentFlow.energy_identity (h : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    regularizedF ν r s b - regularizedF ν r s a =
      ∫ t in Icc a b, phi (flowLog ν r s t) (flowCoeff ν r s t) (order d) := by
  have he := (h.smoothed hrs ha).balance (right_mem_Icc.mpr hab)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at he
  rw [(h.closed_smoothed hrs (ha.trans hab)).1,(h.closed_smoothed hrs ha).1,add_sub_add_right_eq_sub]
  exact he

end
end Landau.Velocity
