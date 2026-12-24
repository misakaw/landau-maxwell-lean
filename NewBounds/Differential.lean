module

public import NewBounds.Main

@[expose] public section

/-! The static and regularized differential inequalities with the improved denominator. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Dynamics Landau.High Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}

theorem StaticHypotheses.sharper {u : Space d → ℝ}
    (h : StaticHypotheses u) (hd : 2 ≤ d) :
    phi u (diffusion u) (order d) + 2 * (closedD (densityOf u)).toReal +
      2*(closedD (densityOf u)).toReal^2 / Improved.bound d ≤
      -imbalance (diffusion u)^2/128 := by
  let _ := h.standard.prob
  rw [h.production_eq hd]
  exact Improved.strengthened hd (h.regular hd) h.standard.trace

structure SharperDifferential (M : ℝ → Fin d → ℝ) (U : Path d) (a b : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval (along M U) a b
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt (along M U) (rate M U t) t ∧
      deriv (along M U) t + 2*along M U t + 2*(along M U t)^2 / Improved.bound d
        + imbalance (M t) ^ 2 / 128 ≤ 0

theorem SmoothedFlow.sharper (h : SmoothedFlow M U a b) (hab : a ≤ b)
    : SharperDifferential M U a b := by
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
  have hh := Improved.strengthened h.dim hr (h.trace t ht)
  rw [he ht,rate,along,h.diffusion_eq t ht,imbalance]
  rw [neg_div] at hh
  linarith only [hh]


end
end Landau.Velocity
