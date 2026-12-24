module

public import Landau.PhysicalEntropy

@[expose] public section

/-! Formula (24) with no normalization. The differential interpretation
of the production holds almost everywhere, and at every positive time
at which the entropy happens to be differentiable. -/

namespace Landau.Dynamics
open MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false

variable {H P : ℝ → ℝ} {s t y : ℝ}

theorem IntegratedLoss.derivative_eq (h : IntegratedLoss H P) (hm : AntitoneOn P (Ioi 0))
    (ht : 0 < t) (hy : HasDerivAt H y t) : y = -P t := by
  apply le_antisymm
  · apply le_of_tendsto (hy.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
      with u hu hu'
    have hut : u < t := hu
    have hb := (h.bounds hm (show 0 < u from hu') hut).1
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hut)]
    linarith
  · apply ge_of_tendsto (hy.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin] with u hu
    have htu : t < u := hu
    have hb := (h.bounds hm ht htu).2
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr htu)]
    linarith

theorem IntegratedLoss.absolute (h : IntegratedLoss H P) (hm : AntitoneOn P (Ioi 0))
    (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval H s t ∧
      ∀ᵐ x ∂volume.restrict (Icc s t), HasDerivAt H (-P x) x := by
  have hi : IntervalIntegrable (fun t => -P t) volume s t :=
    (hm.mono (show Set.uIcc s t ⊆ Ioi 0 by
      rw [uIcc_of_le hst]; exact fun _ hx => hs.trans_le hx.1)).intervalIntegrable.neg
  have hb (x : ℝ) (hx : x ∈ Icc s t) : H x - H s = ∫ u in s..x, -P u := by
    rcases hx.1.eq_or_lt with he|hl
    · simp [he]
    rw [intervalIntegral.integral_of_le hl.le,← integral_Icc_eq_integral_Ioc,integral_neg,
      ← h hs hl,neg_sub]
  have ha := (balance_derivative hst _ _ hi hb).1
  refine ⟨ha,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae ha.ae_differentiableAt]
    with x hx hdiff
  have he := (hdiff (by rwa [uIcc_of_le hst])).hasDerivAt
  rw [← h.derivative_eq hm (hs.trans_le hx.1) he]
  exact he

end
end Landau.Dynamics

namespace Landau.Paper
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {m s t y : ℝ}

def entropy (f : ℝ → V d → ℝ) (t : ℝ) := ∫ v, f t v * Real.log (f t v)

structure EntropyLaw (f : ℝ → V d → ℝ) : Prop where
  finite : ∀ t, 0 < t → production (f t) ≠ ⊤
  integrable : ∀ t, 0 < t → Integrable (fun v => f t v * Real.log (f t v))
  monotone : AntitoneOn (fun t => (production (f t)).toReal) (Ioi 0)
  balance : ∀ ⦃s t : ℝ⦄, 0 < s → s < t → entropy f s - entropy f t =
    ∫ u in Icc s t, (production (f u)).toReal

theorem entropy_law (hd : 2 ≤ d) (hf : Solution f f₀) (hm : 0 < m)
    (hmass : (∫ v, f₀ v) = m) : EntropyLaw f := by
  have h := (solution_iff hd).mp hf
  have hpos : 0 < ∫ v, f 0 v := by rwa [integral_congr_ae hf.initial,hmass]
  have hg := h.toSolution.asDensity hpos
  have he (u : ℝ) (hu : 0 ≤ u) :
      Velocity.entropyIntegrand (Velocity.JQHL.positivePart f u) =ᵐ[volume]
        Velocity.entropyIntegrand (f u) :=
    Velocity.entropyIntegrand_congr (h.slices _ hu).ae
  have hdiss (u : ℝ) (hu : 0 ≤ u) :
      Velocity.closedD (Velocity.JQHL.positivePart f u) = production (f u) :=
    (Velocity.closedD_congr (h.slices _ hu).ae).trans (production_eq (hf.slices _ hu)).symm
  refine ⟨fun _ => positive_time hd hf hm hmass,?_,?_,?_⟩
  · intro u hu
    obtain ⟨_,_,_,hc⟩ := hg.entropy_coordinates
    exact (hc _ hu).1.congr (he _ hu.le)
  · intro u hu v _ huv
    have hs : 0 < u := hu
    apply ENNReal.toReal_mono (positive_time hd hf hm hmass hs)
    refine (no_wait hd hf hm hmass hs.le huv).trans (mul_le_of_le_one_left' ?_)
    rw [ENNReal.ofReal_le_one,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr huv)
  · intro a b ha hab
    have hb := ha.trans hab
    have hl := hg.loss_original ha hab
    rw [integral_congr_ae (he _ ha.le),integral_congr_ae (he _ hb.le)] at hl
    refine hl.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact congrArg ENNReal.toReal (hdiss _ (ha.le.trans hu.1))

theorem EntropyLaw.absolute (h : EntropyLaw f) (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (entropy f) s t ∧
    ∀ᵐ x ∂volume.restrict (Icc s t), HasDerivAt (entropy f) (-(production (f x)).toReal) x :=
  Dynamics.IntegratedLoss.absolute h.balance h.monotone hs hst

theorem EntropyLaw.derivative (h : EntropyLaw f) (ht : 0 < t)
    (hy : HasDerivAt (entropy f) y t) : y = -(production (f t)).toReal :=
  Dynamics.IntegratedLoss.derivative_eq h.balance h.monotone ht hy

end
end Landau.Paper
