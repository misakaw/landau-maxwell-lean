module
public import Sharp.LateSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}




theorem scaled_limit (hv : MomentFlow ν) (ht : 0 < t) (C : ℝ) :
    Tendsto (fun n => scaledGap C (along (flowCoeff ν (regR n) (regS n))
      (flowLog ν (regR n) (regS n))) t) atTop (𝓝 (scale t * (ScaledD ν t - C))) := by
  obtain ⟨hf,he,_,hfin⟩ := hv.regular (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  have hl : Tendsto (fun n => along (flowCoeff ν (regR n) (regS n))
      (flowLog ν (regR n) (regS n)) t) atTop (𝓝 (dissipationAt ν t)) := by
    refine (hf.regProd_limit hs hv.dim hfin).congr fun n => ?_
    change regProd (canonicalDensity (ν t)) n = smoothedProduction (ν t) (regR n) (regS n)
    rw [regProd,← he]
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hl).sub tendsto_const_nhds)

/-- Unconditional late-time comparison on the original weak flow.
The proof only differentiates Gaussian regularizations almost everywhere. -/
theorem physical_late (hv : MomentFlow ν) (ha : lastTime d ≤ a) (hab : a ≤ b) :
    scale b * (ScaledD ν b - ((d:ℝ)+1)) ≤ scale a * (ScaledD ν a - ((d:ℝ)+1)) := by
  have ha₀ := (lastTime_pos hv.dim).trans_le ha
  refine le_of_tendsto_of_tendsto' (scaled_limit hv (ha₀.trans_le hab) _)
    (scaled_limit hv ha₀ _) fun n => ?_
  have h := hv.smoothed (b := b) (rescaling_reg n) ha₀.le
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.rate_integrable hab)
  apply integrated_scaled hab _ _ hi (fun x hx => h.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [h.regular_ae hab,ae_restrict_mem measurableSet_Icc] with x hreg hx
  have := h.probability x hx
  exact late_slice hv (ha.trans hx.1) (rescaling_reg n) hreg

theorem physical_continue (hv : MomentFlow ν) (ha : lastTime d ≤ a) (hab : a ≤ b)
    (h : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  have ha₀ := (lastTime_pos hv.dim).trans_le ha
  have hn := (physical_late hv ha hab).trans (mul_nonpos_of_nonneg_of_nonpos
    (scale_range ha₀).1.le (sub_nonpos.mpr h))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (scale_range (ha₀.trans_le hab)).1)

/-- Any strict violation must also occur before a finite cutoff time
and for a bounded starting law with an explicitly hot principal direction. -/
theorem finite_hot_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
        (∃ i, tempCutoff d < diagonal ρ i) →
          ∀ t, 0 < t → t ≤ lastTime d → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  rw [hot_direction_iff hd E]
  constructor
  · exact fun h ρ hs hb hh t ht _ => h ρ hs hb hh t ht
  intro h ρ hs hb hh t ht
  rcases le_total t (lastTime d) with he | he
  · exact h ρ hs hb hh t ht he
  have := hs.prob
  exact physical_continue (E.velocity_solution hs hd).1 le_rfl he
    (h ρ hs hb hh _ (lastTime_pos hd) le_rfl)

#print axioms scaled_limit
#print axioms physical_late
#print axioms physical_continue
#print axioms finite_hot_iff
end
end Landau.Sharp
