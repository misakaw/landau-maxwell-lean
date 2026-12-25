module

public import Beams.Smooth
public import Beams.Moments
public import Beams.Integral
public import Beams.Entropy
public import NewBounds.Main
public import Landau.Results

@[expose] public section

namespace Landau.Velocity.Twin
open MeasureTheory Set Filter Topology Atom Walk Dynamics Atom.Beams
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h r s : ℝ}

variable {ν : Curve d} {a b t C : ℝ}

/- Integrability of the same time integrand as in the entropy balance,
following Landau.EntropyIdentity (where this lemma is private). -/
private theorem balance_integrable (h : MomentFlow ν)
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

/-- The lower bound on integrated production holds on the actual path
whose initial density is the double Gaussian in beam_initial_width. -/
theorem beam_entropy_gain (i : Fin d) (hv : MomentFlow ν) (he : ν 0 = (pair i).start) :
    ∃ K : ℝ, ∀ h ∈ Ioo (0:ℝ) 1,
      let r := Real.sqrt (1-h^2)
      ((d:ℝ)+1)/2 * Real.log (1/h) - K ≤
        ∫ t in Icc h 1, smoothedProduction (ν t) r (h^2) := by
  let : NeZero d := ⟨by have := hv.dim; omega⟩
  obtain ⟨K,hK⟩ := cloud_lower hv he
  obtain ⟨L,hL⟩ := at_one hv (static_estimate hv.dim)
  refine ⟨K+L,fun h hh => ?_⟩
  let r := Real.sqrt (1-h^2)
  have hr : Rescaling r (h^2) := beam_rescaling hh.1 hh.2
  have low := hK h ⟨hh.1,hh.2.le⟩ r hr
  rw [log_jac (Beams.standard i) hv.dim hh.1,
    Cloud.dimension_eq (Beams.standard i) hv.dim,exceptional i hv.dim] at low
  have up := hL _ _ hr
  have bal := hv.entropy_balance hr hh.1.le hh.2.le
  change ((d:ℝ)+1)/2 * Real.log (1/h) - (K+L) ≤
    ∫ t in Icc h 1, production (flowLog ν r (h^2) t) (flowCoeff ν r (h^2) t) (order d)
  rw [← bal,one_div,Real.log_inv]
  linarith only [low,up]

/-- It suffices to test a proposed cap on the single two-beam family. -/
theorem necessary_for_beams (i : Fin d) (hv : MomentFlow ν)
    (he : ν 0 = (pair i).start) (hC : 0 ≤ C)
    (hc : ∀ h ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc h 1,
      smoothedProduction (ν t) (Real.sqrt (1-h^2)) (h^2) ≤ C / (Real.exp (2*t)-1)) :
    (d:ℝ) + 1 ≤ C := by
  obtain ⟨K,hK⟩ := beam_entropy_gain i hv he
  refine entropy_obstruction hC ⟨K,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  exact ⟨fun t => smoothedProduction (ν t) (Real.sqrt (1-h^2)) (h^2),
    balance_integrable hv (beam_rescaling hh.1 hh.2) hh.1.le, hc h hh, hK h hh⟩

/-- For every width the witness is a solution in the actual supremum,
with the stated initial density and finite, integrable production on [h,1].
The constant is independent of the width. -/
theorem beam_family (hd : 2 ≤ d) (i : Fin d) :
    ∃ K : ℝ, ∀ h ∈ Ioo (0:ℝ) 1, ∃ f : ℝ → Space d → ℝ,
      JQHL.SmoothInitial f ∧
      (∀ x, f 0 x =
        (1/2 : ℝ) * (gauss (h^2) (x - Real.sqrt ((d:ℝ)*(1-h^2)) • e i) +
                    gauss (h^2) (x + Real.sqrt ((d:ℝ)*(1-h^2)) • e i))) ∧
      (∀ t ≥ 0, closedD (f t) ≠ ⊤) ∧
      Integrable (fun t => (closedD (f t)).toReal) (volume.restrict (Icc h 1)) ∧
      ((d:ℝ)+1)/2 * Real.log (1/h) - K ≤
        ∫ t in Icc h 1, (closedD (f t)).toReal := by
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  obtain ⟨K,hK⟩ := beam_entropy_gain i hv he
  refine ⟨K, fun h hh => ?_⟩
  let r := Real.sqrt (1-h^2)
  let f := flowDensity ν r (h^2)
  have hr : Rescaling r (h^2) := beam_rescaling hh.1 hh.2
  have eq : (fun t => smoothedProduction (ν t) r (h^2)) =ᵐ[volume.restrict (Icc h 1)]
      fun t => (closedD (f t)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 := hh.1.le.trans ht.1
    dsimp only [f]
    rw [flow_closed hv hr ht0, ENNReal.toReal_ofReal (hv.smoothed_nonneg hr ht0)]
  refine ⟨f,flow_smooth hv hr,beam_initial_width i he hh.1 hh.2,?_,
    (balance_integrable hv hr hh.1.le).congr eq, (hK h hh).trans_eq (integral_congr_ae eq)⟩
  intro t ht
  rw [show f = flowDensity ν r (h^2) from rfl, flow_closed hv hr ht]
  exact ENNReal.ofReal_ne_top

/-- The all-time constant in the paper, with the full smooth-data supremum. -/
def bestConstant (d : ℕ) : ℝ := sSup (scaledSupremum d '' Ioi (0:ℝ))

theorem necessary (hd : 2 ≤ d) (hC : 0 ≤ C)
    (hc : ∀ t, 0 < t → scaledSupremum d t ≤ C) : (d:ℝ)+1 ≤ C := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,hv,he⟩ := (Beams.standard i).existence hd
  apply necessary_for_beams i hv he hC
  intro h hh t ht
  have ht0 := hh.1.trans_le ht.1
  have hr := beam_rescaling hh.1 hh.2
  have hs := ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht0).1
    (flow_le hv hr ht0)
  rw [ENNReal.toReal_ofReal (hv.smoothed_nonneg hr ht0.le)] at hs
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  apply hs.trans
  rw [le_div_iff₀ hp, mul_comm]
  exact hc _ ht0

/-- The all-time bounds in Proposition 8, via integrated two-beam production. -/
theorem proposition_eight (hd : 2 ≤ d) :
    (d:ℝ)+1 ≤ bestConstant d ∧ bestConstant d ≤ Improved.bound d := by
  have hb : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
    refine ⟨Improved.bound d, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Improved.all_times hd hu
  have at_time : ∀ t, 0 < t → scaledSupremum d t ≤ bestConstant d :=
    fun t ht => le_csSup hb ⟨t, ht, rfl⟩
  have pos := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 2*1))
  have hn : 0 ≤ scaledSupremum d 1 := mul_nonneg pos.le ENNReal.toReal_nonneg
  refine ⟨necessary hd (hn.trans (at_time 1 zero_lt_one)) at_time, ?_⟩
  refine csSup_le ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact Improved.all_times hd ht

/-- A cap restricted just to normalized smooth positive data suffices. -/
theorem necessary_cap (hd : 2 ≤ d) (hC : 0 ≤ C)
    (hc : ∀ (f : ℝ → Space d → ℝ), JQHL.SmoothInitial f → ∀ t, 0 < t →
      closedD (f t) ≤ ENNReal.ofReal (C / (Real.exp (2*t)-1))) :
    (d:ℝ)+1 ≤ C := by
  apply necessary hd hC
  intro t ht
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  have hu : JQHL.supremum d t ≤ ENNReal.ofReal (C / (Real.exp (2*t)-1)) :=
    iSup_le fun f => iSup_le fun hf => hc f hf t ht
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (div_nonneg hC hp.le)] at h
  rw [scaledSupremum,mul_comm]
  exact (le_div_iff₀ hp).mp h

theorem necessary_comparison (hd : 2 ≤ d) (hC : 0 < C)
    (hc : ∀ (f : ℝ → Space d → ℝ), JQHL.SmoothInitial f → ∀ t, 0 < t →
      closedD (f t) ≤ extendedDecayProfile C t (closedD (f 0))) :
    (d:ℝ)+1 ≤ C :=
  necessary_cap hd hC.le fun f hf t ht => (hc f hf t ht).trans (extended_cap hC ht _)

/-- The last sentence of Proposition 8 with the weak equation and physical
normalization of Paper.improved_comparison. Only the cap is needed, so no
sign condition on a putative constant has to be assumed. -/
theorem paper_necessary (hd : 2 ≤ d)
    (hc : ∀ (f : ℝ → Paper.V d → ℝ) (f₀ : Paper.V d → ℝ) (m s t : ℝ),
      Paper.Solution f f₀ → 0 < m → (∫ v, f₀ v) = m → 0 ≤ s → s < t →
      let y := Paper.scaled m (f s)
      let factor := Real.exp (-2*m*(t-s))
      let cap := ENNReal.ofReal (C/(Real.exp (2*m*(t-s))-1))
      let rhs := if y = ⊤ then cap else
        ENNReal.ofReal (factor*y.toReal / (1+(1-factor)*y.toReal/C))
      Paper.scaled m (f t) ≤ rhs ∧ rhs ≤ cap) :
    (d:ℝ)+1 ≤ C := by
  have hbound : (d:ℝ)+1 ≤ max C 0 := by
    apply necessary_cap hd (le_max_right _ _)
    intro f hf t ht
    have hs := (Paper.solution_iff hd).mpr hf.toInitialValue
    have he := hc f (f 0) 1 0 t hs zero_lt_one hf.unit le_rfl ht
    have hu := he.1.trans he.2
    simp only [Paper.scaled, Paper.production_eq (hs.slices _ ht.le),
      ENNReal.ofReal_one,one_pow,div_one,mul_one,sub_zero] at hu
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
    exact hu.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) hp.le))
  rcases le_max_iff.mp hbound with h|h
  · exact h
  · linarith [Nat.cast_nonneg (α := ℝ) d]

#print axioms beam_initial_width
#print axioms flow_smooth
#print axioms conditional_variance
#print axioms conditional_bounds
#print axioms conditional_expansion
#print axioms branch_moment
#print axioms cloud_lower
#print axioms at_one
#print axioms entropy_obstruction
#print axioms beam_entropy_gain
#print axioms beam_family
#print axioms necessary_for_beams
#print axioms proposition_eight
#print axioms necessary_cap
#print axioms necessary_comparison
#print axioms paper_necessary

end
end Landau.Velocity.Twin
