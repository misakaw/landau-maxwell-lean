module

public import Landau.AtomScale

@[expose] public section

/-! A monotone density argument at the logarithmic endpoint. One-sided
dilations approach 1 from both sides. No derivative of the error term
in the entropy expansion is taken. -/

namespace Landau.Dynamics
open MeasureTheory Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {H P : ℝ → ℝ} {s t a k C : ℝ}

def IntegratedLoss (H P : ℝ → ℝ) : Prop :=
  ∀ ⦃s t⦄, 0 < s → s < t → H s - H t = ∫ u in Icc s t, P u

theorem IntegratedLoss.bounds (h : IntegratedLoss H P) (hm : AntitoneOn P (Ioi 0))
    (hs : 0 < s) (hst : s < t) :
    (t-s) * P t ≤ H s - H t ∧ H s - H t ≤ (t-s) * P s := by
  have hsub : Icc s t ⊆ Ioi (0:ℝ) := fun _ hx => hs.trans_le hx.1
  have hi : IntegrableOn P (Icc s t) := (hm.mono hsub).integrableOn_isCompact isCompact_Icc
  rw [h hs hst]
  have ha := setIntegral_mono_on (f := fun _ => P t) (integrableOn_const) hi
    measurableSet_Icc (fun u hu => hm (hsub hu) (hs.trans hst) hu.2)
  have hb := setIntegral_mono_on (g := fun _ => P s) hi (integrableOn_const)
    measurableSet_Icc (fun u hu => hm hs (hsub hu) hu.1)
  rw [setIntegral_const,Real.volume_real_Icc_of_le hst.le,smul_eq_mul] at ha hb
  exact ⟨ha,hb⟩

theorem dilation_zero (ha : 0 < a) :
    Tendsto (fun t => a*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul a
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos ha ht

theorem quotient_tendsto (hl : Tendsto (fun t => H t + k * Real.log t) (𝓝[>] (0:ℝ)) (𝓝 C))
    (ha : 0 < a) : Tendsto (fun t => (H t - H (a*t))/(a-1))
      (𝓝[>] (0:ℝ)) (𝓝 (k * slope Real.log 1 a)) := by
  have hs := ((hl.sub (hl.comp (dilation_zero ha))).add_const (k * Real.log a)).div_const (a-1)
  rw [sub_self,zero_add,mul_div_assoc] at hs
  rw [slope_def_field,Real.log_one,sub_zero]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp
  rw [Real.log_mul ha.ne' (show 0 < t from ht).ne']
  ring

theorem IntegratedLoss.logarithmic_rate (h : IntegratedLoss H P) (hm : AntitoneOn P (Ioi 0))
    (hl : Tendsto (fun t => H t + k * Real.log t) (𝓝[>] (0:ℝ)) (𝓝 C)) :
    Tendsto (fun t => t * P t) (𝓝[>] (0:ℝ)) (𝓝 k) := by
  have hr : Tendsto (fun a => k * slope Real.log 1 a) (𝓝[≠] (1:ℝ)) (𝓝 k) := by
    simpa using (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope.const_mul k
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hr' := hr.mono_left (nhdsGT_le_nhdsNE _)
    obtain ⟨a,(ha : 1 < a),hab⟩ :=
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hr'.eventually_const_lt hb)).exists
    have hu := (quotient_tendsto hl (zero_lt_one.trans ha)).eventually_const_lt hab
    filter_upwards [hu,self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    have hm' := (h.bounds hm ht0 (lt_mul_of_one_lt_left ht0 ha)).2
    refine ht.trans_le ((div_le_iff₀ (sub_pos.mpr ha)).mpr ?_)
    exact hm'.trans_eq (by ring)
  intro b hb
  have hr' := hr.mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨a,ha,hab⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one))).and
      (hr'.eventually_lt_const hb)).exists
  have hu := (quotient_tendsto hl ha.1).eventually_lt_const hab
  filter_upwards [hu,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have hm' := (h.bounds hm (mul_pos ha.1 ht0) (mul_lt_of_lt_one_left ht0 ha.2)).1
  refine lt_of_le_of_lt ((le_div_iff_of_neg (sub_neg.mpr ha.2)).mpr ?_) ht
  nlinarith

end
end Landau.Dynamics
