module
public import Sharp.ExtremeLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


/-- The upper comparison based on the directional bounds alone has a
    nonvanishing loss. No limit of p at zero is assumed. -/
theorem extreme_barrier_floor {d : ℕ} {M : ℝ} (hd : 2 ≤ d) (hM : 0 ≤ M)
    {p g : ℝ → ℝ}
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ Icc (0:ℝ) M ∧
      HasDerivAt (fun r => scale r * p r) (g t) t ∧
      2*Real.exp (-2*t)*(extremeBound d t - (p t)^2/(d:ℝ)) ≤ g t) :
    offsetRoot d ≤ M := by
  have hD : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_contra! hlt
  have hx : M + M^2/(d:ℝ) < 3 + 1/(2*order d) := by
    rw [← offsetRoot_eq hd]
    exact add_lt_add_of_lt_of_le hlt (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hM hlt.le 2) hD.le)
  obtain ⟨k,hk,hk'⟩ := exists_between hx
  let c := k-M^2/(d:ℝ)
  have hc : M < c := by unfold c;linarith
  have hc₀ := hM.trans hc.le
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hw.and ((extreme_limit hd).eventually (lt_mem_nhds hk')))
  let F := fun t => scale t*p t - scale t*c
  have hf (x : ℝ) (h : x ∈ Ioo 0 b) :
      HasDerivAt F (g x-2*Real.exp (-2*x)*c) x ∧ 0 ≤ g x-2*Real.exp (-2*x)*c := by
    have ⟨⟨hp,hg,ha⟩,he⟩ := hsub h
    have hs : HasDerivAt scale (2*Real.exp (-2*x)) x := by
      unfold scale
      convert (((hasDerivAt_id' x).const_mul (-2)).exp.const_sub 1) using 1
      ring
    have hh : c ≤ extremeBound d x-(p x)^2/(d:ℝ) := by
      exact sub_le_sub he.le (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.1 hp.2 2) hD.le)
    exact ⟨hg.sub (hs.mul_const c),sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ha)⟩
  have hm : MonotoneOn F (Ioo 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (f' := fun t => g t-2*Real.exp (-2*t)*c)
    · exact fun x h => (hf x h).1.continuousAt.continuousWithinAt
    · exact fun x h => (hf x (interior_subset h)).1.hasDerivWithinAt
    · exact fun x h => (hf x (interior_subset h)).2
  obtain ⟨a,ha,hb'⟩ := exists_between (show 0 < b from hb)
  have ha' : a ∈ Ioo 0 b := ⟨ha,hb'⟩
  have hz : Tendsto (fun x => -(scale x*c)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun x => -(scale x*c)) := by unfold scale;fun_prop
    simpa [scale] using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hge : 0 ≤ F a := by
    apply le_of_tendsto hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with x hx hl
    have hw' : x ∈ Ioo 0 b := ⟨hx,lt_trans hl hb'⟩
    refine le_trans ?_ (hm hw' ha' (le_of_lt hl))
    have hx' := (hsub hw').1.1.1
    unfold F
    linarith only [mul_nonneg (scale_range hw'.1).1.le hx']
  have hl := ((hsub ha').1.1.2).trans_lt hc
  exact (sub_neg.mpr (mul_lt_mul_of_pos_left hl (scale_range ha).1)).not_ge hge

end
end Landau.Sharp
