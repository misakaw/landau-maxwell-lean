module
public import Sharp.StepError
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

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

/-- No smooth tangent is needed. Every family of forward transports
with bounded mean-square speeds must have asymptotic work at least
the actual dissipation. The time threshold is uniform in the transport. -/
theorem forced_raw_work (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (hu : WeakScores P Y U)
    (hc : scoreCost P (prescribed (ν 0) t) 1 U = dissipationAt ν t + d)
    (B : ℝ) {K : ℝ} (hk : K < dissipationAt ν t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Ω → Space d,
      MeasurePreserving (travel Y V h) P (ν (t+h)) →
      speedSq P V ≤ B → K < tangentPair P U V := by
  have := (hv.normal t ht.le).prob
  obtain ⟨hf,he,_,hfin⟩ := hv.regular (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  let E (n : ℕ) := ∑ i, Real.sqrt (spread P (ν t) U n (.inl i))*Real.sqrt B
  have hl : Tendsto (fun n => along (flowCoeff ν (regR n) (regS n))
      (flowLog ν (regR n) (regS n)) t) atTop (𝓝 (dissipationAt ν t)) := by
    refine (hf.regProd_limit hs hv.dim hfin).congr fun n => ?_
    change regProd (canonicalDensity (ν t)) n = smoothedProduction (ν t) (regR n) (regS n)
    rw [regProd,← he]
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,zero_mul,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ =>
        (spread_vanishes hv ht hy hu hc i).sqrt.mul_const (Real.sqrt B)))
  have hlim₀ := hl.sub hE
  rw [sub_zero] at hlim₀
  obtain ⟨n,hn⟩ := (hlim₀.eventually (lt_mem_nhds hk)).exists
  obtain ⟨L,hL,hL'⟩ := exists_between (lt_sub_iff_add_lt.mp hn)
  have hr := rescaling_reg n
  have := normalNoise_prob d hr.2.1
  have hlim : Tendsto (fun h : ℝ => h*(regR n^2*B)/(2*regS n) + (K+E n))
      (𝓝[>] 0) (𝓝 (K+E n)) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hh.mul_const (regR n^2*B)).div_const (2*regS n)).add_const (K+E n))
  filter_upwards [forced_work hv hr ht hL',hlim.eventually (gt_mem_nhds hL),
    self_mem_nhdsWithin] with h hh hhi hp
  have hpos : 0 < h := hp
  intro V hz hb
  have hm (i : Fin d) : MemLp (fun ω => V ω i) 2 P := by
    have ha := ((hv.normal (t+h) (by positivity)).velocity i).comp_measurePreserving hz
    have hb' := ((hv.normal t ht.le).velocity i).comp_measurePreserving hy
    convert (ha.sub hb').const_mul h⁻¹ using 1
    funext ω
    simp [travel,hpos.ne']
  have h₁ := hh _ _ _ (observe_law hy (regR n) hr.2.1) (observed_step hv ht hpos hz hr)
  rw [lifted_speed P V (regR n) hr.2.1] at h₁
  have h₂ := step_error hv ht hy hu n hm hb
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (sq_nonneg (regR n))) hpos.le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.2.1.le)
  unfold E at hhi
  linarith only [h₁,h₂,h₃,hhi]

end
end Landau.Sharp
