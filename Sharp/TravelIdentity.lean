module
public import Sharp.EntropyCoupling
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

/-- A two-sided L² tangent of any coupling recovers the exact
regularized production. Only the law at each time is prescribed. -/
theorem travel_identity (hv : MomentFlow ν) (hrs : Rescaling r s)
    (ht : 0 < t) {V : Ω → Space d} {W : ℝ → Ω → Space d}
    (hy : MeasurePreserving Y P (law (logMix (ν t) r s)))
    (hz : ∀ᶠ h in 𝓝[≠] (0:ℝ),
      MeasurePreserving (travel Y (W h) h) P (law (logMix (ν (t+h)) r s)))
    (hV : ∀ i, MemLp (fun ω => V ω i) 2 P)
    (herr : ∀ i, Tendsto (fun h => ∫ ω, (W h ω i-V ω i)^2 ∂P)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    along (flowCoeff ν r s) (flowLog ν r s) t =
      -workPair P (logMix (ν t) r s) Y V := by
  have hu : ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 ≤ t+h := by
    filter_upwards [(lt_mem_nhds (neg_neg_of_pos ht)).filter_mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))] with h hh
    linarith
  have hw (i : Fin d) : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (fun ω => W h ω i) 2 P := by
    filter_upwards [hu,hz,self_mem_nhdsWithin] with h hh hZ hn
    have he : h ≠ 0 := hn
    have ha := ((hv.prepared r hrs.2.1 hh).velocity i).comp_measurePreserving hZ
    have hb := ((hv.prepared r hrs.2.1 ht.le).velocity i).comp_measurePreserving hy
    convert (ha.sub hb).const_mul h⁻¹ using 1
    funext ω
    simp [travel,he]
  have hsum : Tendsto (fun h => speedSq P (W h)) (𝓝[≠] (0:ℝ)) (𝓝 (speedSq P V)) :=
    tendsto_finsetSum Finset.univ fun i _ => scalar_speed_limit (hV i) (hw i) (herr i)
  let u := logMix (ν t) r s
  have hpair : Tendsto (fun h => workPair P u Y (W h)) (𝓝[≠] (0:ℝ))
      (𝓝 (workPair P u Y V)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      scalar_pair_limit ((score_mem hv hrs ht.le i).comp_measurePreserving hy)
        (hV i) (hw i) (herr i)
  have hlim := (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hsum).div_const
    (2*s)).sub hpair
  rw [zero_mul,zero_div,zero_sub] at hlim
  have hl := smoothed_loss_slope hv hrs ht
  have hi := (hu.and hz).mono fun h hh => travel_loss hv hrs ht.le hh.1 hy hh.2
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (hl.mono_left (nhdsGT_le_nhdsNE _))
      (hlim.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [hi.filter_mono (nhdsGT_le_nhdsNE _),self_mem_nhdsWithin] with h hh hp
    rw [div_le_iff₀ (show 0 < h from hp),mul_comm]
    exact hh
  apply le_of_tendsto_of_tendsto (hlim.mono_left (nhdsLT_le_nhdsNE _))
    (hl.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [hi.filter_mono (nhdsLT_le_nhdsNE _),self_mem_nhdsWithin] with h hh hp
  rw [le_div_iff_of_neg (show h < 0 from hp),mul_comm]
  exact hh

end
end Landau.Sharp
