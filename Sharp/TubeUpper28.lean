module
public import Sharp.TubeClass28
public import Sharp.TagBranchSolution28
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

theorem criterion (hd : 2 ≤ d) (ht : 0 < t) (hC : 0 ≤ C)
    (hcap : ∀ ξ : Curve d, MomentFlow ξ → ∀ i, MinDiffusion (ξ 0) (diffusivity (ξ 0) i) →
      diffusivity (ξ 0) i ≤ b → ScaledD ξ t ≤ C) :
    scaled d b t ≤ C := by
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hh (f : ℝ → Space d → ℝ) (hf : JQHL.SmoothInitial f)
      (hn : Near (densityMeasure (f 0)) b) :
      (Real.exp (2*t)-1)*(closedD (f t)).toReal ≤ C := by
    have hg := hf.datum
    let g := JQHL.positivePart f
    have hu : Normalized (densityPath g 0) := by
      refine ⟨hg.weakEq.second _ le_rfl,⟨?_⟩,hg.centered,hg.trace⟩
      exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
    have he : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
      ((hg.slices t ht.le).canonical_ae rfl).trans (hf.slices t ht.le).ae
    have h0 : g 0 = f 0 := funext fun x => max_eq_left (hf.pos x).le
    obtain ⟨P,_,hP,hs,k,hk⟩ := hn
    rw [← h0] at hs hk
    have hv := P.standard_path zero_lt_one hg.weakEq hs
    obtain ⟨i,hi⟩ := Small.min_exists hv
    have hk' : diffusivity (P.path 1 (densityPath g) 0) k ≤ b := by
      rw [P.path_zero]
      exact hk
    have hb := hcap _ hv i hi ((hi.2.2 k).trans hk')
    rw [ScaledD,(hg.weakEq.frame_at (static_estimate hd) hu hP ht).2] at hb
    rw [← closedD_congr he]
    exact hb
  have hm : restrictedD d b t ≤ ENNReal.ofReal (C/(Real.exp (2*t)-1)) := by
    refine iSup_le fun f => iSup_le fun hf => iSup_le fun hn => ?_
    have hfin : closedD (f t) ≠ ⊤ := ne_top_of_le_ne_top
      (fixed_time_bounds (static_estimate hd) hd ht).1
      (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr (by rw [mul_comm];exact hh f hf hn))
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (by positivity),le_div_iff₀ hp,mul_comm] at hle
  exact hle

theorem uniform_small (hd : 2 ≤ d) {η : ℝ → ℝ}
    (hη : Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) (𝓝 0)) (hC : (d:ℝ)+1 < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin d, ∀ ρ : Measure (Space d),
      Standard ρ → diffusivity ρ i ≤ η t → Small.scaledOffer ρ i t < C := by
  rw [eventually_all]
  intro i
  by_contra hh
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ ρ : Measure (Space d), Standard ρ ∧
      diffusivity ρ i ≤ η t ∧ C ≤ Small.scaledOffer ρ i t := by
    simp only [Filter.Frequently,not_exists,not_and,not_le]
    exact hh
  obtain ⟨τ,hτ,hv⟩ := exists_seq_forall_of_frequently hf
  choose ρ hs he ho using hv
  have hh' : Tendsto (fun n => diffusivity (ρ n) i/τ n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hη.comp hτ)
    · filter_upwards [hτ.eventually self_mem_nhdsWithin] with n hn
      exact div_nonneg ((hs n).diffusivity_nonneg hd i) (show 0 < τ n from hn).le
    filter_upwards [hτ.eventually self_mem_nhdsWithin] with n hn
    exact div_le_div_of_nonneg_right (he n) (show 0 < τ n from hn).le
  have hl := Small.scaled_limit hd (Eventually.of_forall hs) le_rfl hτ hh'
  have heq : 2*Small.hotCost (relaxationRate d) 0 = 2 := by
    simpa using Small.hotCost_formula (relaxationRate_pos hd) (le_refl 0)
  rw [heq,show order d+2 = (d:ℝ)+1 by unfold order; ring] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hC)).exists
  exact (ho n).not_gt hn

theorem upper_eventually (hd : 2 ≤ d) {η : ℝ → ℝ}
    (hη : Tendsto (fun t => η t/t) (𝓝[>] (0:ℝ)) (𝓝 0)) (hC : (d:ℝ)+1 < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scaled d (η t) t ≤ C := by
  filter_upwards [self_mem_nhdsWithin,uniform_small hd hη hC] with t ht hu
  apply criterion hd ht (le_trans (by positivity) hC.le)
  intro ξ hv i hi hb
  exact (Small.dissipation_le_offer hv rfl ht hi).trans (hu i _ (hv.normal 0 le_rfl) hb).le

#print axioms criterion
#print axioms uniform_small
#print axioms upper_eventually

end Tube

end
end Landau.Sharp
