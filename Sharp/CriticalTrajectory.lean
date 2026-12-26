module
public import Sharp.ExtremeCap2
public import Sharp.ExtremeCap3
public import Sharp.ExtremeCap4
public import Sharp.Cutoff
public import Sharp.StrictComparison
public import Sharp.PersistentExcess
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


variable {d : ℕ} {ν : Curve d} {t : ℝ}

theorem active_window (hv : MomentFlow ν) (ht : 0 < t) (hl : t ≤ uniformTime)
    {n : ℕ} (ha : ActiveSlice ν t n) :
    NarrowWindow (regularPath ν n 0) t ∧ scale t < 13/16 ∧
      (d = 2 → scale t < 271/500) := by
  have hh : (d:ℝ)+1 < ScaledD (regularPath ν n) t := by
    rw [regularPath_value hv ht]
    exact ha.2.1
  have hs : scale t < 13/16 :=
    lt_of_not_ge fun h => ha.2.2.1.not_ge (cv_cost hv ht n ha.1 h)
  have hf := regularPath_flow hv n
  have hw := ha.core hv ht hl
  have hd := dominant_needed hf (transition_needed hf (frontier_needed hf hw hh) hh)
    (regularPath_strict hv n) hh
  have h₂ : d = 2 → scale t < 271/500 := by
    intro he
    subst d
    by_contra! h
    norm_num at hh
    exact hh.not_ge (extreme_cap_2 hf.toNormalizedWeak.toWeak
      (hf.normal 0 le_rfl).normalized ht h)
  refine ⟨⟨⟨hd, fun he => by linarith only [h₂ he], fun _ => by linarith only [hs]⟩,?_⟩,hs,h₂⟩
  obtain ⟨i,hi,_,h₁,h₃,h₄⟩ := hd.2.2.2.2
  refine ⟨i,hi,lt_min (lt_min h₁ h₃) ?_⟩
  by_contra! hn
  apply hh.not_ge
  apply moving_early hf ht
  intro j
  by_cases hj : j=i
  · exact hj.symm ▸ hn
  exact hn.trans (div_le_div_of_nonneg_right (by linarith only [h₄ j hj,hi]) (order_pos hv.dim).le)

/-- A single initial measure, a uniform strict excess k > 1, and a
    fixed positive lower time. Only the sample time depends on n. -/
def CriticalTrajectory [NeZero d] (E : Experiment d) : Prop :=
  ∃ μ : Measure (Space d), Standard μ ∧ FewAtoms μ ∧ InteriorData μ ∧
    ∃ δ k, 0 < δ ∧ MinDiffusion μ δ ∧ 1 < k ∧
      ∀ᶠ n : ℕ in atTop, ∃ x, lowerTime d δ < x ∧
        NarrowWindow (regularPath (E.pathLaw μ) n 0) x ∧
        scale x < 13/16 ∧ (d = 2 → scale x < 271/500) ∧
        ActiveSlice (E.pathLaw μ) x n ∧
        (d:ℝ)+k < sliceValue (E.pathLaw μ) n x ∧
        k + k^2/(d:ℝ) < sliceCost (E.pathLaw μ) n x

theorem sharp_iff_no_critical [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ ¬ CriticalTrajectory E := by
  constructor
  · intro he
    rintro ⟨μ,hs,_,_,δ,k,hδ,_,hk,hh⟩
    have := hs.prob
    obtain ⟨n,x,hx,_,_,_,_,hw,_⟩ := hh.exists
    have hv := (E.velocity_solution hs hd).1
    have hu := sliceValue_le hv ((lowerTime_pos hd hδ).trans hx) n
    linarith only [hw,hk,hu,he]
  intro hn
  by_contra he
  obtain ⟨μ,hs,ha,hi,δ,k,hδ,hm,hk,hp⟩ := (persistent_iff E hd).mp he
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  apply hn
  refine ⟨μ,hs,ha,hi,δ,k,hδ,hm,hk,?_⟩
  filter_upwards [hp] with n h
  obtain ⟨x,hx,hl,hw,hA,hV,hC⟩ := h
  obtain ⟨hN,ht,h₂⟩ := active_window hv hw.1 hl hA
  exact ⟨x,hx,hN,ht,h₂,hA,hV,hC⟩

theorem sharp_iff_no_critical_all (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ ∀ E : Experiment d, ¬ CriticalTrajectory E := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  exact ⟨fun h E' => (sharp_iff_no_critical hd E').mp h,
    fun h => (sharp_iff_no_critical hd E).mpr (h E)⟩

end
end Landau.Sharp
