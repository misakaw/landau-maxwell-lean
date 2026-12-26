module
public import Sharp.SliceContinue
public import Sharp.NarrowCutoff
public import Sharp.CovCost
public import Sharp.BoundedContinuation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


/-- Uniform continuation on the original normalized weak curve. -/
theorem cutoff_continue {d : ℕ} {ν : Curve d} {a b : ℝ}
    (hw : Weak ν) (hn : Normalized (ν 0)) (hs : 13/16 ≤ scale a) (hab : a ≤ b)
    (hi : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  have ha := cutoff_pos.trans_le (scale_order.mp (scale_cutoff.le.trans hs))
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ha).2] at hi
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp (ha.trans_le hab)).2]
  apply slice_continue hv ha hab hi
  intro x hx n hr
  exact cv_cost hv (ha.trans_le hx.1) n hr (hs.trans (scale_order.mpr hx.1))

theorem bounded_short_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ BoundedShortCap E := by
  rw [realization_iff hd (local_weights d) E]
  refine ⟨fun h μ hs hb t ht _ => h μ hs hb t ht, ?_⟩
  intro h μ hs hb t ht
  rcases le_total t cutoffTime with h'|h'
  · exact h μ hs hb t ht ((scale_order.mpr h').trans_eq scale_cutoff)
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  exact cutoff_continue hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized
    scale_cutoff.ge h' (h μ hs hb cutoffTime cutoff_pos scale_cutoff.le)

def CutoffTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, NarrowWindow μ τ → scale τ ≤ 13/16 → WalkBound μ τ ((d:ℝ)+1)

theorem cutoff_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ CutoffTests d := by
  have : NeZero d := ⟨by omega⟩
  rw [narrow_iff hd]
  refine ⟨fun h μ hs hf hi τ hw _ => h μ hs hf hi τ hw, ?_⟩
  intro h μ hs hf hi τ hw
  rcases le_total τ cutoffTime with ht|ht
  · exact h μ hs hf hi τ hw ((scale_order.mpr ht).trans_eq scale_cutoff)
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  apply (walk_iff E hd hs hw.1.1.1 _).mp
  apply cutoff_continue hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized scale_cutoff.ge ht
  exact (walk_iff E hd hs cutoff_pos _).mpr
    (h μ hs hf hi cutoffTime (narrow_cutoff hd hw ht) scale_cutoff.le)

end
end Landau.Sharp
