module
public import Sharp.PreciseCap2
public import Sharp.PreciseCap3
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Dynamics Landau.Velocity.Walk

def RefinedWindow {d : ℕ} (μ : Measure (Space d)) (t : ℝ) : Prop :=
  DominantWindow μ t ∧ (d = 2 → scale t < 113/200) ∧ (d = 3 → scale t < 108/125)

def RefinedTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, RefinedWindow μ τ → WalkBound μ τ ((d:ℝ)+1)

theorem refined_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ RefinedTests d := by
  have : NeZero d := ⟨by omega⟩
  rw [dominant_iff hd]
  refine ⟨fun h μ hs hf hi τ hw => h μ hs hf hi τ hw.1, ?_⟩
  intro h μ hs hf hi τ hw
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  have := hs.prob
  have hv := (E.velocity_solution hs hd).1
  by_contra hn
  have hh := lt_of_not_ge (mt (walk_iff E hd hs hw.1 _).mp hn)
  refine hn (h μ hs hf hi τ ⟨hw, ?_, ?_⟩)
  · intro he
    subst d
    by_contra! hu
    norm_num at hh
    exact hh.not_ge (precise_cap_2 hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized hw.1 hu)
  · intro he
    subst d
    by_contra! hu
    norm_num at hh
    exact hh.not_ge (precise_cap_3 hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized hw.1 hu)

end
end Landau.Sharp
