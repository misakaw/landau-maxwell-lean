module
public import Sharp.MovingWidth
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Landau.Dynamics Landau.Velocity.Walk

def NarrowWindow {d : ℕ} (μ : Measure (Space d)) (t : ℝ) : Prop :=
  RefinedWindow μ t ∧ ∃ i, (d:ℝ)/2 < diagonal μ i ∧
    diffusivity μ i < min (min (width d) (rampWidth d t)) (movingWidth d t)

def NarrowTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, NarrowWindow μ τ → WalkBound μ τ ((d:ℝ)+1)

theorem narrow_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ NarrowTests d := by
  have : NeZero d := ⟨by omega⟩
  rw [refined_iff hd]
  refine ⟨fun h μ hs hf hi τ hw => h μ hs hf hi τ hw.1, ?_⟩
  intro h μ hs hf hi τ hw
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  apply (walk_iff E hd hs hw.1.1 _).mp
  obtain ⟨i, hi', _, h₁, h₂,ht⟩ := hw.1.2.2.2.2
  by_cases hm : diffusivity μ i < movingWidth d τ
  · exact (walk_iff E hd hs hw.1.1 _).mpr (h μ hs hf hi τ
      ⟨hw, i, hi', lt_min (lt_min h₁ h₂) hm⟩)
  apply moving_early hv hw.1.1
  rw [he]
  intro j
  by_cases hj : j=i
  · exact hj.symm ▸ le_of_not_gt hm
  refine (le_of_not_gt hm).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [ht j hj,hi']) (order_pos hd).le

end
end Landau.Sharp
