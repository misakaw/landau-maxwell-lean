module
public import Sharp.PhysicalEarly
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}






/-- The part of covariance-time space not settled by the preceding
estimates. Both spectral conditions are imposed on the same direction. -/
def Remaining (ρ : Measure (Space d)) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ lastTime d ∧ ∃ i,
    max (tempCutoff d) ((d:ℝ)-8*(d:ℝ)*order d*(Real.exp (2*t)-1)) < diagonal ρ i

theorem excluded_early (hv : MomentFlow ν) (ht : 0 < t)
    (hh : ∃ i, tempCutoff d < diagonal (ν 0) i) (hlt : t ≤ lastTime d)
    (hn : ¬Remaining (ν 0) t) : ScaledD ν t ≤ (d:ℝ)+1 := by
  apply physical_early hv ht
  intro i
  rw [diffusivity,le_div_iff₀ (order_pos hv.dim)]
  by_contra! h
  have hl : (d:ℝ)-8*(d:ℝ)*order d*(Real.exp (2*t)-1) < diagonal (ν 0) i :=
    by linarith only [h]
  obtain ⟨j,hj⟩ := hh
  apply hn
  refine ⟨ht,hlt,?_⟩
  rcases le_total (diagonal (ν 0) i) (diagonal (ν 0) j) with hij|hij
  · exact ⟨j,max_lt hj (hl.trans_le hij)⟩
  exact ⟨i,max_lt (hj.trans_le hij) hl⟩

def RemainingCap [NeZero d] (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
    ∀ t, Remaining ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1

theorem remaining_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ RemainingCap E := by
  rw [finite_hot_iff hd E]
  constructor
  · rintro h ρ hs hb τ ⟨ht,hl,i,hi⟩
    exact h ρ hs hb ⟨i,(lt_of_le_of_lt (le_max_left _ _) hi)⟩ τ ht hl
  intro h ρ hs hb hh τ ht hl
  by_cases hx : Remaining ρ τ
  · exact h ρ hs hb τ hx
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  exact excluded_early hv ht (he.symm ▸ hh) hl (he.symm ▸ hx)

theorem remaining_counterexample [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d ≠ (d:ℝ)+1 ↔
      ∃ ρ : Measure (Space d), Standard ρ ∧ BoundedStart ρ ∧
        ∃ t, Remaining ρ t ∧ (d:ℝ)+1 < ScaledD (E.pathLaw ρ) t := by
  rw [Ne,remaining_iff hd E,RemainingCap]
  push Not
  rfl

#print axioms excluded_early
#print axioms remaining_iff
#print axioms remaining_counterexample
end
end Landau.Sharp
