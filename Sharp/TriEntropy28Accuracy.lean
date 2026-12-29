module
public import Sharp.TriEntropy28Spin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

/-- Uniformity in the mesh is needed separately at each fixed label.
No bound on the largest label is prescribed. -/
structure Tests (s l : ℝ) (v : Tag) : Prop where
  advancing : ∀ a ∈ Ioc (0:ℝ) s, ∃ K : ℝ, 0 ≤ K ∧
    ∀ N : ℕ, 0 < N → ∀ u ∈ Icc a s, AxialFrozen K s l u N v
  sweeping : ∃ K : ℝ, 0 ≤ K ∧
    ∀ N : ℕ, 0 < N → ∀ z ∈ Icc (0:ℝ) 1, TurnFrozen K s l N v z

theorem Data.axial_accuracy (h : Data p v t s l η) (ht : ∀ i, Tests s l (v i))
    {a : ℝ} (ha : a ∈ Ioc (0:ℝ) s) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u ∈ Icc a s,
      |∑ i, p i * axialError (Rotation.root u) s (Rotation.root s) l u N (v i)| ≤ ε := by
  have hi (i : ι) : ∀ᶠ N in atTop, ∀ u ∈ Icc a s,
      |axialError (Rotation.root u) s (Rotation.root s) l u N (v i)| ≤ ε := by
    obtain ⟨K,hk,hf⟩ := (ht i).advancing a ha
    have hs := (slack_zero K t).eventually (gt_mem_nhds (mul_pos he h.window.pos))
    filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with M hm hn
    intro u hu
    have hr : u ∈ Ioc (0:ℝ) s := ⟨ha.1.trans_le hu.1,hu.2⟩
    exact (h.axial_slack hr hn hk _ (hf M hn u hu)).trans ((div_le_iff₀ h.window.pos).mpr hm.le)
  filter_upwards [Filter.eventually_all.mpr hi] with M hM
  exact fun u hu => h.absolute_sum (fun i => hM i u hu)

theorem Data.turn_accuracy (h : Data p v t s l η) (ht : ∀ i, Tests s l (v i))
    (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ z ∈ Icc (0:ℝ) 1,
      |∑ i, p i * turnError (Rotation.root s) l N (v i) z| ≤ ε := by
  have hi (i : ι) : ∀ᶠ N in atTop, ∀ z ∈ Icc (0:ℝ) 1,
      |turnError (Rotation.root s) l N (v i) z| ≤ ε := by
    obtain ⟨K,hk,hf⟩ := (ht i).sweeping
    filter_upwards [(slack_zero K t).eventually (gt_mem_nhds he),eventually_gt_atTop (0:ℕ)]
      with M hm hn
    exact fun z hz => (h.turn_slack hn hk _ (hf M hn z hz)).trans hm.le
  filter_upwards [Filter.eventually_all.mpr hi] with M hM
  exact fun z hz => h.absolute_sum (fun i => hM i z hz)

#print axioms Data.axial_accuracy
#print axioms Data.turn_accuracy

end TriEntropy
end
end Landau.Sharp
