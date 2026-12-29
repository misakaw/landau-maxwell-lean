module
public import Sharp.TriEntropy28Warm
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

/-- Only compact intervals of strictly positive width appear in this test.
The mesh threshold may depend on the interval and on the finite labels. -/
structure EstimatesOn (p : ι → ℝ) (v : ι → Tag) (t s l η : ℝ) : Prop where
  start : HasStart p v t s l
  side : ∀ N, Ready (Rotation.root s) N →
    (2*residual p v s l N)^2 ≤ 44/25*(s^2*l/2)
  restoring : ∀ N, Ready (Rotation.root s) N →
    ∀ z ∈ Icc (0:ℝ) 1, Pivot.RestoreApprox s l (restore p v s l η N) z
  rolling : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Ready (Rotation.root s) N →
    ∀ z ∈ Icc (0:ℝ) 1, Pivot.TurnApprox t l ε (turn p v s l N) z
  moving : ∀ a ∈ Ioc (0:ℝ) s, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ u ∈ Icc a s,
    Ready (Rotation.root u) N → Pivot.AxialApprox t s l ε (axial p v s l N) u

theorem Data.to_paths (hc : TimeLaw) (h : Data p v t s l η)
    (he : EstimatesOn p v t s l η) (hε : 0 < ε) :
    ∀ᶠ N in atTop, Nonempty (Pivot.FinitePaths t s l (profile p v s l η N) ε) := by
  obtain ⟨a,ha,hi⟩ := (h.small_start hc he.start hε).exists
  filter_upwards [hi,ready_interval ha.1 h.small,he.rolling ε hε,he.moving a ha ε hε]
    with M hm hr ht hd
  have hs := hr s (right_mem_Icc.mpr ha.2)
  refine ⟨⟨a,axial p v s l M,turn p v s l M,restore p v s l η M,residual p v s l M,
    ha,hm,?_,fun u hu => hd u (Ico_subset_Icc_self hu) (hr u (Ico_subset_Icc_self hu)),
    h.turn_zero hs.pos,?_,fun z hz => ht hs z (Ico_subset_Icc_self hz),
    he.side M hs,h.join hs.pos,?_,fun z hz => he.restoring M hs z (Ico_subset_Icc_self hz),
    h.finish hs.pos⟩⟩
  · intro u hu
    obtain ⟨_,_,_,_,_,hd',_⟩ := hd u hu (hr u hu)
    exact hd'.continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨_,_,_,hd',_⟩ := ht hs z hz
    exact hd'.continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨_,_,hd',_⟩ := he.restoring M hs z hz
    exact hd'.continuousAt.continuousWithinAt

theorem paths_of_estimates (hc : TimeLaw)
    (he : ∀ (m : ℕ), m ≤ 10 → ∀ (p : Fin m → ℝ) (v : Fin m → Tag) (t s l η : ℝ),
      Data p v t s l η → EstimatesOn p v t s l η) : PathTest := by
  intro m hm p v t s l η h ε hε
  exact h.to_paths hc (he m hm p v t s l η h) hε

#print axioms Data.to_paths
#print axioms paths_of_estimates

end TriEntropy
end
end Landau.Sharp
