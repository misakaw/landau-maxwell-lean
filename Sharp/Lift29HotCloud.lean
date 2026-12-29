module
public import Sharp.Lift29HotFinal
public import Sharp.Lift29HotPhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


theorem Laws.valid (h : Laws W B k T) (hs : Standard B.start) (hT : 0 < T)
    (ha : A.Valid T) (hp : Prices A k T L)
    (hc : A.c = Orbit.clock.c) (hu : A.u = Orbit.clock.u)
    (hm : A.M = prescribed B.start) (i : ι) :
    (paths A k T B W i).Valid A (tagFlow B i) k T L := by
  have ht := CommonLinear.prescribed_law ha.dim hs (dirac_second (B.z i)) zero_lt_one
  apply tile_valid ha hp hc hu
  · rw [hm]
    exact h i
  · rw [hm]
    exact (rich ha.dim hs).law _
  · exact ht.prob
  · exact fun _ hh j => center_mean ha.dim hs hh.1 i j
  exact mul_pos (ha.weights T ⟨hT.le,le_rfl⟩ k) (Real.exp_pos _)

open Turn.Center

theorem finish [Nonempty ι] (hW : Laws W B k T)
    (hd : 2 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < T)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (Orbit.clock.scheme B.start k p T) T)
    (hκ : G.κ = 0) {δ : ℝ} (hm : MinDiffusion B.start δ)
    {P : ℝ → ℝ}
    (hc : ∀ s ∈ Ioc 0 T, ∀ i, i ≠ k → evolve p T s i = L s)
    (hP : ∀ s ∈ Ioc 0 T, ∀ i, evolve p T s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p T 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 T))
    (hD : ∀ s ∈ Ioc 0 T, ∃ r, HasDerivAt C r s ∧
      Cooling.cost G (Orbit.clock.scheme B.start k p T) B.start k (L s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    Finish G (Orbit.clock.scheme B.start k p T) B k T C
      (paths (Orbit.clock.scheme B.start k p T) k T B W) := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := Orbit.clock.ready (Orbit.clock_valid T) hd hs hp hl
  have hl' := prices hy hc
  have hr := hy.valid.weights T ⟨ht.le,le_rfl⟩ k
  refine physical (Orbit.clock_valid T) hd (rich hd hs) hv he ht hk hp hl h hκ hm hl'
    (hW.valid hs ht hy.valid hl' rfl rfl rfl) ?_ ?_ hP h₀ hC hD
  · intro i
    rw [paths_last hr]
    exact (hW i).terminal
  intro i
  rw [paths_last hr]
  exact (hW i).eqn.centered ⟨ht.le,le_rfl⟩

#print axioms finish

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
