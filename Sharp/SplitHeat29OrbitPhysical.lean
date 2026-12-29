module
public import Sharp.SplitHeat29OrbitPool
public import Sharp.SplitHeat29OrbitEnd
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

open Landau.Velocity.Walk

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

theorem physical {X : Delta.Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    (h₀ : G.toGauge.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioo 0 t, ∃ r, HasDerivAt C r s ∧
      due G (X.scheme B.start k p t) B.start k s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    Terminal G (X.scheme B.start k p t) B k t C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := X.ready hX hd hs hp hl
  refine ⟨hd,hs,hr,ht,hX.positive _ ⟨ht,le_rfl⟩,rfl,
    hy.valid.weights _ ⟨ht.le,le_rfl⟩,?_⟩
  exact fun f hf => polynomial h hy hs hr rfl (X.trace hd hs hr hk hp t)
    (account hy.valid hv he hr hm h₀ hC hD) ht.le f hf

#print axioms physical

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
