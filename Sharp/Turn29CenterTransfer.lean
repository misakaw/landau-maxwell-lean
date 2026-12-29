module
public import Sharp.Turn29CenterFee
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

namespace Turn

namespace Center
open Landau.Sharp.Dual.Turn.Frame
variable {d n : ℕ} {x z M p : Space d} {f : Scalar d} {i j k : Fin d}
  {ν : Curve d} {t s a b T r P : ℝ}

open SplitHeat
variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {G : Profile}
    {A : Scheme d} {K : ι → Fin d → Fin d → ℝ → ℝ} {C P' : ℝ → ℝ}

theorem of_factors (hF : Factors d) {X : Delta.Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    {δ : ℝ} (hm : MinDiffusion B.start δ)
    {l P : ℝ → ℝ}
    (hl' : ∀ s ∈ Ioc 0 t, ∀ i, i ≠ k → evolve p t s i = l s)
    (hP : ∀ s ∈ Ioc 0 t, ∀ i, evolve p t s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      cost G (X.scheme B.start k p t) B.start k (l s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    G.Terminal (X.scheme B.start k p t) B k t C := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := X.ready hX hd hs hp hl
  refine ⟨hd,hs,hr,ht,hX.positive _ ⟨ht,le_rfl⟩,rfl,
    hy.valid.weights _ ⟨ht.le,le_rfl⟩,?_⟩
  exact fun f hf => polynomial h hy hs hr rfl (X.trace hd hs hr hk hp t) hk hF hP
    (account hy.valid hv he hr hl' hm h₀ hC hD) ht.le f hf

#print axioms of_factors

end Center
end Turn
end Dual
end
end Landau.Sharp
