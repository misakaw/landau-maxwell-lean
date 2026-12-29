module
public import Sharp.Lift29HotSmooth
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

open Turn.Center
variable [NeZero d] {G : Profile} {A : Scheme d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}
    {R : ι → Path d} {w : ι → Scalar d}

theorem physical [Nonempty ι] {X : Delta.Clock} (hX : X.Valid t)
    (hd : 2 ≤ d) (hr : Rich B.start)
    (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    {p : Space d} (hp : ∀ i, 0 < p i) (hl : Level k p)
    (h : G.Valid (X.scheme B.start k p t) t)
    (hκ : G.κ = 0) {δ : ℝ} (hm : MinDiffusion B.start δ)
    {l P : ℝ → ℝ}
    (hl' : Prices (X.scheme B.start k p t) k t l)
    (hw : ∀ i, (R i).Valid (X.scheme B.start k p t) (tagFlow B i) k t l)
    (hrep : ∀ i, Represented ((R i).W t) (tagFlow B i t))
    (hmean : ∀ i, (R i).W t (fun _ => 1) = 0)
    (hP : ∀ s ∈ Ioc 0 t, ∀ i, evolve p t s i ≤ P s)
    (h₀ : G.toGauge.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      Cooling.cost G (X.scheme B.start k p t) B.start k (l s) (P s) s
        (chordInfo B.start δ ((d:ℝ)/order d) s) ≤ r) :
    Finish G (X.scheme B.start k p t) B k t C R := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hy := X.ready hX hd hs hp hl
  refine ⟨hd,hs,hr,ht,hX.positive _ ⟨ht,le_rfl⟩,rfl,
    hy.valid.weights _ ⟨ht.le,le_rfl⟩,hrep,hmean,?_⟩
  exact fun f hf => polynomial h hκ hy hs hr rfl (X.trace hd hs hr hk hp t) hk hl' hw hP
    (Cooling.account hy.valid hv he hr hl'.cold hm h₀ hC hD) ht.le f hf

#print axioms physical

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
