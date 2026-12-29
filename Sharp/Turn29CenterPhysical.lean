module
public import Sharp.Turn29CenterTransfer
public import Sharp.Turn29FrameVectorPoint
public import Sharp.Turn29FrameSum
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


omit [NeZero d] in
theorem factors (hd : 2 ≤ d) : Factors d :=
  ⟨fun _ _ => Frame.test_sq hd, Frame.factor_sum hd⟩
theorem physical {X : Delta.Clock} (hX : X.Valid t)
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
  exact of_factors (factors hd) hX hd hr hv he ht hk hp hl h hm hl' hP h₀ hC hD
#print axioms factors
#print axioms physical

end Center
end Turn
end Dual
end
end Landau.Sharp
