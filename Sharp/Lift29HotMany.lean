module
public import Sharp.SplitHeat29Boxes
public import Sharp.Poly28Motion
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

/-- A different forcing polynomial may be chosen for every member
of a finite family. The step length in the comparison is common. -/
theorem propagate_many {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℝ → Space d}
    {Q : ι → ℝ → Trial d n} (hQ : ∀ i, ∀ B :
      Module.Basis (Fin (Module.finrank ℝ (Trial d n))) ℝ (Trial d n),
      ContinuousOn (fun t => B.equivFun (Q i t)) (Icc 0 T))
    (hT : 0 ≤ T)
    (hM : ∀ i, ContinuousOn (fun t => M t i) (Icc 0 T))
    (P : ℝ → (ι → Space d → ℝ) → Prop)
    (init : ∀ f, (∀ i, Poly n (f i)) → P 0 f)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∀ F : ι → ℝ → Space d → ℝ, (∀ i, Running M a b (Q i) (F i)) →
        P a (fun i => F i a) → P b (fun i => F i b)) :
    ∀ f, (∀ i, Poly n (f i)) → P T f := by
  choose δ hδ H using fun i => backward_segment (Q i) (hQ i) hM
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  apply segment_induction hT (hδ j) (fun t => ∀ f, (∀ i, Poly n (f i)) → P t f) init
  intro a b ha hab hb hs h f hf
  choose F he hF using fun i => H i a b ha hab hb (hs.trans (hj i (Finset.mem_univ i))) _ (hf i)
  have hu := step _ _ ha hab hb F hF (h _ fun i => (hF i).1 a)
  rwa [show (fun i => F i b) = f from funext he] at hu

#print axioms propagate_many

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
