module
public import Sharp.Lift29HotCap
public import Sharp.Lift29HotExtend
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

variable {M' : ℝ → Space d} {W V : ℝ → Form d} {F : ℝ → Scalar d}

/-- Unscaled auxiliary moments. The L² realization is needed only at
the designated terminal time. -/
structure Model (W : ℝ → Form d) (M : ℝ → Space d) (ν : Curve d)
    (k : Fin d) (z : Space d) (T : ℝ) : Prop where
  eqn : Equation W M ν k (fun _ => z) 0 T
  capacity : ∀ t ∈ Ioc 0 T, Capacity (ν t) (W t) (t*varianceRate z)
  terminal : Represented (W T) (ν T)

theorem Equation.realize (h : Equation W M' ν k (fun _ => z) 0 T)
    (hT : 0 < T) (hν : Law M' ν)
    (hc : ∀ t ∈ Ioc 0 T, Capacity (ν t) (W t) (t*varianceRate z)) :
    ∃ V, Model V M' ν k z T := by
  have hl {n : ℕ} {f : Scalar d} (hf : Poly n f) : MemLp f 2 (ν T) :=
    (memLp_two_iff_integrable_sq hf.smooth.continuous.aestronglyMeasurable).mpr
      (hν.integrable (hf.pow 2) T hT.le)
  obtain ⟨E,hE,he⟩ := extend (hc T ⟨hT,le_rfl⟩) hl
  let U := fun t => if t = T then E else W t
  have hu {n : ℕ} {f : Scalar d} (hf : Poly n f) (t : ℝ) : U t f = W t f := by
    by_cases ht : t = T
    · subst t
      simpa only [U,ite_true] using he hf
    simp [U,ht]
  refine ⟨U,⟨?_,?_,?_⟩,?_,?_⟩
  · simp [U,hT.ne,h.start]
  · intro n f hf
    exact (h.cont hf).congr (fun t _ => hu hf t)
  · intro t ht
    obtain ⟨D,hD,hd⟩ := h.evolution t ht
    refine ⟨D,?_,?_⟩
    · intro n f hf
      exact (hD hf).congr_of_eventuallyEq (Eventually.of_forall (hu hf))
    intro n f hf
    rw [hu (hf.backward _),hu hf,hd hf]
  · intro t ht n f hf l h₀
    rw [hu hf]
    exact hc t ht hf l h₀
  · simpa [U] using hE

theorem model (hd : 2 ≤ d) (hν : Law M' ν) (hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t))
    (hT : 0 < T) (hm : ∀ t ∈ Ioc 0 T, ∀ i, 0 ≤ M' t i)
    (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 (T+1))) (k : Fin d) (z : Space d) :
    ∃ W, Model W M' ν k z T := by
  obtain ⟨W,hw⟩ := construct hν hT.le hM k z
  exact hw.realize hT hν fun _ ht => hw.capacity hd hν hp hm
    (fun i => (hM i).mono (Icc_subset_Icc le_rfl (lt_add_one T).le)) (Ioc_subset_Icc_self ht)

#print axioms model

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
