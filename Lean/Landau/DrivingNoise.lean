module

public import Landau.BrownianDrivers

@[expose] public section

/-! Joint noise requirements for the physical and rescaled SDEs.
Independence from the filtration is imposed on the entire vector, not
just on its individual scalar coordinates. Process independence is
on the product σ-algebra of paths indexed by nonnegative real times. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


open scoped NNReal

variable {Ω : Type} [m : MeasurableSpace Ω]

def brownStep (B : Axis d → ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) (a : Axis d) :=
  B a t w - B a s w

structure StandardDrivers (P : Measure Ω) (F : Filtration ℝ m)
    (B : Axis d → ℝ → Ω → ℝ) : Prop where
  adapted : ∀ a, Adapted F (B a)
  paths : ∀ a w, ContinuousOn (fun t => B a t w) (Ici 0)
  zero : ∀ᵐ w ∂P, ∀ a, B a 0 w = 0
  standard : ∀ a, IsBrownianReal (fun t : ℝ≥0 => B a t) P
  directions : ∀ u, ∑ i, u i ^ 2 = 1 → IsBrownianReal (projection B u) P
  independent : iIndepFun (fun a w => fun t : ℝ≥0 => B a t w) P
  increments : ∀ s t, 0 ≤ s → s ≤ t → P.map (brownStep B s t) =
    Measure.pi (fun _ : Axis d => gaussianReal 0 (t-s).toNNReal)
  past : ∀ s t, 0 ≤ s → s ≤ t →
    Indep (MeasurableSpace.comap (brownStep B s t) inferInstance) (F s) P

theorem iIndep_first {ι Z X : Type} [Fintype ι] [MeasurableSpace Z] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {Y : ι → Ω → X} (hm : ∀ i, Measurable (Y i)) (h : iIndepFun Y P) :
    iIndepFun (fun i p => Y i p.1) (P.prod μ) := by
  have hf : Measurable (fun w i => Y i w) := Measurable.of_eval hm
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i (p : Ω × Z) => Y i p.1)
    (fun i => ((hm i).comp measurable_fst).aemeasurable),
    map_first hf,h.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (map_first (hm i)).symm)

namespace Experiment

variable [NeZero d] (E : Experiment d)

theorem enlarge_drivers (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (h : StandardDrivers E.P E.information E.brown) :
    StandardDrivers (E.P.prod μ) E.informationWithStart E.drivers where
  adapted := E.drivers_adapted
  paths i w := h.paths i w.1
  zero := measurePreserving_fst.quasiMeasurePreserving.ae h.zero
  standard i := brownian_first (h.standard i)
  directions u hu := brownian_first (h.directions u hu)
  independent := iIndep_first (fun i =>
    Measurable.of_eval fun t : ℝ≥0 => E.brown_meas i t) h.independent
  increments s t hs hst :=
    (map_first (Measurable.of_eval fun i =>
      (E.brown_meas i t).sub (E.brown_meas i s))).trans (h.increments s t hs hst)
  past s t hs hst :=
    independent_with_start (Measurable.of_eval fun i =>
      (E.brown_meas i t).sub (E.brown_meas i s)) (E.visible_meas s) (h.past s t hs hst)

end Experiment

end
end Landau.Velocity.Walk
