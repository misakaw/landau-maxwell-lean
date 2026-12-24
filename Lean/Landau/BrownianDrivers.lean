module

public import Landau.CommonFiltration
public import Landau.BrownianProjection

@[expose] public section

/-! The standard real Brownian motions of the physical equation are
the projections along the unit coordinate directions. The same holds
for every normalized linear combination. Independence from the past is
preserved when the space is enlarged by the independent initial state. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}

open scoped NNReal

section
variable {Ω Z X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {μ : Measure Z}

theorem map_first [IsProbabilityMeasure μ] {f : Ω → X} (hf : Measurable f) :
    (P.prod μ).map (fun p => f p.1) = P.map f := by
  change (P.prod μ).map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst,measurePreserving_fst.map_eq]

theorem map_with_start [IsProbabilityMeasure μ] {f : Ω → X} (hf : Measurable f) :
    (P.prod μ).map (fun p => (f p.1,p.2)) = (P.map f).prod μ := by
  simpa only [Measure.map_id] using! (Measure.map_prod_map P μ hf measurable_id).symm

theorem independent_with_start [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {f : Ω → X} {g : Ω → Y} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g P) :
    IndepFun (fun p => f p.1) (fun p => (g p.1,p.2)) (P.prod μ) := by
  have hv := hf.prodMk hg
  have hm : Measurable (fun p : Ω × Z => ((f p.1,g p.1),p.2)) :=
    (hv.comp measurable_fst).prodMk measurable_snd
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp measurable_fst).aemeasurable
    ((hg.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
  change (P.prod μ).map (MeasurableEquiv.prodAssoc ∘ fun p => ((f p.1,g p.1),p.2)) =
    ((P.prod μ).map (fun p => f p.1)).prod ((P.prod μ).map (fun p => (g p.1,p.2)))
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable hm,
    map_with_start hv,map_first hf,map_with_start hg,h.map_prod_eq_prod_map_map
      hf.aemeasurable hg.aemeasurable,Measure.prodAssoc_prod]

theorem brownian_first [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) :
    IsBrownianReal (fun t p => B t p.1) (P.prod μ) where
  hasLaw I := (h.hasLaw I).comp measurePreserving_fst.hasLaw
  cont := measurePreserving_fst.quasiMeasurePreserving.ae h.cont

end

def projection {Ω : Type} (B : Axis d → ℝ → Ω → ℝ) (u : Axis d → ℝ)
    (t : ℝ≥0) (w : Ω) := ∑ i, u i * B i t w

theorem projection_unit {Ω : Type} (B : Axis d → ℝ → Ω → ℝ) (a : Axis d) :
    projection B (fun i => if a=i then 1 else 0) = fun t : ℝ≥0 => B a t := by
  funext t w
  simp [projection]

namespace Experiment
variable [NeZero d] (E : Experiment d)

theorem projected_axis (u : Axis d → ℝ) :
    E.projectedNoise (load u) = projection E.brown u := by
  funext t w
  exact load_eval u (fun a => E.noise a t w)

theorem direction_brownian (hc : E.ContinuousPaths) (u : Axis d → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) : IsBrownianReal (projection E.brown u) E.P := by
  rw [← E.projected_axis]
  exact E.projectedNoise_brownian _ ((load_norm u).trans hu) hc

theorem axis_brownian (hc : E.ContinuousPaths) (a : Axis d) :
    IsBrownianReal (fun t : ℝ≥0 => E.brown a t) E.P := by
  rw [← projection_unit]
  exact E.direction_brownian hc _ (by simp)

theorem driver_brownian (hc : E.ContinuousPaths) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (a : Axis d) :
    IsBrownianReal (fun t : ℝ≥0 => E.drivers a t) (E.P.prod μ) :=
  brownian_first (E.axis_brownian hc a)

end Experiment

end
end Landau.Velocity.Walk
