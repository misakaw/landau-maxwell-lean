module
public import Sharp.VectorTransform
public import Sharp.ConditionalChannel
public import Sharp.ProductNoise
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


def rawSignal {Ω : Type*} {q : ℕ} (B : Fin q → ℝ≥0 → Ω → ℝ)
    (c : ℝ≥0) (z : Space q) (p : Ω × ℝ) :=
  Real.sqrt ((c:ℝ) + ∑ i, rawEnergy (B i) (z i) p.1) * p.2

def rawEndpoint {Ω : Type*} {q : ℕ} (B : Fin q → ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) : Space q :=
  fun i => realEnd (B i) p.1

def rawConditional {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin q → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (z w : Space q) : Measure ℝ :=
  condDistrib (rawSignal B c z) (rawEndpoint B) (P.prod (gaussianReal 0 1)) w

def evalSignal {q : ℕ} (c : ℝ≥0) (p : Space q × (Fin q → ℝ × ℝ) × ℝ) :=
  Real.sqrt ((c:ℝ) + ∑ i, evalStats (p.1 i) (p.2.1 i)) * p.2.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem evalSignal_meas (q : ℕ) (c : ℝ≥0) :
    Measurable (evalSignal (q := q) c) := by
  unfold evalSignal evalStats
  fun_prop

omit [IsProbabilityMeasure P] in
theorem all_pin_paths (hB : ∀ i, IsBrownianReal (B i) P) :
    ∀ᵐ p ∂P.prod (gaussianReal 0 1), ∀ i, Continuous (fun t => realPin (B i) t p.1) :=
  Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr (fun i => pin_paths (hB i)))

theorem raw_conditional_eq
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z : Space q) :
    rawConditional P B c z =ᵐ[P.map (fun ω i => realEnd (B i) ω)] bridgeMixture P B c z := by
  let X := fun (ω : Ω) i => realEnd (B i) ω
  let U := fun (ω : Ω) i => bridgeStats (B i) (z i) ω
  let G := gaussianReal 0 1
  have hx : AEMeasurable X P := .of_eval (fun i => realEnd_meas (hB i))
  have hu : AEMeasurable U P := .of_eval (fun i => stats_meas (hB i) (z i))
  have hv : AEMeasurable (fun p => (U p.1,p.2)) (P.prod G) := hu.prodMap aemeasurable_id
  have hf := evalSignal_meas q c
  have hr : (fun p : Ω × ℝ => evalSignal c (X p.1,U p.1,p.2)) =ᵐ[P.prod G]
      rawSignal B c z := by
    filter_upwards [all_pin_paths hB] with p hp
    unfold rawSignal evalSignal X U
    dsimp only
    simp_rw [fun i => eval_bridgeStats (hp i) (z i) (realEnd (B i) p.1),
      pin_at_endpoint]
  have h := cond_channel (show AEMeasurable (fun p => X p.1) (P.prod G) from hx.comp_fst)
    hv (indep_noise hx hu (stats_indep hB hi z).symm G) hf hr
  rw [map_left_noise hx G] at h
  refine h.trans ?_
  filter_upwards with w
  rw [AEMeasurable.map_map_of_aemeasurable
    (show Measurable (fun a => evalSignal c (w,a)) from
      hf.comp measurable_prodMk_left).aemeasurable hv]
  apply Measure.map_congr
  filter_upwards [all_pin_paths hB] with p hp
  unfold Function.comp evalSignal U totalPin
  dsimp only
  simp_rw [fun i => eval_bridgeStats (hp i) (z i) (w i)]

end
end Landau.Sharp
