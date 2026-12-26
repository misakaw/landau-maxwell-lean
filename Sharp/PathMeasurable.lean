module
public import Sharp.BrownianSpectrum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem pathSignal_meas (hB : ∀ i, IsBrownianReal (B i) P) (c : ℝ≥0) (z : Space q) :
    AEMeasurable (pathSignal B c z) (P.prod (gaussianReal 0 1)) := by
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
  have hmx : AEMeasurable (fun p : Ω × ℝ => X p.1) (P.prod G) := hx.comp_fst
  exact (hf.comp_aemeasurable (hmx.prodMk hv)).congr (hr.trans (pathSignal_ae hB c z).symm)

omit [IsProbabilityMeasure P] in
theorem rawEndpoint_meas (hB : ∀ i, IsBrownianReal (B i) P) :
    AEMeasurable (rawEndpoint B) (P.prod (gaussianReal 0 1)) := by
  have hx : AEMeasurable (fun ω i => realEnd (B i) ω) P :=
    .of_eval (fun i => realEnd_meas (hB i))
  exact hx.comp_fst

omit [IsProbabilityMeasure P] in
theorem rawEndpoint_map
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) :
    (P.prod (gaussianReal 0 1)).map (rawEndpoint B) =
      Measure.pi (fun _ : Fin q => gaussianReal 0 2) := by
  have hx : AEMeasurable (fun ω i => realEnd (B i) ω) P :=
    .of_eval (fun i => realEnd_meas (hB i))
  exact (map_left_noise hx (gaussianReal 0 1)).trans (realEnd_map_eq_pi hB hi)

end
end Landau.Sharp
