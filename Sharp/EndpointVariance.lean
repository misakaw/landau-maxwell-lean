module
public import Sharp.PinSummary
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Landau.Sharp
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}

omit [Fintype ι] [IsProbabilityMeasure P] in
theorem realEnd_hasLaw (i : ι) (hB : IsBrownianReal (B i) P) :
    HasLaw (realEnd (B i)) (gaussianReal 0 2) P := by
  have h := hB.toIsPreBrownianReal.hasLaw_eval (1 : ℝ≥0)
  have hc : HasLaw (fun x : ℝ => Real.sqrt 2 * x) (gaussianReal 0 2) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · norm_num
    · rw [← NNReal.coe_inj]
      norm_num [Real.sq_sqrt]
  change HasLaw (fun ω => Real.sqrt 2 * B i 1 ω) (gaussianReal 0 2) P
  exact hc.fun_comp h

omit [IsProbabilityMeasure P] in
theorem realEnd_map_eq_pi
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) :
    P.map (fun ω i => realEnd (B i) ω) = Measure.pi (fun _ : ι => gaussianReal 0 2) := by
  have hI' : iIndepFun (fun i ω => realEnd (B i) ω) P :=
    hI.comp (fun _ x => Real.sqrt 2 * x 1) (fun _ => by fun_prop)
  have hm : ∀ i, AEMeasurable (fun ω => realEnd (B i) ω) P := by
    intro i
    exact (hB i).toIsPreBrownianReal.isGaussianProcess.aemeasurable 1 |>.const_mul _
  calc
    P.map (fun ω i => realEnd (B i) ω) = Measure.pi (fun i => P.map (fun ω => realEnd (B i) ω)) :=
      hI'.map_fun_eq_pi_map hm
    _ = Measure.pi (fun _ : ι => gaussianReal 0 2) := by
      congr 1
      funext i
      exact (realEnd_hasLaw i (hB i)).map_eq

theorem volume_absolutelyContinuous_pi_gaussian_fin (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) ≪ Measure.pi (fun _ : Fin n => gaussianReal 0 2) := by
  induction n with
  | zero =>
      rw [Measure.volume_pi_eq_dirac, Measure.pi_of_empty]
  | succ n ih =>
      let α : Fin (n + 1) → Type := fun _ => ℝ
      let μ : (i : Fin (n + 1)) → Measure (α i) := fun _ => gaussianReal 0 2
      let e := MeasurableEquiv.piFinSuccAbove α (0 : Fin (n + 1))
      have hv : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
        volume_preserving_piFinSuccAbove α 0
      have hg : MeasurePreserving e (Measure.pi μ)
          ((gaussianReal 0 2).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 2))) :=
        measurePreserving_piFinSuccAbove μ 0
      have hprod : (volume : Measure (Fin (n + 1) → ℝ)) ≪
          Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 2) := by
        rw [← hv.symm.map_eq, ← hg.symm.map_eq]
        exact e.symm.measurableEmbedding.absolutelyContinuous_map
          ((gaussianReal_absolutelyContinuous' 0 (by norm_num)).prod ih)
      exact hprod

theorem volume_absolutelyContinuous_pi_gaussian
    (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)) ≪ Measure.pi (fun _ : ι => gaussianReal 0 2) := by
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f
  have hv : MeasurePreserving e (volume : Measure (Fin (Fintype.card ι) → ℝ))
      (volume : Measure (ι → ℝ)) :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) f
  have hg : MeasurePreserving e
      (Measure.pi (fun _ : Fin (Fintype.card ι) => gaussianReal 0 2))
      (Measure.pi (fun _ : ι => gaussianReal 0 2)) :=
    measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 2) f
  have h := e.measurableEmbedding.absolutelyContinuous_map
    (volume_absolutelyContinuous_pi_gaussian_fin (Fintype.card ι))
  rw [hv.map_eq, hg.map_eq] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem volume_absolutelyContinuous_realEnd_map
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) :
    (volume : Measure (ι → ℝ)) ≪ P.map (fun ω i => realEnd (B i) ω) := by
  rw [realEnd_map_eq_pi hB hI]
  exact volume_absolutelyContinuous_pi_gaussian ι

end
end Landau.Sharp
