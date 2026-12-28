module
public import Sharp.GradDense28DetectProof
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open Filter Topology
open scoped FourierTransform ComplexInnerProductSpace ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace GradDense28DetectFinal

variable {d : ℕ}

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def toEuclideanLinear (d : ℕ) : Space d ≃L[ℝ] Euclidean d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

@[simp] theorem toEuclideanLinear_apply (x : Space d) :
    toEuclideanLinear d x = WithLp.toLp 2 x := rfl

def toEuclideanMeas (d : ℕ) : Space d ≃ᵐ Euclidean d :=
  MeasurableEquiv.toLp 2 (Space d)

@[simp] theorem toEuclideanMeas_apply (x : Space d) :
    toEuclideanMeas d x = WithLp.toLp 2 x := rfl

@[simp] theorem toEuclideanMeas_symm_apply (x : Euclidean d) :
    (toEuclideanMeas d).symm x = WithLp.ofLp x := rfl

theorem toEuclideanLinear_symm_basis (i : Fin d) :
    (toEuclideanLinear d).symm (GradDense28DetectProof.basisVector i) = e i := by
  ext j
  by_cases h : i = j <;>
    simp [toEuclideanLinear, GradDense28DetectProof.basisVector, e, h]

theorem inner_toEuclidean (x : Space d) (ξ : Euclidean d) :
    inner ℝ (toEuclideanLinear d x) ξ = HighLaw28.phase (fun i => ξ i) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [toEuclideanLinear, HighLaw28.phase, dotProduct]

theorem fderiv_comp_test (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Space d) (i : Fin d) :
    fderiv ℝ (fun y : Euclidean d => (f ((toEuclideanLinear d).symm y) : ℂ))
        (toEuclideanLinear d x) (GradDense28DetectProof.basisVector i) =
      (D i f x : ℂ) := by
  let c := toEuclideanLinear d
  have hfd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hreal : HasFDerivAt (fun z : Space d => (f z : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x := by
    convert Complex.ofRealCLM.hasFDerivAt.comp x hfd.hasFDerivAt using 1
    rfl
  have hlin : HasFDerivAt c.symm c.symm.toContinuousLinearMap (c x) :=
    c.symm.hasFDerivAt
  have hcomp := hreal.comp (c x) hlin
  change fderiv ℝ ((fun z : Space d => (f z : ℂ)) ∘ c.symm) (c x)
      (GradDense28DetectProof.basisVector i) = _
  rw [hcomp.fderiv]
  simp [D, c, toEuclideanLinear_symm_basis]

theorem fourierComponent_eq (μ : Measure (Space d)) (H : Space d → Space d)
    (i : Fin d) (ξ : Euclidean d) :
    VectorFourier.fourierIntegral Real.fourierChar (μ.map (toEuclideanMeas d))
      (GradDense28DetectProof.flipInner d)
      (fun y => (H ((toEuclideanMeas d).symm y) i : ℂ)) ξ =
      ∫ x, (H x i : ℂ) *
        Complex.exp (GradDense28DetectProof.phaseArg (fun j => ξ j) x) ∂μ := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  rw [integral_map_equiv (toEuclideanMeas d)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hphase : (↑(-2 * Real.pi *
      GradDense28DetectProof.flipInner d (toEuclideanMeas d x) ξ) : ℂ) * Complex.I =
      GradDense28DetectProof.phaseArg (fun j => ξ j) x := by
    change (↑(-2 * Real.pi * (-inner ℝ (toEuclideanLinear d x) ξ)) : ℂ) * Complex.I = _
    rw [inner_toEuclidean]
    simp [GradDense28DetectProof.phaseArg, GradDense28DetectProof.phaseConstant]
    ring
  rw [hphase]
  simp [smul_eq_mul, mul_comm]

theorem detect_of_probability (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    Dual.Detect μ := by
  intro H hHmeas hWeight hPoly f hf hcompact
  let em := toEuclideanMeas d
  let ec := toEuclideanLinear d
  let μE : Measure (Euclidean d) := μ.map em
  let HE : Euclidean d → Space d := fun y => H (em.symm y)
  let φ : Euclidean d → ℂ := fun y => Complex.ofRealCLM (f (ec.symm y))
  have hH0 : ∀ i : Fin d, Integrable (fun x => (H x i : ℂ)) μ := by
    intro i
    have hAbs : Integrable (fun x => |H x i|) μ := by
      simpa using hWeight i 0
    exact (integrable_norm_iff (hHmeas i)).mp (by simpa [Real.norm_eq_abs] using hAbs) |>.ofReal
  have hHE : ∀ i : Fin d, Integrable (fun y => (HE y i : ℂ)) μE := by
    intro i
    apply (integrable_map_equiv em (fun y => (HE y i : ℂ))).2
    change Integrable (fun x => (H (em.symm (em x)) i : ℂ)) μ
    simpa only [MeasurableEquiv.symm_apply_apply] using hH0 i
  have htermExp : ∀ k : Space d, ∀ i : Fin d,
      Integrable (fun x => (H x i : ℂ) *
        Complex.exp (GradDense28DetectProof.phaseArg k x)) μ := by
    intro k i
    have hphaseCont : Continuous (fun x => GradDense28DetectProof.phaseArg k x) := by
      unfold GradDense28DetectProof.phaseArg GradDense28DetectProof.phaseConstant
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (HighLaw28.phase_smooth k).continuous)
    have hExpMeas : AEStronglyMeasurable
        (fun x => Complex.exp (GradDense28DetectProof.phaseArg k x)) μ := by
      exact (Complex.continuous_exp.comp hphaseCont).aestronglyMeasurable
    have hExpBound : ∀ x, ‖Complex.exp (GradDense28DetectProof.phaseArg k x)‖ ≤ 1 := by
      intro x
      have harg : GradDense28DetectProof.phaseArg k x =
          (((2 * Real.pi * HighLaw28.phase k x : ℝ) : ℂ) * Complex.I) := by
        simp [GradDense28DetectProof.phaseArg, GradDense28DetectProof.phaseConstant]
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    exact (hH0 i).mul_bdd hExpMeas (Filter.Eventually.of_forall hExpBound)
  have hchar : ∀ ξ : Euclidean d,
      ∑ i : Fin d, (ξ i : ℂ) *
        VectorFourier.fourierIntegral Real.fourierChar μE
          (GradDense28DetectProof.flipInner d)
          (fun y => (HE y i : ℂ)) ξ = 0 := by
    intro ξ
    let k : Space d := fun i => ξ i
    have hpair := GradDense28DetectProof.pairing_character_integral_zero
      μ H k hHmeas hWeight hPoly
    have hterms : ∀ i : Fin d, Integrable
        (fun x => (ξ i : ℂ) * ((H x i : ℂ) *
          Complex.exp (GradDense28DetectProof.phaseArg k x))) μ := by
      intro i
      exact (htermExp k i).const_mul (ξ i : ℂ)
    calc
      ∑ i : Fin d, (ξ i : ℂ) *
          VectorFourier.fourierIntegral Real.fourierChar μE
            (GradDense28DetectProof.flipInner d)
            (fun y => (HE y i : ℂ)) ξ =
        ∑ i : Fin d, ∫ x, (ξ i : ℂ) * ((H x i : ℂ) *
          Complex.exp (GradDense28DetectProof.phaseArg k x)) ∂μ := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [fourierComponent_eq μ H i ξ]
            rw [← integral_const_mul]
      _ = ∫ x, ∑ i : Fin d, (ξ i : ℂ) * ((H x i : ℂ) *
          Complex.exp (GradDense28DetectProof.phaseArg k x)) ∂μ := by
            rw [integral_finsetSum Finset.univ (fun i hi => hterms i)]
      _ = ∫ x, (GradDense28.pairing H k x : ℂ) *
          Complex.exp (GradDense28DetectProof.phaseArg k x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [GradDense28.pairing, k]
            push_cast
            calc
              ∑ i : Fin d, (ξ i : ℂ) * ((H x i : ℂ) *
                  Complex.exp (GradDense28DetectProof.phaseArg k x)) =
                ∑ i : Fin d, ((H x i : ℂ) * (ξ i : ℂ)) *
                  Complex.exp (GradDense28DetectProof.phaseArg k x) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
              _ = (∑ i : Fin d, (H x i : ℂ) * (ξ i : ℂ)) *
                  Complex.exp (GradDense28DetectProof.phaseArg k x) := by
                    rw [Finset.sum_mul]
      _ = 0 := hpair
  let φR : Euclidean d → ℝ := fun y => f (ec.symm y)
  have hφ : ContDiff ℝ ∞ φ := by
    dsimp [φ]
    exact Complex.ofRealCLM.contDiff.comp (hf.comp ec.symm.contDiff)
  have hφcompactR : HasCompactSupport φR :=
    hcompact.comp_homeomorph ec.symm.toHomeomorph
  have hφcompact : HasCompactSupport φ := by
    change HasCompactSupport (Complex.ofRealCLM ∘ φR)
    exact hφcompactR.comp_left Complex.ofRealCLM.map_zero
  have hweak := GradDense28DetectProof.weakDivergence_zero_of_fourier_smoothCompact
    μE HE hHE hchar
    φ hφ hφcompact
  rw [integral_map_equiv em] at hweak
  have hderiv : ∀ x : Space d, ∀ i : Fin d,
      fderiv ℝ φ (em x) (GradDense28DetectProof.basisVector i) = (D i f x : ℂ) := by
    intro x i
    simpa [φ, em, ec] using fderiv_comp_test f hf x i
  have hweak' :
      ∫ x, ((∑ i : Fin d, H x i * D i f x : ℝ) : ℂ) ∂μ = 0 := by
    convert hweak using 1
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [HE, MeasurableEquiv.symm_apply_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [hderiv x i]
  have hreal : (∫ x, ∑ i : Fin d, H x i * D i f x ∂μ : ℂ) = 0 := by
    convert hweak' using 1
    apply integral_congr_ae
    filter_upwards [] with x
    push_cast
    rfl
  exact_mod_cast hreal

end GradDense28DetectFinal
end
end Landau.Sharp
