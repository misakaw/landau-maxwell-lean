module
public import Sharp.TriBayes28AllTerms
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes
open AngleMix
variable {n : ℕ}

def scorePointwise3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (t : ℝ) (X : Point3) : ℝ :=
  firstTerm3 w (R t) (V t) (S t) X

def scoreDerivativePointwise3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (gradT : ℝ → Point3 → Point3)
    (t : ℝ) (X : Point3) : ℝ :=
  AngleMix.numerator w (R t)
      (fun i Y => dot3 (Vdot t i) (observedNegativeScore3 w (R t) (S t) Y)) X
    + AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dot3 (V t i) (observedNegativeScore3 w (R t) (S t) Y)) X
    + AngleMix.numerator w (R t)
      (fun i Y => dot3 (V t i) (gradT t Y)) X

def scoreRepresentation3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3) : ℝ → ℝ :=
  fun t => ∫ X, scorePointwise3 w R V S t X ∂volume

def differentiatedScore3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (gradT : ℝ → Point3 → Point3) (t : ℝ) : ℝ :=
  (∫ X, AngleMix.numerator w (R t)
      (fun i Y => dot3 (Vdot t i) (observedNegativeScore3 w (R t) (S t) Y)) X ∂volume)
    + (∫ X, AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dot3 (V t i) (observedNegativeScore3 w (R t) (S t) Y)) X ∂volume)
    + (∫ X, AngleMix.numerator w (R t)
      (fun i Y => dot3 (V t i) (gradT t Y)) X ∂volume)

def mixedScoreValue3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (t : ℝ) : ℝ :=
  (∫ X, firstTerm3 w (R t) (Vdot t) (S t) X ∂volume)
    + (∫ X, secondTerm3 w (R t) (V t) (S t) (T t) X ∂volume)
    + (∫ X, thirdTerm3 w (R t) (V t) (S t) (T t) X ∂volume)

theorem scoreRepresentation_hasDeriv_of_dominated3
    (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (gradT : ℝ → Point3 → Point3)
    (t ε : ℝ) (bound : Point3 → ℝ) (hε : 0 < ε)
    (hMeas : ∀ᶠ q in 𝓝 t,
      AEStronglyMeasurable (fun X => scorePointwise3 w R V S q X) volume)
    (hFInt : Integrable (fun X => scorePointwise3 w R V S t X) volume)
    (hFDerivMeas : AEStronglyMeasurable
      (fun X => scoreDerivativePointwise3 w R V Vdot S T gradT t X) volume)
    (hBound : ∀ᵐ X ∂volume, ∀ q ∈ Metric.ball t ε,
      |scoreDerivativePointwise3 w R V Vdot S T gradT q X| ≤ bound X)
    (hBoundInt : Integrable bound volume)
    (hPointwise : ∀ᵐ X ∂volume, ∀ q ∈ Metric.ball t ε,
      HasDerivAt (fun q => scorePointwise3 w R V S q X)
        (scoreDerivativePointwise3 w R V Vdot S T gradT q X) q)
    (hIntA : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => dot3 (Vdot t i) (observedNegativeScore3 w (R t) (S t) Y)) X) volume)
    (hIntB : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dot3 (V t i) (observedNegativeScore3 w (R t) (S t) Y)) X) volume)
    (hIntC : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => dot3 (V t i) (gradT t Y)) X) volume) :
    HasDerivAt (scoreRepresentation3 w R V S)
      (differentiatedScore3 w R V Vdot S T gradT t) t := by
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t ε) (x₀ := t) (Metric.ball_mem_nhds t hε)
    hMeas hFInt hFDerivMeas hBound hBoundInt hPointwise
  let A : Point3 → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => dot3 (Vdot t i) (observedNegativeScore3 w (R t) (S t) Y)) X
  let B : Point3 → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => T t i Y * dot3 (V t i) (observedNegativeScore3 w (R t) (S t) Y)) X
  let C : Point3 → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => dot3 (V t i) (gradT t Y)) X
  have hIA : Integrable A volume := by simpa [A] using hIntA
  have hIB : Integrable B volume := by simpa [B] using hIntB
  have hIC : Integrable C volume := by simpa [C] using hIntC
  have hSplit :
      (∫ X, scoreDerivativePointwise3 w R V Vdot S T gradT t X ∂volume) =
        differentiatedScore3 w R V Vdot S T gradT t := by
    change (∫ X, A X + B X + C X ∂volume) =
      (∫ X, A X ∂volume) + (∫ X, B X ∂volume) + (∫ X, C X ∂volume)
    calc
      (∫ X, A X + B X + C X ∂volume) =
          (∫ X, A X + B X ∂volume) + (∫ X, C X ∂volume) :=
            integral_add (hIA.add hIB) hIC
      _ = (∫ X, A X ∂volume) + (∫ X, B X ∂volume) + (∫ X, C X ∂volume) := by
            rw [integral_add hIA hIB]
  have hRaw' : HasDerivAt (fun q => ∫ X, scorePointwise3 w R V S q X ∂volume)
      (differentiatedScore3 w R V Vdot S T gradT t) t := hRaw.2.congr_deriv hSplit
  exact hRaw'.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)

theorem mixedScore_hasDeriv3
    (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (gradT : ℝ → Point3 → Point3)
    (H : ℝ → ℝ) (t : ℝ)
    (hRep : H =ᶠ[𝓝 t] scoreRepresentation3 w R V S)
    (hden : ∀ X, AngleMix.density w (R t) X ≠ 0)
    (hDifferentiate : HasDerivAt (scoreRepresentation3 w R V S)
      (differentiatedScore3 w R V Vdot S T gradT t) t)
    (hConditionalIBP :
      (∫ X, AngleMix.numerator w (R t)
        (fun i Y => dot3 (V t i) (gradT t Y)) X ∂volume) =
      ∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => velocityScore3 (V t) (S t) i Y)
        (fun i Y => T t i Y) X ∂volume) :
    HasDerivAt H (mixedScoreValue3 w R V Vdot S T t) t := by
  have hComm :
      (∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => velocityScore3 (V t) (S t) i Y)
        (fun i Y => T t i Y) X ∂volume) =
      ∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => T t i Y)
        (fun i Y => velocityScore3 (V t) (S t) i Y) X ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with X
    exact AngleMix.jointPosteriorProduct_comm w (R t)
      (fun i Y => velocityScore3 (V t) (S t) i Y)
      (fun i Y => T t i Y) X (hden X)
  have hValue : differentiatedScore3 w R V Vdot S T gradT t =
      mixedScoreValue3 w R V Vdot S T t := by
    dsimp [differentiatedScore3, mixedScoreValue3, firstTerm3, secondTerm3, thirdTerm3]
    rw [hConditionalIBP,hComm]
  exact (hDifferentiate.congr_deriv hValue).congr_of_eventuallyEq hRep

namespace Bayes
variable {w : Fin n → ℝ} {R : ℝ → Fin n → Point3 → ℝ}
  {V Vdot : ℝ → Fin n → Point3} {S : ℝ → Fin n → Point3 → Point3}
  {T : ℝ → Fin n → Point3 → ℝ} {t : ℝ}

def DominatedAt3 (w : Fin n → ℝ) (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3) (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ) (gradT : ℝ → Point3 → Point3) (t : ℝ) : Prop :=
  ∃ bound : Point3 → ℝ, Integrable bound volume ∧
    ∀ᶠ q in 𝓝 t, ∀ X,
      |scoreDerivativePointwise3 w R V Vdot S T gradT q X| ≤ bound X

theorem differentiate3
    (hr : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X, HasDerivAt (fun u => scorePointwise3 w R V S u X)
      (scoreDerivativePointwise3 w R V Vdot S T
        (fun u Y => TriBayes.grad3 (AngleMix.posterior w (R u) (T u)) Y) q X) q)
    (hb : DominatedAt3 w R V Vdot S T
      (fun u Y => TriBayes.grad3 (AngleMix.posterior w (R u) (T u)) Y) t) :
    HasDerivAt (scoreRepresentation3 w R V S)
      (mixedScoreValue3 w R V Vdot S T t) t := by
  obtain ⟨bound,hbound,hnear⟩ := hb
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hp.and hnear)
  have hreg := hr.self_of_nhds
  have hterms := Regular.terms3 hreg (V t) (Vdot t)
  have hparts := Regular.parts3 hreg (V t)
  have hden (X : Point3) : AngleMix.density w (R t) X ≠ 0 := (hreg.pos X).pos.ne'
  apply mixedScore_hasDeriv3 w R V Vdot S T
    (fun u Y => TriBayes.grad3 (AngleMix.posterior w (R u) (T u)) Y)
    (scoreRepresentation3 w R V S) t EventuallyEq.rfl hden
  · apply scoreRepresentation_hasDeriv_of_dominated3 w R V Vdot S T
      (fun u Y => TriBayes.grad3 (AngleMix.posterior w (R u) (T u)) Y) t ε bound hε
    · exact hr.mono fun q hq =>
        (Regular.point_integrable3 hq (V q)).aestronglyMeasurable
    · exact Regular.point_integrable3 hreg (V t)
    · exact (Regular.deriv_integrable3 hreg (V t) (Vdot t)).aestronglyMeasurable
    · exact ae_of_all _ fun X _ hq => (hball hq).2 X
    · exact hbound
    · exact ae_of_all _ fun X _ hq => (hball hq).1 X
    · exact hterms.1
    · exact hterms.2.1
    · exact hparts.1
  · exact hparts.2

end Bayes
end TriBayes
end
end Landau.Sharp
