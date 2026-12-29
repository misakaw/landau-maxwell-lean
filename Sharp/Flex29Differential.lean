module
public import Sharp.Flex29AllTerms
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}
open AngleMix
variable {n : ℕ}

def scorePointwiseD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (t : ℝ) (X : Space d) : ℝ :=
  firstTermD w (R t) (V t) (S t) X

def scoreDerivativePointwiseD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (gradT : ℝ → Space d → Space d)
    (t : ℝ) (X : Space d) : ℝ :=
  AngleMix.numerator w (R t)
      (fun i Y => dotD (Vdot t i) (observedNegativeScoreD w (R t) (S t) Y)) X
    + AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dotD (V t i) (observedNegativeScoreD w (R t) (S t) Y)) X
    + AngleMix.numerator w (R t)
      (fun i Y => dotD (V t i) (gradT t Y)) X

def scoreRepresentationD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d) : ℝ → ℝ :=
  fun t => ∫ X, scorePointwiseD w R V S t X ∂volume

def differentiatedScoreD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (gradT : ℝ → Space d → Space d) (t : ℝ) : ℝ :=
  (∫ X, AngleMix.numerator w (R t)
      (fun i Y => dotD (Vdot t i) (observedNegativeScoreD w (R t) (S t) Y)) X ∂volume)
    + (∫ X, AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dotD (V t i) (observedNegativeScoreD w (R t) (S t) Y)) X ∂volume)
    + (∫ X, AngleMix.numerator w (R t)
      (fun i Y => dotD (V t i) (gradT t Y)) X ∂volume)

def mixedScoreValueD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (t : ℝ) : ℝ :=
  (∫ X, firstTermD w (R t) (Vdot t) (S t) X ∂volume)
    + (∫ X, secondTermD w (R t) (V t) (S t) (T t) X ∂volume)
    + (∫ X, thirdTermD w (R t) (V t) (S t) (T t) X ∂volume)

theorem scoreRepresentation_hasDeriv_of_dominatedD
    (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (gradT : ℝ → Space d → Space d)
    (t ε : ℝ) (bound : Space d → ℝ) (hε : 0 < ε)
    (hMeas : ∀ᶠ q in 𝓝 t,
      AEStronglyMeasurable (fun X => scorePointwiseD w R V S q X) volume)
    (hFInt : Integrable (fun X => scorePointwiseD w R V S t X) volume)
    (hFDerivMeas : AEStronglyMeasurable
      (fun X => scoreDerivativePointwiseD w R V Vdot S T gradT t X) volume)
    (hBound : ∀ᵐ X ∂volume, ∀ q ∈ Metric.ball t ε,
      |scoreDerivativePointwiseD w R V Vdot S T gradT q X| ≤ bound X)
    (hBoundInt : Integrable bound volume)
    (hPointwise : ∀ᵐ X ∂volume, ∀ q ∈ Metric.ball t ε,
      HasDerivAt (fun q => scorePointwiseD w R V S q X)
        (scoreDerivativePointwiseD w R V Vdot S T gradT q X) q)
    (hIntA : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => dotD (Vdot t i) (observedNegativeScoreD w (R t) (S t) Y)) X) volume)
    (hIntB : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => T t i Y * dotD (V t i) (observedNegativeScoreD w (R t) (S t) Y)) X) volume)
    (hIntC : Integrable (fun X => AngleMix.numerator w (R t)
      (fun i Y => dotD (V t i) (gradT t Y)) X) volume) :
    HasDerivAt (scoreRepresentationD w R V S)
      (differentiatedScoreD w R V Vdot S T gradT t) t := by
  have hRaw := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t ε) (x₀ := t) (Metric.ball_mem_nhds t hε)
    hMeas hFInt hFDerivMeas hBound hBoundInt hPointwise
  let A : Space d → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => dotD (Vdot t i) (observedNegativeScoreD w (R t) (S t) Y)) X
  let B : Space d → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => T t i Y * dotD (V t i) (observedNegativeScoreD w (R t) (S t) Y)) X
  let C : Space d → ℝ := fun X => AngleMix.numerator w (R t)
    (fun i Y => dotD (V t i) (gradT t Y)) X
  have hIA : Integrable A volume := by simpa [A] using hIntA
  have hIB : Integrable B volume := by simpa [B] using hIntB
  have hIC : Integrable C volume := by simpa [C] using hIntC
  have hSplit :
      (∫ X, scoreDerivativePointwiseD w R V Vdot S T gradT t X ∂volume) =
        differentiatedScoreD w R V Vdot S T gradT t := by
    change (∫ X, A X + B X + C X ∂volume) =
      (∫ X, A X ∂volume) + (∫ X, B X ∂volume) + (∫ X, C X ∂volume)
    calc
      (∫ X, A X + B X + C X ∂volume) =
          (∫ X, A X + B X ∂volume) + (∫ X, C X ∂volume) :=
            integral_add (hIA.add hIB) hIC
      _ = (∫ X, A X ∂volume) + (∫ X, B X ∂volume) + (∫ X, C X ∂volume) := by
            rw [integral_add hIA hIB]
  have hRaw' : HasDerivAt (fun q => ∫ X, scorePointwiseD w R V S q X ∂volume)
      (differentiatedScoreD w R V Vdot S T gradT t) t := hRaw.2.congr_deriv hSplit
  exact hRaw'.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)

theorem mixedScore_hasDerivD
    (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (gradT : ℝ → Space d → Space d)
    (H : ℝ → ℝ) (t : ℝ)
    (hRep : H =ᶠ[𝓝 t] scoreRepresentationD w R V S)
    (hden : ∀ X, AngleMix.density w (R t) X ≠ 0)
    (hDifferentiate : HasDerivAt (scoreRepresentationD w R V S)
      (differentiatedScoreD w R V Vdot S T gradT t) t)
    (hConditionalIBP :
      (∫ X, AngleMix.numerator w (R t)
        (fun i Y => dotD (V t i) (gradT t Y)) X ∂volume) =
      ∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => velocityScoreD (V t) (S t) i Y)
        (fun i Y => T t i Y) X ∂volume) :
    HasDerivAt H (mixedScoreValueD w R V Vdot S T t) t := by
  have hComm :
      (∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => velocityScoreD (V t) (S t) i Y)
        (fun i Y => T t i Y) X ∂volume) =
      ∫ X, AngleMix.jointPosteriorProduct w (R t)
        (fun i Y => T t i Y)
        (fun i Y => velocityScoreD (V t) (S t) i Y) X ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with X
    exact AngleMix.jointPosteriorProduct_comm w (R t)
      (fun i Y => velocityScoreD (V t) (S t) i Y)
      (fun i Y => T t i Y) X (hden X)
  have hValue : differentiatedScoreD w R V Vdot S T gradT t =
      mixedScoreValueD w R V Vdot S T t := by
    dsimp [differentiatedScoreD, mixedScoreValueD, firstTermD, secondTermD, thirdTermD]
    rw [hConditionalIBP,hComm]
  exact (hDifferentiate.congr_deriv hValue).congr_of_eventuallyEq hRep

namespace Bayes
variable {w : Fin n → ℝ} {R : ℝ → Fin n → Space d → ℝ}
  {V Vdot : ℝ → Fin n → Space d} {S : ℝ → Fin n → Space d → Space d}
  {T : ℝ → Fin n → Space d → ℝ} {t : ℝ}

def DominatedAtD (w : Fin n → ℝ) (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d) (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ) (gradT : ℝ → Space d → Space d) (t : ℝ) : Prop :=
  ∃ bound : Space d → ℝ, Integrable bound volume ∧
    ∀ᶠ q in 𝓝 t, ∀ X,
      |scoreDerivativePointwiseD w R V Vdot S T gradT q X| ≤ bound X

theorem differentiateD
    (hr : ∀ᶠ q in 𝓝 t, Regular w (R q) (S q) (T q))
    (hp : ∀ᶠ q in 𝓝 t, ∀ X, HasDerivAt (fun u => scorePointwiseD w R V S u X)
      (scoreDerivativePointwiseD w R V Vdot S T
        (fun u Y => Flex.gradD (AngleMix.posterior w (R u) (T u)) Y) q X) q)
    (hb : DominatedAtD w R V Vdot S T
      (fun u Y => Flex.gradD (AngleMix.posterior w (R u) (T u)) Y) t) :
    HasDerivAt (scoreRepresentationD w R V S)
      (mixedScoreValueD w R V Vdot S T t) t := by
  obtain ⟨bound,hbound,hnear⟩ := hb
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hp.and hnear)
  have hreg := hr.self_of_nhds
  have hterms := Regular.termsD hreg (V t) (Vdot t)
  have hparts := Regular.partsD hreg (V t)
  have hden (X : Space d) : AngleMix.density w (R t) X ≠ 0 := (hreg.pos X).pos.ne'
  apply mixedScore_hasDerivD w R V Vdot S T
    (fun u Y => Flex.gradD (AngleMix.posterior w (R u) (T u)) Y)
    (scoreRepresentationD w R V S) t EventuallyEq.rfl hden
  · apply scoreRepresentation_hasDeriv_of_dominatedD w R V Vdot S T
      (fun u Y => Flex.gradD (AngleMix.posterior w (R u) (T u)) Y) t ε bound hε
    · exact hr.mono fun q hq =>
        (Regular.point_integrableD hq (V q)).aestronglyMeasurable
    · exact Regular.point_integrableD hreg (V t)
    · exact (Regular.deriv_integrableD hreg (V t) (Vdot t)).aestronglyMeasurable
    · exact ae_of_all _ fun X _ hq => (hball hq).2 X
    · exact hbound
    · exact ae_of_all _ fun X _ hq => (hball hq).1 X
    · exact hterms.1
    · exact hterms.2.1
    · exact hparts.1
  · exact hparts.2

end Bayes
end Flex
end
end Landau.Sharp
