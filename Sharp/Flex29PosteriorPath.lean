module
public import Sharp.Flex29GaussianPath
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

/-- A finite-mixture posterior score commutes with a parameter derivative
when the component log-density score and component spatial score are
compatible.  The identity is derived from the Bayes quotient and the
already-verified spatial posterior gradient formula. -/
theorem observedNegativeScore3_hasDerivAt_of_compatibility
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ)
    (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ)
    (s : ℝ) (X : Space d) (j : Fin d)
    (hreg : Regular w (R s) (S s) (T s))
    (hden : AngleMix.density w (R s) X ≠ 0)
    (hTimeR : ∀ i, HasDerivAt (fun q => R q i X)
      (R s i X * T s i X) s)
    (hTimeS : ∀ i, HasDerivAt (fun q => S q i X j)
      (-(D j (T s i) X)) s) :
    HasDerivAt (fun q => observedNegativeScoreD w (R q) (S q) X j)
      (D j (AngleMix.posterior w (R s) (T s)) X) s := by
  let fTime : ℝ → Fin n → Space d → ℝ := fun q i Z => S q i Z j
  let fTimeDot : Fin n → Space d → ℝ := fun i Z => -(D j (T s i) Z)
  let t : Fin n → Space d → ℝ := fun i Z => T s i Z
  have hPostTime := AngleMix.posterior_hasDerivAt_of_component w R fTime
    fTimeDot t s X hden hTimeR hTimeS
  have hNegTime : HasDerivAt
      (fun q => observedNegativeScoreD w (R q) (S q) X j)
      (-(AngleMix.posterior w (R s) fTimeDot X +
          AngleMix.posterior w (R s) (fun i Z => T s i Z * S s i Z j) X -
          AngleMix.posterior w (R s) (T s) X *
            AngleMix.posterior w (R s) (fun i Z => S s i Z j) X)) s := by
    change HasDerivAt
      (fun q => -AngleMix.posterior w (R q) (fun i Z => S q i Z j) X) _ s
    exact hPostTime.neg
  have hspatial := Bayes.post_gradient hreg.pos hreg.smooth
    hreg.speedSmooth hreg.gradient j X
  have hneg (f : Fin n → Space d → ℝ) :
      AngleMix.posterior w (R s) (fun i Z => -f i Z) X =
        -AngleMix.posterior w (R s) f X := by
    unfold AngleMix.posterior
    rw [AngleMix.numerator_neg]
    ring
  have hcomm : AngleMix.posterior w (R s)
      (fun i Z => T s i Z * S s i Z j) X =
      AngleMix.posterior w (R s) (fun i Z => S s i Z j * T s i Z) X := by
    unfold AngleMix.posterior
    rw [AngleMix.numerator_mul_comm]
  have hnegST : AngleMix.posterior w (R s)
      (fun i Z => -S s i Z j * T s i Z) X =
      -AngleMix.posterior w (R s) (fun i Z => S s i Z j * T s i Z) X := by
    have hfun : (fun i Z => -S s i Z j * T s i Z) =
        (fun i Z => -(S s i Z j * T s i Z)) := by
      funext i Z
      ring
    rw [hfun, hneg]
  have hvalue :
      -(AngleMix.posterior w (R s) fTimeDot X +
          AngleMix.posterior w (R s) (fun i Z => T s i Z * S s i Z j) X -
          AngleMix.posterior w (R s) (T s) X *
            AngleMix.posterior w (R s) (fun i Z => S s i Z j) X) =
        D j (AngleMix.posterior w (R s) (T s)) X := by
    rw [hspatial]
    dsimp [fTimeDot]
    rw [hneg (fun i Z => D j (T s i) Z), hcomm,
      hneg (fun i Z => S s i Z j), hnegST]
    ring
  exact hNegTime.congr_deriv hvalue

end Flex
end
end Landau.Sharp
