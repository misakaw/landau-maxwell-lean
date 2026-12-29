module
public import Sharp.Veil29RootPath
public import Sharp.AngleMix28PathDerivative
@[expose] public section
namespace Landau.Sharp
open Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

/-- Path derivative of the square-root mixture density times a difference of
posterior scores. The component density and component score paths are the only
inputs; the finite Bayes quotient is differentiated here. -/
theorem finite_root_score_path_hasDerivAt
    {n : ℕ} {X : Type*} (w : Fin n → ℝ)
    (R F : ℝ → Fin n → X → ℝ) (T Fdot : Fin n → X → ℝ)
    (target : ℝ) (s : ℝ) (x : X)
    (hden : 0 < AngleMix.density w (R s) x)
    (hR : ∀ i, HasDerivAt (fun q => R q i x)
      (R s i x * T i x) s)
    (hF : ∀ i, HasDerivAt (fun q => F q i x) (Fdot i x) s) :
    HasDerivAt
      (fun q => Real.sqrt (AngleMix.density w (R q) x) *
        (AngleMix.posterior w (R q) (F q) x - target))
      (((AngleMix.numerator w (R s) T x) /
          (2 * Real.sqrt (AngleMix.density w (R s) x))) *
          (AngleMix.posterior w (R s) (F s) x - target) +
        Real.sqrt (AngleMix.density w (R s) x) *
          (AngleMix.posterior w (R s) Fdot x +
            AngleMix.posterior w (R s) (fun i y => T i y * F s i y) x -
            AngleMix.posterior w (R s) T x *
              AngleMix.posterior w (R s) (F s) x)) s := by
  let d : ℝ → ℝ := fun q => AngleMix.density w (R q) x
  let z : ℝ → ℝ := fun q => AngleMix.posterior w (R q) (F q) x
  have hd : HasDerivAt d (AngleMix.numerator w (R s) T x) s := by
    have hsum : HasDerivAt (fun q => ∑ i, w i * R q i x)
        (∑ i, w i * (R s i x * T i x)) s := by
      apply HasDerivAt.fun_sum
      intro i hi
      exact (hR i).const_mul (w i)
    apply hsum.congr_deriv
    unfold AngleMix.numerator
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hz : HasDerivAt z
      (AngleMix.posterior w (R s) Fdot x +
        AngleMix.posterior w (R s) (fun i y => T i y * F s i y) x -
        AngleMix.posterior w (R s) T x * AngleMix.posterior w (R s) (F s) x) s := by
    exact AngleMix.posterior_hasDerivAt_of_component w R F Fdot T s x
      hden.ne' hR hF
  have hmain := sqrt_density_score_sub_hasDerivAt d z target
    (AngleMix.numerator w (R s) T x) _ s hd hz hden
  simpa only [d, z] using hmain

end Veil29
end
end Landau.Sharp
