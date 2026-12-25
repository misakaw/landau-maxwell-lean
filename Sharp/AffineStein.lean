module
public import Landau.GaussianBackward
public import Landau.Flux

@[expose] public section

/-! Coordinate Gaussian integration by parts for compactly supported smooth tests.

This is the base Stein identity used when a Gaussian noise variable is pushed
through an affine map.  The proof derives integration by parts from `vanish_D`
and the explicit derivative of the Gaussian density; no integration-by-parts
identity is included as a hypothesis.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

/-- Standard coordinate Stein identity, in density form. -/
theorem standard_gauss_stein (i : Fin d) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, gauss (d := d) 1 z * (z i * φ z)) =
      ∫ z, gauss (d := d) 1 z * D i φ z := by
  let F : Space d → ℝ := fun z => gauss 1 z * φ z
  have hF : ContDiff ℝ ∞ F := (smooth_gauss 1).mul hφ
  have hFc : HasCompactSupport F := hc.mul_left (f := gauss 1)
  have hFi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hDi : Integrable (D i F) := (smooth_D i hF).continuous.integrable_of_hasCompactSupport
    (hFc.fderiv_apply ℝ (e i))
  have hzero : (∫ z, D i F z) = 0 := (vanish_D i hF hFi).integral_zero hDi
  have hderiv : (∫ z, D i F z) =
      ∫ z, -(gauss 1 z * (z i * φ z)) + gauss 1 z * D i φ z := by
    apply integral_congr_ae
    filter_upwards [] with z
    change D i (fun z => gauss 1 z * φ z) z = _
    rw [D_mul i z (smooth_gauss 1) hφ, D_gauss]
    ring
  have htestL : ContDiff ℝ ∞ (fun z => gauss 1 z * (z i * φ z)) :=
    (smooth_gauss 1).mul ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).mul hφ)
  have hsupportL : HasCompactSupport (fun z => gauss 1 z * (z i * φ z)) := by
    convert hc.mul_left (f := fun z => gauss 1 z * z i) using 1
    funext z
    simp [mul_assoc]
  have hleft : Integrable (fun z => gauss 1 z * (z i * φ z)) :=
    htestL.continuous.integrable_of_hasCompactSupport hsupportL
  have hsupportR : HasCompactSupport (fun z => gauss 1 z * D i φ z) := by
    convert (hc.fderiv_apply ℝ (e i)).mul_left (f := gauss 1) using 1
    funext z
    rfl
  have hright : Integrable (fun z => gauss 1 z * D i φ z) :=
    ((smooth_gauss 1).mul (smooth_D i hφ)).continuous.integrable_of_hasCompactSupport
      hsupportR
  rw [hderiv] at hzero
  have hsplit : (∫ z, -(gauss 1 z * (z i * φ z)) +
      gauss 1 z * D i φ z) =
      -(∫ z, gauss 1 z * (z i * φ z)) +
        ∫ z, gauss 1 z * D i φ z := by
    calc
      _ = (∫ z, (fun z => -(gauss 1 z * (z i * φ z))) z) +
          ∫ z, gauss 1 z * D i φ z := integral_add hleft.neg hright
      _ = _ := by rw [integral_neg]
  rw [hsplit] at hzero
  linarith

/-- The same identity as an expectation under the standard Gaussian measure. -/
theorem standard_gauss_stein_expectation (i : Fin d) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, φ z * z i * gauss (d := d) 1 z) =
      ∫ z, D i φ z * gauss (d := d) 1 z := by
  calc
    (∫ z, φ z * z i * gauss 1 z) = ∫ z, gauss 1 z * (z i * φ z) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      ring
    _ = ∫ z, gauss 1 z * D i φ z := standard_gauss_stein i φ hφ hc
    _ = ∫ z, D i φ z * gauss 1 z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      ring

/-- Noncompact coordinate Stein identity under the three explicit integrability
conditions needed to pass from the cutoff divergence theorem to an integral. -/
theorem standard_gauss_stein_integrable (i : Fin d) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hprod : Integrable (fun z => gauss (d := d) 1 z * φ z))
    (hscore : Integrable (fun z => gauss (d := d) 1 z * (z i * φ z)))
    (hderiv : Integrable (fun z => gauss (d := d) 1 z * D i φ z)) :
    (∫ z, gauss (d := d) 1 z * (z i * φ z)) =
      ∫ z, gauss (d := d) 1 z * D i φ z := by
  let F : Space d → ℝ := fun z => gauss 1 z * φ z
  have hF : ContDiff ℝ ∞ F := (smooth_gauss 1).mul hφ
  have hsum : Integrable (fun z =>
      (-(gauss 1 z * (z i * φ z))) + gauss 1 z * D i φ z) := hscore.neg.add hderiv
  have hD : Integrable (D i F) := hsum.congr (ae_of_all _ fun z => by
    change (-(gauss 1 z * (z i * φ z))) + gauss 1 z * D i φ z =
      D i (fun z => gauss 1 z * φ z) z
    rw [D_mul i z (smooth_gauss 1) hφ, D_gauss]
    ring)
  have hzero : (∫ z, D i F z) = 0 := (vanish_D i hF hprod).integral_zero hD
  have hsplit : (∫ z, D i F z) =
      -(∫ z, gauss 1 z * (z i * φ z)) + ∫ z, gauss 1 z * D i φ z := by
    calc
      _ = ∫ z, -(gauss 1 z * (z i * φ z)) + gauss 1 z * D i φ z := by
        apply integral_congr_ae
        filter_upwards [] with z
        change D i (fun z => gauss 1 z * φ z) z = _
        rw [D_mul i z (smooth_gauss 1) hφ, D_gauss]
        ring
      _ = _ := by
        calc
          _ = ∫ z, ((fun z => -(gauss 1 z * (z i * φ z))) z +
              (fun z => gauss 1 z * D i φ z) z) := rfl
          _ = (∫ z, (fun z => -(gauss 1 z * (z i * φ z))) z) +
              ∫ z, (fun z => gauss 1 z * D i φ z) z := integral_add hscore.neg hderiv
          _ = _ := by rw [integral_neg]
  rw [hsplit] at hzero
  linarith

/-- Stein identity in an arbitrary fixed direction. -/
theorem standard_gauss_stein_direction (v : Space d) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hprod : Integrable (fun z => gauss (d := d) 1 z * φ z))
    (hscore : ∀ j, Integrable (fun z => gauss (d := d) 1 z * (z j * φ z)))
    (hderiv : ∀ j, Integrable (fun z => gauss (d := d) 1 z * D j φ z)) :
    (∫ z, gauss (d := d) 1 z * ((∑ j, v j * z j) * φ z)) =
      ∫ z, gauss (d := d) 1 z * (∑ j, v j * D j φ z) := by
  have hleft (j : Fin d) : Integrable (fun z =>
      v j * (gauss 1 z * (z j * φ z))) := (hscore j).const_mul (v j)
  have hright (j : Fin d) : Integrable (fun z =>
      v j * (gauss 1 z * D j φ z)) := (hderiv j).const_mul (v j)
  calc
    _ = ∫ z, ∑ j, v j * (gauss 1 z * (z j * φ z)) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change gauss 1 z * ((∑ j, v j * z j) * φ z) = _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j, ∫ z, v j * (gauss 1 z * (z j * φ z)) :=
      integral_finsetSum _ (fun j hj => hleft j)
    _ = ∑ j, ∫ z, v j * (gauss 1 z * D j φ z) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, standard_gauss_stein_integrable j φ hφ hprod
        (hscore j) (hderiv j), integral_const_mul]
    _ = ∫ z, ∑ j, v j * (gauss 1 z * D j φ z) :=
      (integral_finsetSum _ (fun j hj => hright j)).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (∑ j, v j * (gauss 1 z * D j φ z)) =
        gauss 1 z * (∑ j, v j * D j φ z)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

#print axioms standard_gauss_stein
#print axioms standard_gauss_stein_expectation
#print axioms standard_gauss_stein_integrable
#print axioms standard_gauss_stein_direction

end
end Landau.Velocity
