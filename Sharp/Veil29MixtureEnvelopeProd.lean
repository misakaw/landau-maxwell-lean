module
public import Sharp.Veil29MixtureEndpointEnvelope
public import Sharp.Veil29ScaledEnvelope
public import Sharp.Flex29Core
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

def scaleMixtureEnvelope {n : ℕ} (weight σ τ : Fin n → ℝ) (c : ℝ)
    (p : Space 1 × ℝ) : ℝ :=
  ∑ i, weight i * gauss (d := 1) (scalePath σ τ p.2 i ^ 2) p.1 *
    ((τ i - σ i)^2 / c^2 *
      ((p.1 0 / scalePath σ τ p.2 i)^2 *
        envelope ((p.1 0 / scalePath σ τ p.2 i)^2)))

theorem scale_gauss_envelope_integrable (w : ℝ) (hw : 0 < w) :
    Integrable (fun x : Space 1 => gauss (d := 1) (w^2) x *
      ((x 0 / w)^2 * envelope ((x 0 / w)^2))) volume := by
  let h0 : Landau.Velocity.GaussTerm (gauss (d := 1) (w^2)) :=
    Landau.Velocity.GaussTerm.normal (sq_pos_of_pos hw)
  have h2 : Landau.Velocity.GaussTerm
      (fun x : Space 1 => x 0 ^ 2 * gauss (d := 1) (w^2) x) := by
    convert (h0.coord 0).coord 0 using 1
    funext x
    ring
  have h4 : Landau.Velocity.GaussTerm
      (fun x : Space 1 => x 0 ^ 4 * gauss (d := 1) (w^2) x) := by
    convert (((h0.coord 0).coord 0).coord 0).coord 0 using 1
    funext x
    ring
  have h6 : Landau.Velocity.GaussTerm
      (fun x : Space 1 => x 0 ^ 6 * gauss (d := 1) (w^2) x) := by
    convert ((((((h0.coord 0).coord 0).coord 0).coord 0).coord 0).coord 0)
      using 1
    funext x
    ring
  have hpoly : (fun x : Space 1 => gauss (d := 1) (w^2) x *
      ((x 0 / w)^2 * envelope ((x 0 / w)^2))) =
      fun x => (11 / (9*w^6) : ℝ) * (x 0 ^ 6 * gauss (d := 1) (w^2) x) -
        (14 / (3*w^4) : ℝ) * (x 0 ^ 4 * gauss (d := 1) (w^2) x) +
        (9 / w^2 : ℝ) * (x 0 ^ 2 * gauss (d := 1) (w^2) x) := by
    funext x
    unfold envelope
    field_simp [hw.ne']
    ring
  rw [hpoly]
  have hsum : Integrable (fun x : Space 1 =>
      (11 / (9*w^6) : ℝ) * (x 0 ^ 6 * gauss (d := 1) (w^2) x) -
        (14 / (3*w^4) : ℝ) * (x 0 ^ 4 * gauss (d := 1) (w^2) x) +
        (9 / w^2 : ℝ) * (x 0 ^ 2 * gauss (d := 1) (w^2) x)) := by
    exact ((h6.integrable.const_mul _).sub (h4.integrable.const_mul _)).add
      (h2.integrable.const_mul _)
  exact hsum

theorem scaleMixtureEnvelope_nonneg {n : ℕ} (weight σ τ : Fin n → ℝ)
    (c : ℝ) (p : Space 1 × ℝ) (hw : ∀ i, 0 ≤ weight i) :
    0 ≤ scaleMixtureEnvelope weight σ τ c p := by
  unfold scaleMixtureEnvelope
  apply Finset.sum_nonneg
  intro i hi
  have hgauss : 0 ≤ gauss (d := 1) (scalePath σ τ p.2 i ^ 2) p.1 := by
    unfold gauss
    positivity
  have henv : 0 ≤ envelope ((p.1 0 / scalePath σ τ p.2 i)^2) := by
    unfold envelope
    positivity
  have hcoef : 0 ≤ (τ i - σ i)^2 / c^2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (hw i) hgauss)
    (mul_nonneg hcoef (mul_nonneg (sq_nonneg _) henv))

theorem scaleMixtureEnvelope_integrable_prod {n : ℕ}
    (weight σ τ : Fin n → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hc : 0 < c) (hσ : ∀ i, Real.sqrt c ≤ σ i)
    (hτ : ∀ i, Real.sqrt c ≤ τ i) :
    Integrable (scaleMixtureEnvelope weight σ τ c)
      (volume.prod (volume.restrict (Icc (0:ℝ) 1))) := by
  classical
  have hsσ : ∀ i, 0 < σ i := fun i =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hσ i)
  have hsτ : ∀ i, 0 < τ i := fun i =>
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) (hτ i)
  have hmeas : AEStronglyMeasurable (scaleMixtureEnvelope weight σ τ c)
      (volume.prod (volume.restrict (Icc (0:ℝ) 1))) := by
    have hr2 : Measurable (fun p : Space 1 × ℝ => r2 p.1) :=
      Landau.Velocity.smooth_r2.continuous.measurable.comp measurable_fst
    have hm : Measurable (scaleMixtureEnvelope weight σ τ c) := by
      unfold scaleMixtureEnvelope scalePath Landau.Velocity.gauss envelope
      fun_prop (disch := first | exact hr2 | assumption)
    exact hm.aestronglyMeasurable
  apply (integrable_prod_iff' hmeas).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    apply integrable_finsetSum
    intro i hi
    have hwpath : 0 < scalePath σ τ q i :=
        scalePath_pos σ τ q i hq.1 hq.2 (hsσ i) (hsτ i)
    have hbase := scale_gauss_envelope_integrable (scalePath σ τ q i) hwpath
    convert hbase.const_mul (weight i * ((τ i - σ i)^2 / c^2)) using 1
    funext x
    ring
  · have hconst : Integrable (fun _ : ℝ => ∑ i, weight i *
        ((τ i - σ i)^2 / c^2) * (40 / 3 : ℝ))
        (volume.restrict (Icc (0:ℝ) 1)) := integrable_const _
    refine hconst.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have hnon : ∀ x : Space 1,
        0 ≤ scaleMixtureEnvelope weight σ τ c (x,q) := fun x =>
      scaleMixtureEnvelope_nonneg weight σ τ c (x,q) hw
    have habs : (fun x : Space 1 =>
        ‖scaleMixtureEnvelope weight σ τ c (x,q)‖) =ᵐ[volume]
          fun x => scaleMixtureEnvelope weight σ τ c (x,q) := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon x)]
    calc
      (∑ i, weight i * ((τ i - σ i)^2 / c^2) * (40 / 3 : ℝ)) =
          ∫ x : Space 1, scaleMixtureEnvelope weight σ τ c (x,q) := by
        change (∑ i, weight i * ((τ i - σ i)^2 / c^2) * (40 / 3 : ℝ)) =
          ∫ x : Space 1, ∑ i, weight i * gauss (d := 1)
            (scalePath σ τ q i ^ 2) x * ((τ i - σ i)^2 / c^2 *
              ((x 0 / scalePath σ τ q i)^2 *
                envelope ((x 0 / scalePath σ τ q i)^2)))
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i hi
          have hwi := scalePath_pos σ τ q i hq.1 hq.2 (hsσ i) (hsτ i)
          rw [show (fun x : Space 1 => weight i * gauss (d := 1)
              (scalePath σ τ q i ^ 2) x * ((τ i - σ i)^2 / c^2 *
                ((x 0 / scalePath σ τ q i)^2 *
                  envelope ((x 0 / scalePath σ τ q i)^2)))) =
              fun x => (weight i * ((τ i - σ i)^2 / c^2)) *
                (gauss (d := 1) (scalePath σ τ q i ^ 2) x *
                  ((x 0 / scalePath σ τ q i)^2 *
                    envelope ((x 0 / scalePath σ τ q i)^2))) by
                funext x; ring]
          rw [integral_const_mul,
            scale_gauss_envelope_integral (scalePath σ τ q i) hwi]
        · intro i hi
          have hwi := scalePath_pos σ τ q i hq.1 hq.2 (hsσ i) (hsτ i)
          have hbase := scale_gauss_envelope_integrable (scalePath σ τ q i) hwi
          convert hbase.const_mul (weight i * ((τ i - σ i)^2 / c^2)) using 1
          funext x
          ring
      _ = ∫ x : Space 1, ‖scaleMixtureEnvelope weight σ τ c (x,q)‖ :=
        (integral_congr_ae habs).symm

end Veil29
end
end Landau.Sharp
