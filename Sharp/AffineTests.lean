module
public import Sharp.Channels
public import Sharp.AffineStein

@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

/-- The affine image of a standard Gaussian input. -/
def affineImage (m : Space d) (A : Matrix (Fin d) (Fin d) ℝ) (z : Space d) : Space d :=
  m + A.mulVec z

private def affineCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    Space d →L[ℝ] Space d :=
  ContinuousLinearMap.pi fun i => ∑ j, A i j • ContinuousLinearMap.proj j

private theorem affineCLM_apply (A : Matrix (Fin d) (Fin d) ℝ) (z : Space d) :
    affineCLM A z = A.mulVec z := by
  ext i
  simp [affineCLM, Matrix.mulVec, dotProduct]

private theorem D_affineImage {m : Space d} {A : Matrix (Fin d) (Fin d) ℝ}
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) (z : Space d) :
    D j (fun z => f (affineImage m A z)) z =
      ∑ k, A k j * D k f (affineImage m A z) := by
  let L := affineCLM A
  have ha : HasFDerivAt (fun w => affineImage m A w) L z := by
    have h : HasFDerivAt (fun w => L w) L z := L.isBoundedLinearMap.hasFDerivAt
    have heq : affineImage m A = fun w => m + L w := by
      funext w
      simp [affineImage, L, affineCLM_apply]
    rw [heq]
    exact h.const_add m
  have hf' := (hf.differentiable (by simp) (affineImage m A z)).hasFDerivAt
  change fderiv ℝ (f ∘ fun w => affineImage m A w) z (e j) = _
  rw [(hf'.comp z ha).fderiv]
  have hb : L (e j) = fun k => A k j := by
    ext k
    simp [L, affineCLM, e]
  rw [ContinuousLinearMap.comp_apply, hb]
  have hv : (fun k => A k j) = ∑ k, A k j • e k := by
    ext k
    simp [e]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, D]

private theorem inverse_chain_collapse {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A * B = 1) (i : Fin d) (w : Space d) :
    ∑ j, B j i * (∑ k, A k j * w k) = w i := by
  have hentry (k : Fin d) : ∑ j, B j i * A k j = if k = i then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k i) hAB
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  calc
    ∑ j, B j i * (∑ k, A k j * w k) =
        ∑ j, ∑ k, B j i * (A k j * w k) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
    _ = ∑ k, ∑ j, B j i * (A k j * w k) := Finset.sum_comm
    _ = ∑ k, (∑ j, B j i * A k j) * w k := by
          apply Finset.sum_congr rfl
          intro k hk
          calc
            ∑ j, B j i * (A k j * w k) = ∑ j, (B j i * A k j) * w k := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = _ := by rw [← Finset.sum_mul]
    _ = ∑ k, (if k = i then 1 else 0) * w k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hentry k]
    _ = w i := by simp

/-- Standard Gaussian probability measure, represented by its Lebesgue density. -/
def standardGaussianMeasure (d : ℕ) : Measure (Space d) :=
  densityMeasure (gauss (d := d) 1)

private theorem standardGaussian_density (d : ℕ) : Density (gauss (d := d) 1) :=
  ⟨integrable_gauss d zero_lt_one, fun x => (gauss_pos x zero_lt_one).le⟩

theorem standardGaussian_isProbability (d : ℕ) :
    IsProbabilityMeasure (standardGaussianMeasure d) := by
  rw [isProbabilityMeasure_iff]
  rw [standardGaussianMeasure, densityMeasure,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_gauss d zero_lt_one) (ae_of_all _ fun x => (gauss_pos x zero_lt_one).le)]
  simp [integral_gauss]

private theorem integrable_gauss_mul_bounded {g : Space d → ℝ}
    (hg : Continuous g) {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => gauss (d := d) 1 z * g z) := by
  have h := (integrable_gauss d zero_lt_one).bdd_mul hg.measurable.aestronglyMeasurable
    (ae_of_all _ hb)
  exact h.congr (ae_of_all _ fun z => by ring)

/-- Affine Gaussian inputs satisfy all coordinate test identities for the
translated Gaussian-polynomial class.  The matrix condition is exactly `A*B=1`.
-/
theorem affine_coordinate_tests (m : Space d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hAB : A * B = 1) :
    CoordinateTests (standardGaussianMeasure d) (affineImage m A)
      (fun i z => ∑ j, B j i * z j) := by
  intro i
  constructor
  · have hterms (j : Fin d) : Integrable (fun z => B j i * (z j * gauss (d := d) 1 z)) :=
      ((GaussTerm.normal (d := d) zero_lt_one).coord j).integrable.const_mul (B j i)
    have hsum : Integrable (fun z =>
        ∑ j, B j i * (z j * gauss (d := d) 1 z)) :=
      integrable_finsetSum Finset.univ (fun j hj => hterms j)
    have heq : (fun z => gauss (d := d) 1 z * (∑ j, B j i * z j)) =
        fun z => ∑ j, B j i * (z j * gauss (d := d) 1 z) := by
      funext z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hvol : Integrable (fun z => gauss (d := d) 1 z *
        (∑ j, B j i * z j)) := hsum.congr (ae_of_all _ fun z => (congrFun heq z).symm)
    rw [standardGaussianMeasure, densityMeasure,
      integrable_withDensity_iff ((smooth_gauss 1).continuous.measurable.ennreal_ofReal)
        (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
    exact hvol.congr (ae_of_all _ fun z => by
      change gauss (d := d) 1 z * (∑ j, B j i * z j) =
        (∑ j, B j i * z j) * (ENNReal.ofReal (gauss (d := d) 1 z)).toReal
      rw [ENNReal.toReal_ofReal (gauss_pos z zero_lt_one).le]
      ring)
  · intro x r f hf
    let g : Space d → ℝ := fun z => f (affineImage m A z)
    have haff : ContDiff ℝ ∞ (affineImage m A) := by
      have heq : affineImage m A = fun z => m + affineCLM A z := by
        funext z
        simp [affineImage, affineCLM_apply]
      rw [heq]
      fun_prop
    have hg : ContDiff ℝ ∞ g := hf.smooth.comp haff
    obtain ⟨C,hC,hb⟩ := hf.bounded
    have hgBound : ∀ z, ‖g z‖ ≤ C := fun z => hb _
    have hprod : Integrable (fun z => gauss (d := d) 1 z * g z) :=
      integrable_gauss_mul_bounded hg.continuous hC hgBound
    have hscore (j : Fin d) : Integrable (fun z =>
        gauss (d := d) 1 z * (z j * g z)) := by
      have hbase : Integrable (fun z => z j * gauss (d := d) 1 z) :=
        ((GaussTerm.normal (d := d) zero_lt_one).coord j).integrable
      have hmul := hbase.bdd_mul hg.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ hgBound)
      exact hmul.congr (ae_of_all _ fun z => by ring)
    have hderiv (j : Fin d) : Integrable (fun z =>
        gauss (d := d) 1 z * D j g z) := by
      have hterm (k : Fin d) : Integrable (fun z =>
          gauss (d := d) 1 z * (A k j * D k f (affineImage m A z))) := by
        obtain ⟨Ck,hCk,hbk⟩ := (hf.partialD k).bounded
        have hcont : Continuous (fun z => A k j * D k f (affineImage m A z)) :=
          (continuous_const.mul ((hf.partialD k).smooth.continuous.comp
            haff.continuous))
        have hbound : ∀ z, ‖A k j * D k f (affineImage m A z)‖ ≤ ‖A k j‖ * Ck :=
          fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbk _) (norm_nonneg _)
        exact integrable_gauss_mul_bounded hcont (mul_nonneg (norm_nonneg _) hCk) hbound
      have hsum : Integrable (fun z => ∑ k, gauss (d := d) 1 z *
          (A k j * D k f (affineImage m A z))) :=
        integrable_finsetSum Finset.univ (fun k hk => hterm k)
      exact hsum.congr (ae_of_all _ fun z => by
        change (∑ k, gauss (d := d) 1 z *
          (A k j * D k f (affineImage m A z))) = gauss 1 z * D j g z
        change _ = gauss 1 z * D j (fun z => f (affineImage m A z)) z
        rw [D_affineImage hf.smooth j z, Finset.mul_sum])
    have hstein := standard_gauss_stein_direction (fun j => B j i) g hg hprod hscore hderiv
    have hchain : ∀ z, (∑ j, B j i * D j g z) = D i f (affineImage m A z) := by
      intro z
      change (∑ j, B j i * D j (fun z => f (affineImage m A z)) z) = _
      simp_rw [D_affineImage hf.smooth]
      exact inverse_chain_collapse hAB i (fun k => D k f (affineImage m A z))
    have hprob := standardGaussian_density d
    calc
      (∫ z, f (affineImage m A z) * (∑ j, B j i * z j)
          ∂standardGaussianMeasure d) =
          ∫ z, gauss (d := d) 1 z *
            (f (affineImage m A z) * (∑ j, B j i * z j)) :=
        hprob.integral_formula _
      _ = ∫ z, gauss (d := d) 1 z *
            ((∑ j, B j i * z j) * g z) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp [g]
        ring
      _ = ∫ z, gauss (d := d) 1 z * (∑ j, B j i * D j g z) := hstein
      _ = ∫ z, gauss (d := d) 1 z * D i f (affineImage m A z) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change gauss (d := d) 1 z * (∑ j, B j i * D j g z) = _
        rw [hchain z]
      _ = ∫ z, D i f (affineImage m A z) ∂standardGaussianMeasure d :=
        (hprob.integral_formula _).symm

#print axioms standardGaussian_isProbability
#print axioms affine_coordinate_tests

end
end Landau.Sharp
