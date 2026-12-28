module
public import Sharp.AffineStein
public import Sharp.AngleMix28Differential
public import Landau.Similarity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

variable {d : ℕ}

/-- The Lebesgue Jacobian of the affine Gaussian map `z ↦ y + L z`. -/
def affineGaussianJac (L : Point2 ≃L[ℝ] Point2) : ℝ :=
  |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|

/-- Lebesgue density of the nondegenerate Gaussian pushforward of `gauss 1`
under `z ↦ y + L z`. -/
def affineGaussianDensity (L : Point2 ≃L[ℝ] Point2)
    (y x : Point2) : ℝ :=
  affineGaussianJac L * gauss (d := 2) 1 (L.symm (x - y))

/-- Conditional negative score of the affine Gaussian density. -/
def affineGaussianScore (L : Point2 ≃L[ℝ] Point2)
    (y x : Point2) : Point2 :=
  fun i => ∑ j, (L.symm (e i)) j * (L.symm (x - y)) j

/-- A finite positive affine-Gaussian mixture density. -/
def finiteAffineGaussianDensity {n : ℕ} (w : Fin n → ℝ)
    (L : Fin n → Point2 ≃L[ℝ] Point2) (y : Fin n → Point2)
    (x : Point2) : ℝ :=
  ∑ i, w i * affineGaussianDensity (L i) (y i) x

theorem affineGaussianJac_pos (L : Point2 ≃L[ℝ] Point2) :
    0 < affineGaussianJac L := by
  unfold affineGaussianJac
  apply abs_pos.mpr
  apply inv_ne_zero
  rw [← LinearEquiv.coe_det L.toLinearEquiv]
  exact Units.ne_zero _

theorem affineGaussianDensity_pos (L : Point2 ≃L[ℝ] Point2)
    (y x : Point2) : 0 < affineGaussianDensity L y x :=
  mul_pos (affineGaussianJac_pos L) (gauss_pos _ zero_lt_one)

theorem finiteAffineGaussianDensity_pos {n : ℕ}
    (w : Fin n → ℝ) (L : Fin n → Point2 ≃L[ℝ] Point2) (y : Fin n → Point2)
    (x : Point2) (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) :
    0 < finiteAffineGaussianDensity w L y x := by
  classical
  unfold finiteAffineGaussianDensity
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hw i) (affineGaussianDensity_pos (L i) (y i) x).le
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_univ i,
      mul_pos hi (affineGaussianDensity_pos (L i) (y i) x)⟩

theorem affineGaussianDensity_smooth (L : Point2 ≃L[ℝ] Point2)
    (y : Point2) : ContDiff ℝ ∞ (affineGaussianDensity L y) := by
  have hcomp : ContDiff ℝ ∞
      (fun x => gauss (d := 2) 1 (L.symm (x - y))) :=
    (smooth_gauss (d := 2) 1).comp (by fun_prop)
  change ContDiff ℝ ∞
    (fun x => affineGaussianJac L * gauss (d := 2) 1 (L.symm (x - y)))
  simpa only [smul_eq_mul] using
    (ContDiff.const_smul (affineGaussianJac L) hcomp)

theorem finiteAffineGaussianDensity_smooth {n : ℕ}
    (w : Fin n → ℝ) (L : Fin n → Point2 ≃L[ℝ] Point2)
    (y : Fin n → Point2) :
    ContDiff ℝ ∞ (finiteAffineGaussianDensity w L y) := by
  unfold finiteAffineGaussianDensity
  apply ContDiff.sum (s := Finset.univ)
  intro i hi
  simpa [smul_eq_mul] using
    (ContDiff.const_smul (w i) (affineGaussianDensity_smooth (L i) (y i)))

theorem finiteAffineGaussianNumerator_smooth {n : ℕ}
    (w : Fin n → ℝ) (L : Fin n → Point2 ≃L[ℝ] Point2)
    (y : Fin n → Point2) (f : Fin n → Point2 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞
      (fun x => numerator w (fun i => affineGaussianDensity (L i) (y i)) f x) := by
  unfold numerator
  apply ContDiff.sum (s := Finset.univ)
  intro i hi
  have hterm := (ContDiff.const_smul (w i)
    (affineGaussianDensity_smooth (L i) (y i))).mul (hf i)
  simpa [smul_eq_mul] using hterm

theorem finiteAffineGaussianPosterior_smooth {n : ℕ}
    (w : Fin n → ℝ) (L : Fin n → Point2 ≃L[ℝ] Point2)
    (y : Fin n → Point2) (f : Fin n → Point2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞
      (fun x => posterior w (fun i => affineGaussianDensity (L i) (y i)) f x) := by
  unfold posterior
  apply ContDiff.div
  · exact finiteAffineGaussianNumerator_smooth w L y f hf
  · exact finiteAffineGaussianDensity_smooth w L y
  · intro x
    exact (finiteAffineGaussianDensity_pos w L y x hw hpos).ne'

theorem contDiff_coordinateGradient {f : Point2 → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsCoordinateGradient f (fun x j => D j f x) := by
  intro x j
  have hline : HasDerivAt
      (fun y => x + (y - x j) • e j) (e j) (x j) := by
    simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (e j)).const_add x
  have hxline : x + (x j - x j) • e j = x := by simp
  have hAt := (hf.differentiable (by simp) x).hasFDerivAt
  have hAt' : HasFDerivAt f (fderiv ℝ f x) (x + (x j - x j) • e j) := by
    rw [hxline]
    exact hAt
  have hcomp := hAt'.comp (x j) hline
  have hCompDeriv : HasDerivAt (fun y => f (x + (y - x j) • e j))
      (D j f x) (x j) := by
    simpa [Function.comp_def, Landau.Velocity.D] using hcomp.hasDerivAt
  have hpath : (fun y => Function.update x j y) =
      (fun y => x + (y - x j) • e j) := by
    funext y
    ext k
    by_cases hkj : k = j
    · subst k
      simp [e]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk, e]
  have hfun : (fun y => f (Function.update x j y)) =
      (fun y => f (x + (y - x j) • e j)) :=
    congrArg (fun F => f ∘ F) hpath
  exact hCompDeriv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => congrFun hfun y)

theorem dot_affineGaussianScore (L : Point2 ≃L[ℝ] Point2)
    (g y x : Point2) :
    dot2 g (affineGaussianScore L y x) =
      dot2 (L.symm g) (L.symm (x - y)) := by
  unfold dot2 affineGaussianScore
  have hcoord (j : Fin 2) :
      (∑ i, g i * (L.symm (e i)) j) = (L.symm g) j := by
    have h := congrFun
      (Landau.Velocity.expand_linear L.symm.toLinearEquiv.toLinearMap g) j
    simpa [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using h
  calc
    (∑ i, g i * ∑ j, (L.symm (e i)) j * (L.symm (x - y)) j) =
        ∑ i, ∑ j, (g i * (L.symm (e i)) j) * (L.symm (x - y)) j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ∑ j, ∑ i, (g i * (L.symm (e i)) j) * (L.symm (x - y)) j :=
          Finset.sum_comm
    _ = ∑ j, (∑ i, g i * (L.symm (e i)) j) * (L.symm (x - y)) j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_mul]
    _ = dot2 (L.symm g) (L.symm (x - y)) := by
          unfold dot2
          apply Finset.sum_congr rfl
          intro j hj
          rw [hcoord j]

/-- Change of variables for an arbitrary invertible affine map in the plane.
This is the exact density/latent-law bridge used by the finite mixture theorem. -/
theorem integral_affineGaussianDensity_mul
    (L : Point2 ≃L[ℝ] Point2) (y : Point2) (f : Point2 → ℝ) :
    (∫ x, affineGaussianDensity L y x * f x) =
      ∫ z, gauss (d := 2) 1 z * f (y + L z) := by
  let e : Point2 ≃ₜ Point2 := L.toHomeomorph.trans (Homeomorph.addRight y)
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det L.toLinearEquiv]
    exact Units.ne_zero _
  have hmap : Measure.map (fun z : Point2 => L z + y) volume =
      ENNReal.ofReal (affineGaussianJac L) • volume := by
    have hm : Measurable (fun z : Point2 => z + y) := by fun_prop
    have hL : Measurable L.toLinearEquiv.toLinearMap := L.continuous.measurable
    change Measure.map ((fun z : Point2 => z + y) ∘ L.toLinearEquiv.toLinearMap) volume = _
    rw [← Measure.map_map hm hL,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      Measure.map_smul _ hm.aemeasurable,
      (measurePreserving_add_right volume y).map_eq]
    simp [affineGaussianJac]
  let q : Point2 → ℝ := fun x => gauss (d := 2) 1 (L.symm (x - y)) * f x
  calc
    (∫ x, affineGaussianDensity L y x * f x) =
        affineGaussianJac L * ∫ x, q x := by
          unfold affineGaussianDensity q
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [] with x
          ring
    _ = ∫ x, q x ∂(ENNReal.ofReal (affineGaussianJac L) • volume) := by
          rw [integral_smul_measure]
          rw [ENNReal.toReal_ofReal (le_of_lt (affineGaussianJac_pos L))]
          simp [q]
    _ = ∫ x, q x ∂Measure.map e volume := by
          have he : e = fun z : Point2 => L z + y := by
            ext z
            rfl
          rw [he, hmap]
    _ = ∫ z, q (e z) := e.measurableEmbedding.integral_map q
    _ = ∫ z, gauss (d := 2) 1 z * f (y + L z) := by
          apply integral_congr_ae
          filter_upwards [] with z
          simp [q, e, add_comm, add_assoc, sub_eq_add_neg,
            L.symm_apply_apply]

theorem affineGaussianScore_latent
    (L : Point2 ≃L[ℝ] Point2) (y g z : Point2) :
    dot2 g (affineGaussianScore L y (y + L z)) =
      ∑ j, (L.symm g) j * z j := by
  rw [dot_affineGaussianScore]
  have hx : (y + L z) - y = L z := by
    ext j
    simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hz : L.symm ((y + L z) - y) = z := by
    rw [hx, L.symm_apply_apply]
  rw [hz]
  rfl

/-- Exact finite-mixture change of variables for a gradient pairing. The only
analytic side conditions are component integrability, which Gaussian moment
bounds can establish for the posterior gradient in the concrete application. -/
theorem finiteAffineGaussian_transportGradient
    {n : ℕ} (w : Fin n → ℝ)
    (L : Fin n → Point2 ≃L[ℝ] Point2) (y g : Fin n → Point2)
    (grad : Point2 → Fin 2 → ℝ)
    (hInt : ∀ i, Integrable
      (fun x => affineGaussianDensity (L i) (y i) x * dot2 (g i) (grad x)) volume) :
    (∫ x, numerator w (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (grad x)) x) =
      ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        dot2 (g i) (grad (y i + L i z)) := by
  calc
    (∫ x, numerator w (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (grad x)) x) =
      ∫ x, ∑ i, w i *
        (affineGaussianDensity (L i) (y i) x * dot2 (g i) (grad x)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          unfold numerator
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i, ∫ x, w i *
        (affineGaussianDensity (L i) (y i) x * dot2 (g i) (grad x)) :=
          integral_finsetSum _ (fun i hi => (hInt i).const_mul (w i))
    _ = ∑ i, w i * ∫ x,
        affineGaussianDensity (L i) (y i) x * dot2 (g i) (grad x) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul]
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        dot2 (g i) (grad (y i + L i z)) := by
          apply Finset.sum_congr rfl
          intro i hi
          congr 1
          exact integral_affineGaussianDensity_mul (L i) (y i)
            (fun x => dot2 (g i) (grad x))

/-- Exact finite-mixture change of variables for the conditional score term.
The component score is the negative log-density gradient of the affine
Gaussian, and `T_z` becomes `(L_i⁻¹g_i)·Z` in standard Gaussian coordinates. -/
theorem finiteAffineGaussian_transportScore
    {n : ℕ} (w : Fin n → ℝ)
    (L : Fin n → Point2 ≃L[ℝ] Point2) (y g : Fin n → Point2)
    (tScore : Fin n → Point2 → ℝ)
    (hInt : ∀ i, Integrable
      (fun x => affineGaussianDensity (L i) (y i) x *
        (dot2 (g i) (affineGaussianScore (L i) (y i) x) *
          posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore x)) volume) :
    (∫ x, jointPosteriorProduct w
      (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (affineGaussianScore (L i) (y i) x)) tScore x) =
      ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        ((∑ j, (L i).symm (g i) j * z j) *
          posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore
            (y i + L i z)) := by
  calc
    (∫ x, jointPosteriorProduct w
      (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (affineGaussianScore (L i) (y i) x)) tScore x) =
      ∫ x, ∑ i, w i *
        (affineGaussianDensity (L i) (y i) x *
          (dot2 (g i) (affineGaussianScore (L i) (y i) x) *
            posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore x)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          unfold jointPosteriorProduct posterior numerator
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i, ∫ x, w i *
        (affineGaussianDensity (L i) (y i) x *
          (dot2 (g i) (affineGaussianScore (L i) (y i) x) *
            posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore x)) :=
          integral_finsetSum _ (fun i hi => (hInt i).const_mul (w i))
    _ = ∑ i, w i * ∫ x,
        affineGaussianDensity (L i) (y i) x *
          (dot2 (g i) (affineGaussianScore (L i) (y i) x) *
            posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore x) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul]
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        ((∑ j, (L i).symm (g i) j * z j) *
          posterior w (fun k => affineGaussianDensity (L k) (y k)) tScore
            (y i + L i z)) := by
          apply Finset.sum_congr rfl
          intro i hi
          congr 1
          rw [integral_affineGaussianDensity_mul (L i) (y i)]
          apply integral_congr_ae
          filter_upwards [] with z
          rw [affineGaussianScore_latent]

/-- The coordinate-gradient convention used by `AngleMix28Differential` agrees
with the Fréchet derivative pairing in the existing Landau coordinate basis. -/
theorem coordinateGradient_fderiv (f : Point2 → ℝ)
    (grad : Point2 → Fin 2 → ℝ)
    (hgrad : IsCoordinateGradient f grad) (hf : ContDiff ℝ ∞ f)
    (x v : Point2) :
    fderiv ℝ f x v = dot2 v (grad x) := by
  have hD (j : Fin 2) : D j f x = grad x j := by
    have hline : HasDerivAt
        (fun y => x + (y - x j) • e j) (e j) (x j) := by
      simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (e j)).const_add x
    have hAt := (hf.differentiable (by simp) x).hasFDerivAt
    have hxline : x + (x j - x j) • e j = x := by simp
    have hAt' : HasFDerivAt f (fderiv ℝ f x) (x + (x j - x j) • e j) := by
      rw [hxline]
      exact hAt
    have hcomp := hAt'.comp (x j) hline
    have hpath : (fun y => Function.update x j y) =
        (fun y => x + (y - x j) • e j) := by
      funext y
      ext k
      by_cases hkj : k = j
      · subst k
        simp [e]
      · have hjk : j ≠ k := Ne.symm hkj
        simp [hkj, hjk, e]
    have heq : deriv (fun y => f (Function.update x j y)) (x j) =
        deriv (fun y => f (x + (y - x j) • e j)) (x j) := by
      exact congrArg (fun F : ℝ → ℝ => deriv F (x j))
        (congrArg (fun F => f ∘ F) hpath)
    have hCompDeriv : deriv (fun y => f (x + (y - x j) • e j)) (x j) = D j f x := by
      simpa [Function.comp_def, Landau.Velocity.D] using hcomp.hasDerivAt.deriv
    calc
      D j f x = deriv (fun y => f (x + (y - x j) • e j)) (x j) := hCompDeriv.symm
      _ = deriv (fun y => f (Function.update x j y)) (x j) := heq.symm
      _ = grad x j := (hgrad x j).deriv
  calc
    fderiv ℝ f x v = ∑ j, v j * D j f x :=
      Landau.Velocity.fderiv_apply_sum (x := x) f v
    _ = dot2 v (grad x) := by
      unfold dot2
      apply Finset.sum_congr rfl
      intro j hj
      rw [hD j]

/-- Conditional score pairing for the affine Gaussian `y + L Z`, where `Z`
has standard density `gauss 1`. In latent coordinates the Gaussian score is
`(L⁻¹ g) · Z`; this is the same as `g` paired with the physical score
`(L⁻¹)ᵀ Z`. -/
theorem affineGaussian_ibp_direction
    (L : Space d ≃L[ℝ] Space d) (y g : Space d) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hprod : Integrable (fun z => gauss (d := d) 1 z * φ (y + L z)))
    (hscore : ∀ j, Integrable
      (fun z => gauss (d := d) 1 z * (z j * φ (y + L z))))
    (hderiv : ∀ j, Integrable
      (fun z => gauss (d := d) 1 z * D j (fun z => φ (y + L z)) z)) :
    (∫ z, gauss (d := d) 1 z *
      ((∑ j, (L.symm g) j * z j) * φ (y + L z))) =
      ∫ z, gauss (d := d) 1 z * fderiv ℝ φ (y + L z) g := by
  let φL : Space d → ℝ := fun z => φ (y + L z)
  have hφL : ContDiff ℝ ∞ φL := by
    dsimp [φL]
    fun_prop
  have hStein := standard_gauss_stein_direction (L.symm g) φL hφL hprod hscore hderiv
  have hchain (z : Space d) (j : Fin d) :
      D j φL z = fderiv ℝ φ (y + L z) (L (e j)) := by
    have hMap : HasFDerivAt (fun z => y + L z) L.toContinuousLinearMap z := by
      simpa using (L.toContinuousLinearMap.hasFDerivAt).const_add y
    have hAt := (hφ.differentiable (by simp) (y + L z)).hasFDerivAt
    change fderiv ℝ (φ ∘ (fun z => y + L z)) z (e j) = _
    rw [(hAt.comp z hMap).fderiv]
    rfl
  have hLsum : (∑ j, (L.symm g) j • L (e j)) = L (L.symm g) :=
    Landau.Velocity.expand_linear L.toLinearEquiv.toLinearMap (L.symm g)
  have hsum (z : Space d) :
      (∑ j, (L.symm g) j * D j φL z) = fderiv ℝ φ (y + L z) g := by
    calc
      (∑ j, (L.symm g) j * D j φL z) =
          ∑ j, (L.symm g) j • fderiv ℝ φ (y + L z) (L (e j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hchain z j, smul_eq_mul]
      _ = fderiv ℝ φ (y + L z) (∑ j, (L.symm g) j • L (e j)) := by
            rw [map_sum]
            simp only [map_smul, smul_eq_mul]
      _ = fderiv ℝ φ (y + L z) (L (L.symm g)) := by rw [hLsum]
      _ = fderiv ℝ φ (y + L z) g := by rw [L.apply_symm_apply]
  calc
    (∫ z, gauss (d := d) 1 z *
      ((∑ j, (L.symm g) j * z j) * φ (y + L z))) =
        ∫ z, gauss (d := d) 1 z *
          ((∑ j, (L.symm g) j * z j) * φL z) := by
            rfl
    _ = ∫ z, gauss (d := d) 1 z *
          (∑ j, (L.symm g) j * D j φL z) := hStein
    _ = ∫ z, gauss (d := d) 1 z * fderiv ℝ φ (y + L z) g := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [hsum z]

/-- Finite mixtures of nondegenerate affine Gaussian components inherit the
conditional score integration-by-parts identity by applying the component
identity and summing. The weights may be any nonnegative probability vector;
their normalization is not needed for this linear identity. -/
theorem finiteAffineGaussian_ibp_direction
    {n : ℕ} (w : Fin n → ℝ)
    (L : Fin n → Space d ≃L[ℝ] Space d) (y g : Fin n → Space d)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hprod : ∀ i, Integrable
      (fun z => gauss (d := d) 1 z * φ (y i + L i z)))
    (hscore : ∀ i j, Integrable
      (fun z => gauss (d := d) 1 z * (z j * φ (y i + L i z))))
    (hderiv : ∀ i j, Integrable
      (fun z => gauss (d := d) 1 z * D j (fun z => φ (y i + L i z)) z)) :
    (∑ i, w i * ∫ z, gauss (d := d) 1 z *
      ((∑ j, (L i).symm (g i) j * z j) * φ (y i + L i z))) =
    ∑ i, w i * ∫ z, gauss (d := d) 1 z *
      fderiv ℝ φ (y i + L i z) (g i) := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun x : ℝ => w i * x)
    (affineGaussian_ibp_direction (L i) (y i) (g i) φ hφ (hprod i)
      (hscore i) (hderiv i))

/-- Push the finite affine-Gaussian Stein identity back to the density/posterior
interface of `AngleMix28Differential`. The two transport equalities are the
change-of-variables obligations identifying each conditional density with the
law of `y_i + L_i Z` and its score with `(L_i⁻¹ g_i)·Z`; the integration by
parts itself is proved by `finiteAffineGaussian_ibp_direction`. -/
theorem finiteAffineGaussian_conditionalIBP
    {n : ℕ} (μ : Measure Point2) (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s : ℝ)
    (y : Fin n → Point2) (L : Fin n → Point2 ≃L[ℝ] Point2)
    (hGrad : IsCoordinateGradient
      (fun x => posterior w (r s) (fun i z => tScore s i z) x)
      (gradTScore s))
    (hSmooth : ContDiff ℝ ∞
      (fun x => posterior w (r s) (fun i z => tScore s i z) x))
    (hprod : ∀ i, Integrable
      (fun z => gauss (d := 2) 1 z *
        posterior w (r s) (fun k x => tScore s k x) (y i + L i z)))
    (hscore : ∀ i j, Integrable
      (fun z => gauss (d := 2) 1 z * (z j *
        posterior w (r s) (fun k x => tScore s k x) (y i + L i z))))
    (hderiv : ∀ i j, Integrable
      (fun z => gauss (d := 2) 1 z * D j
        (fun z => posterior w (r s) (fun k x => tScore s k x) (y i + L i z)) z))
    (hTransportGrad :
      (∫ x, numerator w (r s)
        (fun i x => dot2 (g s i) (gradTScore s x)) x ∂μ) =
        ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
          dot2 (g s i) (gradTScore s (y i + L i z)))
    (hTransportScore :
      (∫ x, jointPosteriorProduct w (r s)
        (fun i x => velocityScore g S s i x)
        (fun i x => tScore s i x) x ∂μ) =
        ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
          ((∑ j, (L i).symm (g s i) j * z j) *
            posterior w (r s) (fun k x => tScore s k x) (y i + L i z))) :
    (∫ x, numerator w (r s)
      (fun i x => dot2 (g s i) (gradTScore s x)) x ∂μ) =
    ∫ x, jointPosteriorProduct w (r s)
      (fun i x => velocityScore g S s i x)
      (fun i x => tScore s i x) x ∂μ := by
  let φ : Point2 → ℝ := fun x => posterior w (r s) (fun i z => tScore s i z) x
  have hLatent := finiteAffineGaussian_ibp_direction (d := 2) w
    (fun i => L i) y (fun i => g s i) φ hSmooth hprod hscore hderiv
  have hGradient (i : Fin n) :
      (∫ z, gauss (d := 2) 1 z *
        dot2 (g s i) (gradTScore s (y i + L i z))) =
      ∫ z, gauss (d := 2) 1 z *
        fderiv ℝ φ (y i + L i z) (g s i) := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [coordinateGradient_fderiv φ (fun x => gradTScore s x) hGrad hSmooth
      (y i + L i z) (g s i)]
  have hSums :
      (∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        dot2 (g s i) (gradTScore s (y i + L i z))) =
      ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        fderiv ℝ φ (y i + L i z) (g s i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun a : ℝ => w i * a) (hGradient i)
  calc
    (∫ x, numerator w (r s)
      (fun i x => dot2 (g s i) (gradTScore s x)) x ∂μ) =
      ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        dot2 (g s i) (gradTScore s (y i + L i z)) := hTransportGrad
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        fderiv ℝ φ (y i + L i z) (g s i) := hSums
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        ((∑ j, (L i).symm (g s i) j * z j) * φ (y i + L i z)) := hLatent.symm
    _ = ∫ x, jointPosteriorProduct w (r s)
        (fun i x => velocityScore g S s i x)
        (fun i x => tScore s i x) x ∂μ := hTransportScore.symm

/-- Concrete conditional score integration by parts for a finite mixture of
nondegenerate affine Gaussians on the plane. The density and negative score
are the explicit Lebesgue density and score above, and the posterior is the
finite Bayes quotient. The only remaining side conditions are the displayed
integrability conditions for the Gaussian latent integrals and the two
physical component integrals; these are the exact tails needed by the
noncompact Stein theorem and the change-of-variables identities. -/
theorem finiteAffineGaussian_conditionalIBP_concrete
    {n : ℕ} (w : Fin n → ℝ)
    (L : Fin n → Point2 ≃L[ℝ] Point2) (y g : Fin n → Point2)
    (f : Fin n → Point2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hprod : ∀ i, Integrable
      (fun z => gauss (d := 2) 1 z *
        posterior w (fun k => affineGaussianDensity (L k) (y k)) f
          (y i + L i z)))
    (hscoreLatent : ∀ i j, Integrable
      (fun z => gauss (d := 2) 1 z * (z j *
        posterior w (fun k => affineGaussianDensity (L k) (y k)) f
          (y i + L i z))))
    (hderivLatent : ∀ i j, Integrable
      (fun z => gauss (d := 2) 1 z * D j
        (fun z => posterior w (fun k => affineGaussianDensity (L k) (y k)) f
          (y i + L i z)) z))
    (hgradPhysical : ∀ i, Integrable
      (fun x => affineGaussianDensity (L i) (y i) x *
        dot2 (g i) (fun j => D j
          (posterior w (fun k => affineGaussianDensity (L k) (y k)) f) x)))
    (hscorePhysical : ∀ i, Integrable
      (fun x => affineGaussianDensity (L i) (y i) x *
        (dot2 (g i) (affineGaussianScore (L i) (y i) x) *
          posterior w (fun k => affineGaussianDensity (L k) (y k)) f x))) :
    (∫ x, numerator w (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (fun j => D j
        (posterior w (fun k => affineGaussianDensity (L k) (y k)) f) x)) x) =
    ∫ x, jointPosteriorProduct w
      (fun i => affineGaussianDensity (L i) (y i))
      (fun i x => dot2 (g i) (affineGaussianScore (L i) (y i) x)) f x := by
  let r : Fin n → Point2 → ℝ := fun i => affineGaussianDensity (L i) (y i)
  let φ : Point2 → ℝ := posterior w r f
  let grad : Point2 → Fin 2 → ℝ := fun x j => D j φ x
  have hSmooth : ContDiff ℝ ∞ φ := by
    dsimp [φ, r]
    exact finiteAffineGaussianPosterior_smooth w L y f hw hpos hf
  have hGrad : IsCoordinateGradient φ grad :=
    contDiff_coordinateGradient hSmooth
  have hTransportGrad := finiteAffineGaussian_transportGradient w L y g grad hgradPhysical
  have hTransportScore := finiteAffineGaussian_transportScore w L y g f hscorePhysical
  have hLatent := finiteAffineGaussian_ibp_direction (d := 2) w L y g φ hSmooth
    hprod hscoreLatent hderivLatent
  have hGradient (i : Fin n) :
      (∫ z, gauss (d := 2) 1 z * dot2 (g i) (grad (y i + L i z))) =
      ∫ z, gauss (d := 2) 1 z * fderiv ℝ φ (y i + L i z) (g i) := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [coordinateGradient_fderiv φ grad hGrad hSmooth (y i + L i z) (g i)]
  have hSums :
      (∑ i, w i * ∫ z, gauss (d := 2) 1 z * dot2 (g i) (grad (y i + L i z))) =
      ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        fderiv ℝ φ (y i + L i z) (g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun a : ℝ => w i * a) (hGradient i)
  calc
    (∫ x, numerator w r (fun i x => dot2 (g i) (grad x)) x) =
        ∑ i, w i * ∫ z, gauss (d := 2) 1 z * dot2 (g i) (grad (y i + L i z)) :=
      hTransportGrad
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        fderiv ℝ φ (y i + L i z) (g i) := hSums
    _ = ∑ i, w i * ∫ z, gauss (d := 2) 1 z *
        ((∑ j, (L i).symm (g i) j * z j) * φ (y i + L i z)) := hLatent.symm
    _ = ∫ x, jointPosteriorProduct w r
        (fun i x => dot2 (g i) (affineGaussianScore (L i) (y i) x)) f x :=
      hTransportScore.symm

#print axioms affineGaussian_ibp_direction
#print axioms finiteAffineGaussian_ibp_direction
#print axioms finiteAffineGaussian_conditionalIBP_concrete

end AngleMix

end
end Landau.Sharp
