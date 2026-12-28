module
public import Sharp.AngleMix28Differential
public import Sharp.AngleMix28Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleMix

variable {n : ℕ} {X : Type*}

theorem numerator_neg (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f : Fin n → X → ℝ) (x : X) :
    numerator w r (fun i y => -f i y) x = -numerator w r f x := by
  unfold numerator
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem numerator_mul_comm (w : Fin n → ℝ) (r : Fin n → X → ℝ)
    (f g : Fin n → X → ℝ) (x : X) :
    numerator w r (fun i y => f i y * g i y) x =
      numerator w r (fun i y => g i y * f i y) x := by
  unfold numerator
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Differentiate the finite Bayes quotient when each component density has
logarithmic path derivative `T` and the component observable may also vary.
The right side is the posterior mean of the observable derivative plus its
posterior covariance with the component path score. -/
theorem posterior_hasDerivAt_of_component
    (w : Fin n → ℝ) (r : ℝ → Fin n → X → ℝ)
    (f : ℝ → Fin n → X → ℝ) (fDeriv T : Fin n → X → ℝ)
    (s : ℝ) (x : X)
    (hden : density w (r s) x ≠ 0)
    (hr : ∀ i, HasDerivAt (fun q => r q i x)
      (r s i x * T i x) s)
    (hfd : ∀ i, HasDerivAt (fun q => f q i x) (fDeriv i x) s) :
    HasDerivAt (fun q => posterior w (r q) (f q) x)
      (posterior w (r s) fDeriv x +
        posterior w (r s) (fun i y => T i y * f s i y) x -
        posterior w (r s) T x * posterior w (r s) (f s) x) s := by
  have hNum : HasDerivAt (fun q => numerator w (r q) (f q) x)
      (numerator w (r s) fDeriv x +
        numerator w (r s) (fun i y => T i y * f s i y) x) s := by
    have hsum : HasDerivAt
        (fun q => ∑ i : Fin n, w i * r q i x * f q i x)
        (∑ i : Fin n, w i *
          (r s i x * T i x * f s i x + r s i x * fDeriv i x)) s := by
      apply HasDerivAt.fun_sum
      intro i hi
      convert ((hr i).mul (hfd i)).const_mul (w i) using 1
      · ext q
        simp only [Pi.mul_apply]
        ring
    apply hsum.congr_deriv
    unfold numerator
    calc
      (∑ i, w i * (r s i x * T i x * f s i x + r s i x * fDeriv i x)) =
          ∑ i, (w i * r s i x * fDeriv i x +
            w i * r s i x * (T i x * f s i x)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, w i * r s i x * fDeriv i x) +
          ∑ i, w i * r s i x * (T i x * f s i x) := by
            rw [Finset.sum_add_distrib]
      _ = _ := rfl
  have hDen : HasDerivAt (fun q => density w (r q) x)
      (numerator w (r s) T x) s := by
    have hsum : HasDerivAt
        (fun q => ∑ i : Fin n, w i * r q i x)
        (∑ i : Fin n, w i * (r s i x * T i x)) s := by
      apply HasDerivAt.fun_sum
      intro i hi
      convert (hr i).const_mul (w i) using 1
    apply hsum.congr_deriv
    unfold numerator
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hQuot := hNum.div hDen hden
  have hvalue :
      ( (numerator w (r s) fDeriv x +
          numerator w (r s) (fun i y => T i y * f s i y) x) *
          density w (r s) x -
        numerator w (r s) (f s) x * numerator w (r s) T x) /
        (density w (r s) x) ^ 2 =
      posterior w (r s) fDeriv x +
        posterior w (r s) (fun i y => T i y * f s i y) x -
        posterior w (r s) T x * posterior w (r s) (f s) x := by
    unfold posterior
    field_simp [hden]
  exact hQuot.congr_deriv hvalue

/-- Product rule for the two-coordinate scalar product. -/
theorem dot2_path_hasDerivAt (u v : ℝ → Point2) (uDeriv vDeriv : Point2)
    (s : ℝ)
    (hu : ∀ j, HasDerivAt (fun q => u q j) (uDeriv j) s)
    (hv : ∀ j, HasDerivAt (fun q => v q j) (vDeriv j) s) :
    HasDerivAt (fun q => dot2 (u q) (v q))
      (dot2 uDeriv (v s) + dot2 (u s) vDeriv) s := by
  have hsum : HasDerivAt (fun q => ∑ j : Fin 2, u q j * v q j)
      (∑ j : Fin 2, (uDeriv j * v s j + u s j * vDeriv j)) s := by
    apply HasDerivAt.fun_sum
    intro j hj
    convert (hu j).mul (hv j) using 1
  change HasDerivAt (fun q => ∑ j : Fin 2, u q j * v q j) _ s
  apply hsum.congr_deriv
  unfold dot2
  rw [Finset.sum_add_distrib]

/-- Differentiating the pointwise finite-mixture score representation gives the
three explicit terms used by `scoreRepresentation_hasDeriv_of_dominated`.
The hypotheses on component time scores and on `p=-E[S|F]` are pointwise
identities; the following lemma derives the latter from the posterior quotient
and the compatibility of spatial and time derivatives of the component
densities. -/
theorem scorePointwise_hasDerivAt_of_components
    {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s : ℝ) (x : Point2)
    (hR : ∀ i, HasDerivAt (fun q => r q i x)
      (r s i x * tScore s i x) s)
    (hG : ∀ i j, HasDerivAt (fun q => g q i j) (gHat s i j) s)
    (hP : ∀ j, HasDerivAt
      (fun q => observedNegativeScore w r S q x j)
      (gradTScore s x j) s) :
    HasDerivAt (fun q => scorePointwise w r g S q x)
      (scoreDerivativePointwise w r g gHat S tScore gradTScore s x) s := by
  have hDot (i : Fin n) : HasDerivAt
      (fun q => dot2 (g q i) (observedNegativeScore w r S q x))
      (dot2 (gHat s i) (observedNegativeScore w r S s x) +
        dot2 (g s i) (gradTScore s x)) s := by
    exact dot2_path_hasDerivAt (fun q => g q i)
      (fun q => observedNegativeScore w r S q x)
      (gHat s i) (gradTScore s x) s (hG i) hP
  have hsum : HasDerivAt
      (fun q => ∑ i : Fin n, w i * r q i x *
        dot2 (g q i) (observedNegativeScore w r S q x))
      (∑ i : Fin n, w i *
        (r s i x * tScore s i x *
            dot2 (g s i) (observedNegativeScore w r S s x) +
          r s i x *
            (dot2 (gHat s i) (observedNegativeScore w r S s x) +
              dot2 (g s i) (gradTScore s x)))) s := by
    apply HasDerivAt.fun_sum
    intro i hi
    convert ((hR i).mul (hDot i)).const_mul (w i) using 1
    · ext q
      simp only [Pi.mul_apply]
      ring
  change HasDerivAt (fun q => ∑ i : Fin n, w i * r q i x *
    dot2 (g q i) (observedNegativeScore w r S q x)) _ s
  apply hsum.congr_deriv
  unfold scoreDerivativePointwise numerator
  calc
    (∑ i, w i *
        (r s i x * tScore s i x *
            dot2 (g s i) (observedNegativeScore w r S s x) +
          r s i x *
            (dot2 (gHat s i) (observedNegativeScore w r S s x) +
              dot2 (g s i) (gradTScore s x)))) =
        ∑ i, (w i * r s i x *
            dot2 (gHat s i) (observedNegativeScore w r S s x) +
          w i * r s i x * (tScore s i x *
            dot2 (g s i) (observedNegativeScore w r S s x)) +
          w i * r s i x * dot2 (g s i) (gradTScore s x)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, w i * r s i x *
          dot2 (gHat s i) (observedNegativeScore w r S s x)) +
        (∑ i, w i * r s i x * (tScore s i x *
          dot2 (g s i) (observedNegativeScore w r S s x))) +
        ∑ i, w i * r s i x * dot2 (g s i) (gradTScore s x) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := rfl

/-- For a finite mixture, differentiating the posterior negative score in the
path parameter is the spatial gradient of the posterior path score. The
assumptions are exactly the component identities `∂ₛrᵢ=rᵢTᵢ`,
`∇rᵢ=−rᵢSᵢ`, and `∂ₛSᵢ=−∇Tᵢ`, together with smoothness of the posterior path
score. This is the mixed-derivative commutation needed in the pointwise
integrand formula; it is not assumed as a black-box posterior identity. -/
theorem observedNegativeScore_hasDerivAt_of_score_compatibility
    {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (T : ℝ → Fin n → Point2 → ℝ) (s : ℝ) (x : Point2) (j : Fin 2)
    (hden : density w (r s) x ≠ 0)
    (hTimeR : ∀ i, HasDerivAt (fun q => r q i x)
      (r s i x * T s i x) s)
    (hTimeS : ∀ i, HasDerivAt (fun q => S q i x j)
      (-(D j (fun z => T s i z) x)) s)
    (hSpaceR : ∀ i, HasDerivAt
      (fun q => r s i (Function.update x j q))
      (-(r s i x * S s i x j)) (x j))
    (hSpaceT : ∀ i, HasDerivAt
      (fun q => T s i (Function.update x j q))
      (D j (fun z => T s i z) x) (x j))
    (hPosteriorSmooth : ContDiff ℝ ∞
      (posterior w (r s) (fun i z => T s i z))) :
    HasDerivAt (fun q => observedNegativeScore w r S q x j)
      (D j (posterior w (r s) (fun i z => T s i z)) x) s := by
  let fTime : ℝ → Fin n → Point2 → ℝ := fun q i z => S q i z j
  let fTimeDeriv : Fin n → Point2 → ℝ :=
    fun i z => -(D j (fun y => T s i y) z)
  let t : Fin n → Point2 → ℝ := fun i z => T s i z
  have hPostTime := posterior_hasDerivAt_of_component w r fTime fTimeDeriv t
    s x hden hTimeR hTimeS
  have hNegTime : HasDerivAt
      (fun q => observedNegativeScore w r S q x j)
      (-(posterior w (r s) fTimeDeriv x +
          posterior w (r s) (fun i z => t i z * fTime s i z) x -
          posterior w (r s) t x * posterior w (r s) (fTime s) x)) s := by
    change HasDerivAt (fun q => -posterior w (r q) (fTime q) x) _ s
    exact hPostTime.neg
  let rSpace : ℝ → Fin n → Point2 → ℝ :=
    fun q i z => r s i (Function.update z j q)
  let fSpace : ℝ → Fin n → Point2 → ℝ :=
    fun q i z => t i (Function.update z j q)
  let fSpaceDeriv : Fin n → Point2 → ℝ :=
    fun i z => D j (fun y => t i y) z
  let tSpace : Fin n → Point2 → ℝ := fun i z => -S s i z j
  have hdenSpace : density w (rSpace (x j)) x ≠ 0 := by
    simpa [density, rSpace] using hden
  have hTimeRSpace : ∀ i, HasDerivAt (fun q => rSpace q i x)
      (rSpace (x j) i x * tSpace i x) (x j) := by
    intro i
    convert hSpaceR i using 1
    · simp [rSpace, tSpace]
  have hSpacePosterior := posterior_hasDerivAt_of_component w rSpace fSpace
    fSpaceDeriv tSpace (x j) x hdenSpace hTimeRSpace hSpaceT
  have hPathEq :
      (fun q => posterior w (rSpace q) (fSpace q) x) =
        (fun q => posterior w (r s) t (Function.update x j q)) := by
    funext q
    rfl
  have hSpacePosterior' : HasDerivAt
      (fun q => posterior w (r s) t (Function.update x j q))
      (posterior w (rSpace (x j)) fSpaceDeriv x +
        posterior w (rSpace (x j))
          (fun i z => tSpace i z * fSpace (x j) i z) x -
        posterior w (rSpace (x j)) tSpace x *
          posterior w (rSpace (x j)) (fSpace (x j)) x) (x j) :=
    hSpacePosterior.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrFun hPathEq q)
  have hPostGrad := contDiff_coordinateGradient hPosteriorSmooth
  have hCoord : HasDerivAt
      (fun q => posterior w (r s) t (Function.update x j q))
      (D j (posterior w (r s) t) x) (x j) := hPostGrad x j
  have hSpaceEq :
      posterior w (rSpace (x j)) fSpaceDeriv x +
        posterior w (rSpace (x j))
          (fun i z => tSpace i z * fSpace (x j) i z) x -
        posterior w (rSpace (x j)) tSpace x *
          posterior w (rSpace (x j)) (fSpace (x j)) x =
      D j (posterior w (r s) t) x := by
    calc
      _ = deriv (fun q => posterior w (r s) t (Function.update x j q)) (x j) :=
        hSpacePosterior'.deriv.symm
      _ = _ := hCoord.deriv
  have hPostSpaceDeriv :
      posterior w (rSpace (x j)) fSpaceDeriv x =
        posterior w (r s) fSpaceDeriv x := by
    simp [posterior, numerator, density, rSpace]
  have hPostSpaceMixed :
      posterior w (rSpace (x j))
        (fun i z => tSpace i z * fSpace (x j) i z) x =
      posterior w (r s) (fun i z => tSpace i z * t i z) x := by
    simp [posterior, numerator, density, rSpace, fSpace, t]
  have hPostSpaceT : posterior w (rSpace (x j)) tSpace x =
      posterior w (r s) tSpace x := by
    simp [posterior, numerator, density, rSpace]
  have hPostSpaceF : posterior w (rSpace (x j)) (fSpace (x j)) x =
      posterior w (r s) t x := by
    simp [posterior, numerator, density, rSpace, fSpace, t]
  have hNegST :
      numerator w (r s) (fun i z => -(S s i z j * T s i z)) x =
        -numerator w (r s) (fun i z => S s i z j * T s i z) x := by
    exact numerator_neg w (r s) (fun i z => S s i z j * T s i z) x
  have hTimeEq :
      -(posterior w (r s) fTimeDeriv x +
          posterior w (r s) (fun i z => t i z * fTime s i z) x -
          posterior w (r s) t x * posterior w (r s) (fTime s) x) =
      posterior w (rSpace (x j)) fSpaceDeriv x +
        posterior w (rSpace (x j))
          (fun i z => tSpace i z * fSpace (x j) i z) x -
        posterior w (rSpace (x j)) tSpace x *
          posterior w (rSpace (x j)) (fSpace (x j)) x := by
    rw [hPostSpaceDeriv, hPostSpaceMixed, hPostSpaceT, hPostSpaceF]
    simp only [fTime, fTimeDeriv, t, fSpaceDeriv, tSpace]
    unfold posterior
    field_simp [hden]
    rw [numerator_neg w (r s) (fun i z => D j (fun y => T s i y) z) x,
      numerator_mul_comm w (r s)
        (fun i z => T s i z) (fun i z => S s i z j) x,
      hNegST,
      numerator_neg w (r s) (fun i z => S s i z j) x]
    ring
  exact hNegTime.congr_deriv (hTimeEq.trans hSpaceEq)

/-- Pointwise DCT derivative for the finite-mixture score integral, after
substituting the posterior score identity proved above. -/
theorem scorePointwise_hasDerivAt_of_score_compatibility
    {n : ℕ} (w : Fin n → ℝ)
    (r : ℝ → Fin n → Point2 → ℝ)
    (g gHat : ℝ → Fin n → Fin 2 → ℝ)
    (S : ℝ → Fin n → Point2 → Fin 2 → ℝ)
    (tScore : ℝ → Fin n → Point2 → ℝ)
    (gradTScore : ℝ → Point2 → Fin 2 → ℝ) (s : ℝ) (x : Point2)
    (hden : density w (r s) x ≠ 0)
    (hTimeR : ∀ i, HasDerivAt (fun q => r q i x)
      (r s i x * tScore s i x) s)
    (hTimeS : ∀ i j, HasDerivAt (fun q => S q i x j)
      (-(D j (fun z => tScore s i z) x)) s)
    (hSpaceR : ∀ i j, HasDerivAt
      (fun q => r s i (Function.update x j q))
      (-(r s i x * S s i x j)) (x j))
    (hSpaceT : ∀ i j, HasDerivAt
      (fun q => tScore s i (Function.update x j q))
      (D j (fun z => tScore s i z) x) (x j))
    (hPosteriorSmooth : ContDiff ℝ ∞
      (posterior w (r s) (fun i z => tScore s i z)))
    (hGradTScore : ∀ x j, gradTScore s x j =
      D j (posterior w (r s) (fun i z => tScore s i z)) x)
    (hG : ∀ i j, HasDerivAt (fun q => g q i j) (gHat s i j) s) :
    HasDerivAt (fun q => scorePointwise w r g S q x)
      (scoreDerivativePointwise w r g gHat S tScore gradTScore s x) s := by
  have hP : ∀ j, HasDerivAt
      (fun q => observedNegativeScore w r S q x j)
      (gradTScore s x j) s := by
    intro j
    have h := observedNegativeScore_hasDerivAt_of_score_compatibility
      w r S tScore s x j hden hTimeR (hTimeS · j) (hSpaceR · j)
      (hSpaceT · j) hPosteriorSmooth
    rw [hGradTScore x j]
    simpa using h
  exact scorePointwise_hasDerivAt_of_components w r g gHat S tScore gradTScore
    s x hTimeR hG hP

/-- The explicit affine-Gaussian density has negative logarithmic spatial
gradient equal to `affineGaussianScore`. This supplies the component spatial
identity used by the finite-mixture posterior derivative theorem. -/
theorem affineGaussianDensity_hasDerivAt_coordinate
    (L : Point2 ≃L[ℝ] Point2) (y x : Point2) (j : Fin 2) :
    HasDerivAt (fun q => affineGaussianDensity L y (Function.update x j q))
      (-(affineGaussianDensity L y x * affineGaussianScore L y x j)) (x j) := by
  have hPath : (fun q => Function.update x j q) =
      (fun q => x + (q - x j) • e j) := by
    funext q
    ext k
    by_cases hkj : k = j
    · subst k
      simp [e]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk, e]
  have hLine : HasDerivAt
      (fun q => x + (q - x j) • e j) (e j) (x j) := by
    simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const (e j)).const_add x
  have hInput : HasDerivAt
      (fun q => L.symm (x + (q - x j) • e j - y))
      (L.symm (e j)) (x j) := by
    have hSub : HasDerivAt
        (fun q => x + (q - x j) • e j - y) (e j) (x j) := hLine.sub_const y
    have hLin : HasFDerivAt (fun z : Point2 => L.symm z)
        L.symm.toContinuousLinearMap (x + (x j - x j) • e j - y) := by
      exact L.symm.toContinuousLinearMap.hasFDerivAt
    have hComp := hLin.comp_hasDerivAt (x j) hSub
    exact hComp
  let z₀ : Point2 := L.symm (x + (x j - x j) • e j - y)
  have hGaussSmooth : ContDiff ℝ ∞ (gauss (d := 2) 1) := smooth_gauss 1
  have hGaussDeriv : fderiv ℝ (gauss (d := 2) 1) z₀ (L.symm (e j)) =
      -(dot2 (L.symm (e j)) z₀) * gauss (d := 2) 1 z₀ := by
    rw [coordinateGradient_fderiv (gauss (d := 2) 1)
      (fun z k => D k (gauss (d := 2) 1) z)
      (contDiff_coordinateGradient hGaussSmooth) hGaussSmooth z₀ (L.symm (e j))]
    unfold dot2
    calc
      (∑ k, L.symm (e j) k * D k (gauss (d := 2) 1) z₀) =
          ∑ k, -(L.symm (e j) k * z₀ k * gauss (d := 2) 1 z₀) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [D_gauss]
            norm_num
            ring
      _ = -(∑ k, L.symm (e j) k * z₀ k) * gauss (d := 2) 1 z₀ := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
            ring
  have hScore : affineGaussianScore L y x j =
      dot2 (L.symm (e j)) z₀ := by
    have hz₀ : z₀ = L.symm (x - y) := by
      dsimp [z₀]
      simp
    unfold affineGaussianScore dot2
    rw [hz₀]
  have hBase :=
    ((hGaussSmooth.differentiable (by simp) z₀).hasFDerivAt.comp_hasDerivAt
      (x j) hInput).const_mul (affineGaussianJac L)
  have hFunction : (fun q => affineGaussianDensity L y (Function.update x j q)) =
      (fun q => affineGaussianJac L *
        gauss (d := 2) 1 (L.symm (x + (q - x j) • e j - y))) := by
    funext q
    simp only [affineGaussianDensity]
    rw [congrFun hPath q]
  have hDensity := hBase.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => congrFun hFunction q)
  have hValue :
      affineGaussianJac L *
        fderiv ℝ (gauss (d := 2) 1) z₀ (L.symm (e j)) =
        -(affineGaussianDensity L y x * affineGaussianScore L y x j) := by
    rw [hGaussDeriv, hScore]
    unfold affineGaussianDensity
    have hz₀ : z₀ = L.symm (x - y) := by
      dsimp [z₀]
      simp
    rw [← hz₀]
    ring
  exact hDensity.congr_deriv hValue

end AngleMix

end
end Landau.Sharp
