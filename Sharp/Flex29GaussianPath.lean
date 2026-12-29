module
public import Sharp.Flex29GaussianCoordinate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

private theorem diagonal_factor_hasDerivAtD (m u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => 1 + (u-u₀)*m) m u₀ := by
  have h := (hasDerivAt_id u₀).sub_const u₀
  have hp := h.mul_const m
  exact (hasDerivAt_const u₀ (1:ℝ)).add hp |>.congr_deriv (by ring)

def gaussianPathQuadraticDotD (P₀ B : Mat d)
    (Y₀ X₀ Ydot Xdot : Space d) : ℝ :=
  let disp : Space d := X₀ - Y₀
  let dDot : Space d := Xdot - Ydot
  2 * dotD dDot (P₀⁻¹ *ᵥ disp) +
    dotD disp ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ disp)

def gaussianPathSpeedD (P₀ B : Mat d)
    (Y₀ X₀ Ydot Xdot : Space d) : ℝ :=
  -(Flex.detSpeed P₀ B / (2 * P₀.det)) -
    gaussianPathQuadraticDotD P₀ B Y₀ X₀ Ydot Xdot / 2

theorem dot3_path_hasDerivAt (x y : ℝ → Space d)
    (xdot ydot : Space d) (t : ℝ)
    (hx : HasDerivAt x xdot t) (hy : HasDerivAt y ydot t) :
    HasDerivAt (fun s => dotD (x s) (y s))
      (dotD xdot (y t) + dotD (x t) ydot) t := by
  have hs : HasDerivAt
      (fun s => ∑ k : Fin d, x s k * y s k)
      (∑ k : Fin d, (xdot k * y t k + x t k * ydot k)) t := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hasDerivAt_pi.mp hx k).mul (hasDerivAt_pi.mp hy k)
  have hs' := hs.congr_deriv (by rw [Finset.sum_add_distrib])
  simpa [dotD] using hs'

private theorem matVec_path_hasDerivAt
    (A : ℝ → (Mat d)) (x : ℝ → Space d)
    (Adot : Mat d) (xdot : Space d) (t : ℝ)
    (hA : Flex.HasMatDerivAt A Adot t)
    (hx : HasDerivAt x xdot t) :
    HasDerivAt (fun s => A s *ᵥ x s)
      (Adot *ᵥ x t + A t *ᵥ xdot) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hs : HasDerivAt
      (fun s => ∑ k : Fin d, A s i k * x s k)
      (∑ k : Fin d, (Adot i k * x t k + A t i k * xdot k)) t := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hA i k).mul (hasDerivAt_pi.mp hx k)
  have hval :
      (∑ k : Fin d, (Adot i k * x t k + A t i k * xdot k)) =
        (Adot *ᵥ x t + A t *ᵥ xdot) i := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hfun : (fun s => (A s *ᵥ x s) i) =
      fun s => ∑ k : Fin d, A s i k * x s k := by
    funext s
    simp [Matrix.mulVec, dotProduct]
  exact (hs.congr_deriv hval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)

/-- The actual finite-dimensional Gaussian component path derivative.  The
logarithmic speed is written using the exact derivative of the determinant
and precision-weighted quadratic form, so no commutation assumption on `B`
or `P₀` is hidden. -/
theorem gaussian_normal_path_hasDerivAt
    (P : ℝ → (Mat d)) (Y X : ℝ → Space d)
    (B : Mat d) (Ydot Xdot : Space d) (t : ℝ)
    (hP : HasDerivAt P B t)
    (hY : HasDerivAt Y Ydot t) (hX : HasDerivAt X Xdot t)
    (hpos : (P t).PosDef) :
    HasDerivAt (fun s => Flex.normal (P s) (Y s) (X s))
      (Flex.normal (P t) (Y t) (X t) *
        gaussianPathSpeedD (P t) B (Y t) (X t) Ydot Xdot) t := by
  let P₀ : Mat d := P t
  let Y₀ : Space d := Y t
  let X₀ : Space d := X t
  let disp : ℝ → Space d := fun s => X s - Y s
  have hPmat : Flex.HasMatDerivAt P B t := by
    intro i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i)) j
  have hdet := Flex.det_hasDerivAt P B t hPmat
  have hdetPos : 0 < P₀.det := by
    dsimp [P₀]
    exact hpos.det_pos
  have hInvMat := Flex.inv_hasDerivAt P B t hPmat hpos
  have hInv : HasDerivAt (fun s => (P s)⁻¹)
      (-(P₀⁻¹ * B * P₀⁻¹)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa [P₀] using hInvMat i j
  have hInvMatPath : Flex.HasMatDerivAt (fun s => (P s)⁻¹)
      (-(P₀⁻¹ * B * P₀⁻¹)) t := by
    intro i j
    have hrow := (hasDerivAt_pi.mp hInv) i
    exact (hasDerivAt_pi.mp hrow) j
  have hd : HasDerivAt disp (Xdot - Ydot) t := by
    dsimp [disp]
    exact hX.sub hY
  have hv : HasDerivAt (fun s => (P s)⁻¹ *ᵥ disp s)
      ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ disp t + P₀⁻¹ *ᵥ (Xdot - Ydot)) t := by
    have h := matVec_path_hasDerivAt (fun s => (P s)⁻¹) disp
      (-(P₀⁻¹ * B * P₀⁻¹)) (Xdot - Ydot) t hInvMatPath hd
    simpa [P₀] using h
  have hquad := dot3_path_hasDerivAt disp (fun s => (P s)⁻¹ *ᵥ disp s)
    (Xdot - Ydot) ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ disp t + P₀⁻¹ *ᵥ (Xdot - Ydot)) t hd hv
  have hquad' : HasDerivAt
      (fun s => vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s)))
      (gaussianPathQuadraticDotD P₀ B Y₀ X₀ Ydot Xdot) t := by
    have hfun : (fun s => vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) =
        (fun s => dotD (disp s) ((P s)⁻¹ *ᵥ disp s)) := by
      funext s
      simp [disp, dotD, vdot]
    have hSym : (P₀⁻¹).IsHermitian := hpos.inv.isHermitian
    have hcross : dotD (disp t) (P₀⁻¹ *ᵥ (Xdot - Ydot)) =
        dotD (Xdot - Ydot) (P₀⁻¹ *ᵥ disp t) := by
      change disp t ⬝ᵥ P₀⁻¹ *ᵥ (Xdot-Ydot) =
        (Xdot-Ydot) ⬝ᵥ P₀⁻¹ *ᵥ disp t
      exact hSym.isSymm.dotProduct_mulVec_comm
    have hadd : ∀ a b c : Space d, dotD a (b+c) = dotD a b + dotD a c := by
      intro a b c
      simp [dotD, Finset.sum_add_distrib, mul_add]
    have hq : HasDerivAt (fun s => dotD (disp s) ((P s)⁻¹ *ᵥ disp s))
        (gaussianPathQuadraticDotD P₀ B Y₀ X₀ Ydot Xdot) t := by
      apply hquad.congr_deriv
      dsimp [gaussianPathQuadraticDotD, disp, P₀, Y₀, X₀]
      rw [hadd, hcross]
      ring
    exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      (congrFun hfun s).symm)
  have hroot := hdet.sqrt hdetPos.ne'
  have hrootPos : 0 < Real.sqrt P₀.det := Real.sqrt_pos.mpr hdetPos
  have hinvRoot : HasDerivAt (fun s => (Real.sqrt ((P s).det))⁻¹)
      ((Real.sqrt P₀.det)⁻¹ * (-(Flex.detSpeed P₀ B / (2 * P₀.det)))) t := by
    have hrootDeriv : HasDerivAt (fun s => Real.sqrt ((P s).det))
        (Flex.detSpeed P₀ B / (2 * Real.sqrt P₀.det)) t := by
      exact hroot.congr_deriv (by simp [P₀])
    have hinv := hrootDeriv.inv hrootPos.ne'
    exact hinv.congr_deriv (by
      rw [Real.sq_sqrt hdetPos.le]
      field_simp [hdetPos.ne']
      )
  have hArg : HasDerivAt
      (fun s => -(vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) / 2)
      (-(gaussianPathQuadraticDotD P₀ B Y₀ X₀ Ydot Xdot) / 2) t :=
    hquad'.neg.div_const 2
  have hExp := hArg.exp
  let C : ℝ := gauss 1 (0 : Space d)
  have hFac : HasDerivAt (fun s => C * (Real.sqrt ((P s).det))⁻¹)
      (C * (Real.sqrt P₀.det)⁻¹ *
        (-(Flex.detSpeed P₀ B / (2 * P₀.det)))) t := by
    have hC : HasDerivAt (fun _ : ℝ => C) 0 t := hasDerivAt_const t C
    have h := hC.mul hinvRoot
    exact h.congr_deriv (by ring)
  have hprod := hFac.mul hExp
  have hvalue :
      C * (Real.sqrt P₀.det)⁻¹ *
          (-(Flex.detSpeed P₀ B / (2 * P₀.det))) *
          Real.exp (-(vdot (X₀ - Y₀) (P₀⁻¹ *ᵥ (X₀ - Y₀))) / 2) +
        C * (Real.sqrt P₀.det)⁻¹ *
          (Real.exp (-(vdot (X₀ - Y₀) (P₀⁻¹ *ᵥ (X₀ - Y₀))) / 2) *
            (-(gaussianPathQuadraticDotD P₀ B Y₀ X₀ Ydot Xdot) / 2)) =
      Flex.normal P₀ Y₀ X₀ * gaussianPathSpeedD P₀ B Y₀ X₀ Ydot Xdot := by
    dsimp [Flex.normal, gaussianPathSpeedD, C]
    ring
  have hfinal := hprod.congr_deriv hvalue
  have hfun : (fun s => Flex.normal (P s) (Y s) (X s)) =
      (fun s => C * (Real.sqrt ((P s).det))⁻¹ *
        Real.exp (-(vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) / 2)) := by
    funext s
    simp [Flex.normal, C, div_eq_mul_inv]
  exact hfinal.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)

theorem gaussianPathSpeed3_spatial {P₀ : Mat d} (B : Mat d)
    (Y₀ X₀ Ydot Xdot : Space d) :
    gaussianPathSpeedD P₀ B Y₀ X₀ Ydot Xdot =
      gaussianPathSpeedD P₀ B Y₀ X₀ Ydot 0 -
        dotD Xdot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
  dsimp [gaussianPathSpeedD, gaussianPathQuadraticDotD]
  have hlin : dotD (Xdot-Ydot) (P₀⁻¹ *ᵥ (X₀-Y₀)) =
      dotD Xdot (P₀⁻¹ *ᵥ (X₀-Y₀)) -
        dotD Ydot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
    simp [dotD, Finset.sum_sub_distrib, sub_mul]
  have hzero : dotD (0-Ydot) (P₀⁻¹ *ᵥ (X₀-Y₀)) =
      -dotD Ydot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
    simp [dotD]
  rw [hlin]
  rw [hzero]
  ring

def gaussianVelocityScoreD {n : ℕ}
    (Q Qdot : ℝ → Fin n → (Mat d))
    (Y Ydot : ℝ → Fin n → Space d) (u : ℝ) (i : Fin n) (X : Space d) : ℝ :=
  gaussianPathSpeedD (Q u i) (Qdot u i) (Y u i) X (Ydot u i) 0

/-- Along the diagonal coordinate chart, the Gaussian component derivative
reduces to its fixed-coordinate parameter score minus the spatial score
paired with the chart velocity. -/
theorem gaussianFamily3_chartPath_hasDerivAt {n : ℕ}
    (Q Qdot : ℝ → Fin n → (Mat d))
    (Y Ydot : ℝ → Fin n → Space d) (M : Space d) (u₀ : ℝ)
    (i : Fin n) (X : Space d)
    (hQ : HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : (Q u₀ i).PosDef) :
    HasDerivAt
      (fun u => gaussianFamilyD Q Y u i (diagonalChartD M u₀ u X))
      (gaussianFamilyD Q Y u₀ i X *
        (gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X -
          dotD (fun k => M k * X k) (gaussianScoreFamilyD Q Y u₀ i X))) u₀ := by
  have hchart : HasDerivAt (fun u => diagonalChartD M u₀ u X)
      (fun k => M k * X k) u₀ := by
    apply hasDerivAt_pi.mpr
    intro k
    have h := diagonal_factor_hasDerivAtD (M k) u₀
    simpa [diagonalChartD] using h.mul_const (X k)
  have hraw := gaussian_normal_path_hasDerivAt (fun u => Q u i)
    (fun u => Y u i) (fun u => diagonalChartD M u₀ u X)
    (Qdot u₀ i) (Ydot u₀ i) (fun k => M k*X k) u₀ hQ hY hchart hpos
  have hshift := gaussianPathSpeed3_spatial (P₀ := Q u₀ i) (Qdot u₀ i) (Y u₀ i) X
    (Ydot u₀ i) (fun k => M k*X k)
  have hspeed : gaussianPathSpeedD (Q u₀ i) (Qdot u₀ i) (Y u₀ i) X
        (Ydot u₀ i) (fun k => M k*X k) =
      gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X -
        dotD (fun k => M k*X k) (gaussianScoreFamilyD Q Y u₀ i X) := by
    simpa [gaussianVelocityScoreD, gaussianScoreFamilyD, Flex.score] using hshift
  have hvalue : HasDerivAt
      (fun u => Flex.normal (Q u i) (Y u i) (diagonalChartD M u₀ u X))
      (Flex.normal (Q u₀ i) (Y u₀ i) X *
        (gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X -
          dotD (fun k => M k*X k) (gaussianScoreFamilyD Q Y u₀ i X))) u₀ := by
    apply hraw.congr_deriv
    have hm := congrArg (fun z => Flex.normal (Q u₀ i) (Y u₀ i) X * z) hspeed
    simpa [diagonalChart3_base] using hm
  have hfun : (fun u => gaussianFamilyD Q Y u i (diagonalChartD M u₀ u X)) =
      (fun u => Flex.normal (Q u i) (Y u i) (diagonalChartD M u₀ u X)) := rfl
  simpa [gaussianFamilyD] using hvalue.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

/-- The full component density derivative, including the Jacobian of the
diagonal chart. -/
theorem gaussianChartDensity3_hasDerivAt {n : ℕ}
    (Q Qdot : ℝ → Fin n → (Mat d))
    (Y Ydot : ℝ → Fin n → Space d) (M : Space d) (u₀ : ℝ)
    (i : Fin n) (X : Space d)
    (hQ : HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : (Q u₀ i).PosDef) :
    HasDerivAt
      (fun u => chartDensityD (gaussianFamilyD Q Y) M u₀ u i X)
      (chartDensityD (gaussianFamilyD Q Y) M u₀ u₀ i X *
        correctedSpeedD
          (fun i X => gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamilyD Q Y u₀ i X) M i X) u₀ := by
  have hJac := diagonalJacobian3_hasDerivAt M u₀
  have hF := gaussianFamily3_chartPath_hasDerivAt Q Qdot Y Ydot M u₀ i X hQ hY hpos
  have hprod := hJac.mul hF
  have hjac0 := diagonalJacobian3_base M u₀
  have hchart0 := diagonalChart3_base M X u₀
  rw [hchart0] at hprod
  have hvalue :
      (∑ k, M k) * gaussianFamilyD Q Y u₀ i X +
        diagonalJacobianD M u₀ u₀ *
          (gaussianFamilyD Q Y u₀ i X *
            (gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X -
              dotD (fun k => M k*X k) (gaussianScoreFamilyD Q Y u₀ i X))) =
      chartDensityD (gaussianFamilyD Q Y) M u₀ u₀ i X *
        correctedSpeedD
          (fun i X => gaussianVelocityScoreD Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamilyD Q Y u₀ i X) M i X := by
    dsimp [chartDensityD, correctedSpeedD, dotD]
    rw [hjac0, hchart0]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← mul_assoc]
    ring
  have hfinal := hprod.congr_deriv hvalue
  have hfun : (fun u => chartDensityD (gaussianFamilyD Q Y) M u₀ u i X) =
      fun u => diagonalJacobianD M u₀ u *
        gaussianFamilyD Q Y u i (diagonalChartD M u₀ u X) := rfl
  exact hfinal.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

/-- Pointwise differentiation of the finite-mixture score representation in
arbitrary finite dimension.  This isolates the sole posterior derivative input; the
remaining product and finite-sum rules are proved here. -/
theorem scorePointwise3_hasDerivAt_of_components
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Space d → ℝ)
    (V Vdot : ℝ → Fin n → Space d)
    (S : ℝ → Fin n → Space d → Space d)
    (T : ℝ → Fin n → Space d → ℝ)
    (gradT : ℝ → Space d → Space d) (s : ℝ) (X : Space d)
    (hR : ∀ i, HasDerivAt (fun q => R q i X)
      (R s i X * T s i X) s)
    (hV : ∀ i, HasDerivAt (fun q => V q i) (Vdot s i) s)
    (hP : ∀ j, HasDerivAt
      (fun q => observedNegativeScoreD w (R q) (S q) X j)
      (gradT s X j) s) :
    HasDerivAt (fun q => scorePointwiseD w R V S q X)
      (scoreDerivativePointwiseD w R V Vdot S T gradT s X) s := by
  have hNeg : HasDerivAt (fun q => observedNegativeScoreD w (R q) (S q) X)
      (gradT s X) s := hasDerivAt_pi.mpr hP
  have hDot (i : Fin n) : HasDerivAt
      (fun q => dotD (V q i) (observedNegativeScoreD w (R q) (S q) X))
      (dotD (Vdot s i) (observedNegativeScoreD w (R s) (S s) X) +
        dotD (V s i) (gradT s X)) s :=
    dot3_path_hasDerivAt (fun q => V q i)
      (fun q => observedNegativeScoreD w (R q) (S q) X)
      (Vdot s i) (gradT s X) s (hV i) hNeg
  have hsum : HasDerivAt
      (fun q => ∑ i : Fin n, w i * R q i X *
        dotD (V q i) (observedNegativeScoreD w (R q) (S q) X))
      (∑ i : Fin n, w i *
        (R s i X * T s i X *
            dotD (V s i) (observedNegativeScoreD w (R s) (S s) X) +
          R s i X * (dotD (Vdot s i) (observedNegativeScoreD w (R s) (S s) X) +
            dotD (V s i) (gradT s X)))) s := by
    apply HasDerivAt.fun_sum
    intro i hi
    convert ((hR i).mul (hDot i)).const_mul (w i) using 1
    · ext q
      simp only [Pi.mul_apply]
      ring
  change HasDerivAt (fun q => ∑ i : Fin n, w i * R q i X *
    dotD (V q i) (observedNegativeScoreD w (R q) (S q) X)) _ s
  apply hsum.congr_deriv
  unfold scoreDerivativePointwiseD
  calc
    (∑ i, w i *
        (R s i X * T s i X *
            dotD (V s i) (observedNegativeScoreD w (R s) (S s) X) +
          R s i X * (dotD (Vdot s i) (observedNegativeScoreD w (R s) (S s) X) +
            dotD (V s i) (gradT s X)))) =
        ∑ i, (w i * R s i X *
            dotD (Vdot s i) (observedNegativeScoreD w (R s) (S s) X) +
          w i * R s i X * (T s i X *
            dotD (V s i) (observedNegativeScoreD w (R s) (S s) X)) +
          w i * R s i X * dotD (V s i) (gradT s X)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, w i * R s i X *
          dotD (Vdot s i) (observedNegativeScoreD w (R s) (S s) X)) +
        (∑ i, w i * R s i X * (T s i X *
          dotD (V s i) (observedNegativeScoreD w (R s) (S s) X))) +
        ∑ i, w i * R s i X * dotD (V s i) (gradT s X) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := rfl

end Flex
end
end Landau.Sharp
