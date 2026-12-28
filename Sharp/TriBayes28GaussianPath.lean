module
public import Sharp.TriBayes28GaussianCoordinate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

private theorem diagonal_factor_hasDerivAt3 (m u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => 1 + (u-u₀)*m) m u₀ := by
  have h := (hasDerivAt_id u₀).sub_const u₀
  have hp := h.mul_const m
  exact (hasDerivAt_const u₀ (1:ℝ)).add hp |>.congr_deriv (by ring)

def gaussianPathQuadraticDot3 (P₀ B : TriGauss.Mat)
    (Y₀ X₀ Ydot Xdot : Point3) : ℝ :=
  let d : Point3 := X₀ - Y₀
  let dDot : Point3 := Xdot - Ydot
  2 * dot3 dDot (P₀⁻¹ *ᵥ d) +
    dot3 d ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ d)

def gaussianPathSpeed3 (P₀ B : TriGauss.Mat)
    (Y₀ X₀ Ydot Xdot : Point3) : ℝ :=
  -(TriGauss.detSpeed P₀ B / (2 * P₀.det)) -
    gaussianPathQuadraticDot3 P₀ B Y₀ X₀ Ydot Xdot / 2

theorem dot3_path_hasDerivAt (x y : ℝ → Point3)
    (xdot ydot : Point3) (t : ℝ)
    (hx : HasDerivAt x xdot t) (hy : HasDerivAt y ydot t) :
    HasDerivAt (fun s => dot3 (x s) (y s))
      (dot3 xdot (y t) + dot3 (x t) ydot) t := by
  have hs : HasDerivAt
      (fun s => ∑ k : Fin 3, x s k * y s k)
      (∑ k : Fin 3, (xdot k * y t k + x t k * ydot k)) t := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hasDerivAt_pi.mp hx k).mul (hasDerivAt_pi.mp hy k)
  have hs' := hs.congr_deriv (by rw [Finset.sum_add_distrib])
  simpa [dot3] using hs'

private theorem matVec_path_hasDerivAt
    (A : ℝ → TriGauss.Mat) (x : ℝ → Point3)
    (Adot : TriGauss.Mat) (xdot : Point3) (t : ℝ)
    (hA : TriGauss.HasMatDerivAt A Adot t)
    (hx : HasDerivAt x xdot t) :
    HasDerivAt (fun s => A s *ᵥ x s)
      (Adot *ᵥ x t + A t *ᵥ xdot) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hs : HasDerivAt
      (fun s => ∑ k : Fin 3, A s i k * x s k)
      (∑ k : Fin 3, (Adot i k * x t k + A t i k * xdot k)) t := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hA i k).mul (hasDerivAt_pi.mp hx k)
  have hval :
      (∑ k : Fin 3, (Adot i k * x t k + A t i k * xdot k)) =
        (Adot *ᵥ x t + A t *ᵥ xdot) i := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hfun : (fun s => (A s *ᵥ x s) i) =
      fun s => ∑ k : Fin 3, A s i k * x s k := by
    funext s
    simp [Matrix.mulVec, dotProduct]
  exact (hs.congr_deriv hval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)

/-- The actual three-dimensional Gaussian component path derivative.  The
logarithmic speed is written using the exact derivative of the determinant
and precision-weighted quadratic form, so no commutation assumption on `B`
or `P₀` is hidden. -/
theorem gaussian_normal_path_hasDerivAt
    (P : ℝ → TriGauss.Mat) (Y X : ℝ → Point3)
    (B : TriGauss.Mat) (Ydot Xdot : Point3) (t : ℝ)
    (hP : HasDerivAt P B t)
    (hY : HasDerivAt Y Ydot t) (hX : HasDerivAt X Xdot t)
    (hpos : (P t).PosDef) :
    HasDerivAt (fun s => TriGauss.normal (P s) (Y s) (X s))
      (TriGauss.normal (P t) (Y t) (X t) *
        gaussianPathSpeed3 (P t) B (Y t) (X t) Ydot Xdot) t := by
  let P₀ : TriGauss.Mat := P t
  let Y₀ : Point3 := Y t
  let X₀ : Point3 := X t
  let d : ℝ → Point3 := fun s => X s - Y s
  have hPmat : TriGauss.HasMatDerivAt P B t := by
    intro i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i)) j
  have hdet := TriGauss.det_hasDerivAt P B t hPmat
  have hdetPos : 0 < P₀.det := by
    dsimp [P₀]
    exact hpos.det_pos
  have hInvMat := TriGauss.inv_hasDerivAt P B t hPmat hpos
  have hInv : HasDerivAt (fun s => (P s)⁻¹)
      (-(P₀⁻¹ * B * P₀⁻¹)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa [P₀] using hInvMat i j
  have hInvMatPath : TriGauss.HasMatDerivAt (fun s => (P s)⁻¹)
      (-(P₀⁻¹ * B * P₀⁻¹)) t := by
    intro i j
    have hrow := (hasDerivAt_pi.mp hInv) i
    exact (hasDerivAt_pi.mp hrow) j
  have hd : HasDerivAt d (Xdot - Ydot) t := by
    dsimp [d]
    exact hX.sub hY
  have hv : HasDerivAt (fun s => (P s)⁻¹ *ᵥ d s)
      ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ d t + P₀⁻¹ *ᵥ (Xdot - Ydot)) t := by
    have h := matVec_path_hasDerivAt (fun s => (P s)⁻¹) d
      (-(P₀⁻¹ * B * P₀⁻¹)) (Xdot - Ydot) t hInvMatPath hd
    simpa [P₀] using h
  have hquad := dot3_path_hasDerivAt d (fun s => (P s)⁻¹ *ᵥ d s)
    (Xdot - Ydot) ((-(P₀⁻¹ * B * P₀⁻¹)) *ᵥ d t + P₀⁻¹ *ᵥ (Xdot - Ydot)) t hd hv
  have hquad' : HasDerivAt
      (fun s => vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s)))
      (gaussianPathQuadraticDot3 P₀ B Y₀ X₀ Ydot Xdot) t := by
    have hfun : (fun s => vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) =
        (fun s => dot3 (d s) ((P s)⁻¹ *ᵥ d s)) := by
      funext s
      simp [d, dot3, vdot]
    have hSym : (P₀⁻¹).IsHermitian := hpos.inv.isHermitian
    have hcross : dot3 (d t) (P₀⁻¹ *ᵥ (Xdot - Ydot)) =
        dot3 (Xdot - Ydot) (P₀⁻¹ *ᵥ d t) := by
      change d t ⬝ᵥ P₀⁻¹ *ᵥ (Xdot-Ydot) =
        (Xdot-Ydot) ⬝ᵥ P₀⁻¹ *ᵥ d t
      exact hSym.isSymm.dotProduct_mulVec_comm
    have hadd : ∀ a b c : Point3, dot3 a (b+c) = dot3 a b + dot3 a c := by
      intro a b c
      simp [dot3, Finset.sum_add_distrib, mul_add]
    have hq : HasDerivAt (fun s => dot3 (d s) ((P s)⁻¹ *ᵥ d s))
        (gaussianPathQuadraticDot3 P₀ B Y₀ X₀ Ydot Xdot) t := by
      apply hquad.congr_deriv
      dsimp [gaussianPathQuadraticDot3, d, P₀, Y₀, X₀]
      rw [hadd, hcross]
      ring
    exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
      (congrFun hfun s).symm)
  have hroot := hdet.sqrt hdetPos.ne'
  have hrootPos : 0 < Real.sqrt P₀.det := Real.sqrt_pos.mpr hdetPos
  have hinvRoot : HasDerivAt (fun s => (Real.sqrt ((P s).det))⁻¹)
      ((Real.sqrt P₀.det)⁻¹ * (-(TriGauss.detSpeed P₀ B / (2 * P₀.det)))) t := by
    have hrootDeriv : HasDerivAt (fun s => Real.sqrt ((P s).det))
        (TriGauss.detSpeed P₀ B / (2 * Real.sqrt P₀.det)) t := by
      exact hroot.congr_deriv (by simp [P₀])
    have hinv := hrootDeriv.inv hrootPos.ne'
    exact hinv.congr_deriv (by
      rw [Real.sq_sqrt hdetPos.le]
      field_simp [hdetPos.ne']
      )
  have hArg : HasDerivAt
      (fun s => -(vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) / 2)
      (-(gaussianPathQuadraticDot3 P₀ B Y₀ X₀ Ydot Xdot) / 2) t :=
    hquad'.neg.div_const 2
  have hExp := hArg.exp
  let C : ℝ := gauss 1 (0 : Point3)
  have hFac : HasDerivAt (fun s => C * (Real.sqrt ((P s).det))⁻¹)
      (C * (Real.sqrt P₀.det)⁻¹ *
        (-(TriGauss.detSpeed P₀ B / (2 * P₀.det)))) t := by
    have hC : HasDerivAt (fun _ : ℝ => C) 0 t := hasDerivAt_const t C
    have h := hC.mul hinvRoot
    exact h.congr_deriv (by ring)
  have hprod := hFac.mul hExp
  have hvalue :
      C * (Real.sqrt P₀.det)⁻¹ *
          (-(TriGauss.detSpeed P₀ B / (2 * P₀.det))) *
          Real.exp (-(vdot (X₀ - Y₀) (P₀⁻¹ *ᵥ (X₀ - Y₀))) / 2) +
        C * (Real.sqrt P₀.det)⁻¹ *
          (Real.exp (-(vdot (X₀ - Y₀) (P₀⁻¹ *ᵥ (X₀ - Y₀))) / 2) *
            (-(gaussianPathQuadraticDot3 P₀ B Y₀ X₀ Ydot Xdot) / 2)) =
      TriGauss.normal P₀ Y₀ X₀ * gaussianPathSpeed3 P₀ B Y₀ X₀ Ydot Xdot := by
    dsimp [TriGauss.normal, gaussianPathSpeed3, C]
    ring
  have hfinal := hprod.congr_deriv hvalue
  have hfun : (fun s => TriGauss.normal (P s) (Y s) (X s)) =
      (fun s => C * (Real.sqrt ((P s).det))⁻¹ *
        Real.exp (-(vdot (X s - Y s) ((P s)⁻¹ *ᵥ (X s - Y s))) / 2)) := by
    funext s
    simp [TriGauss.normal, C, div_eq_mul_inv]
  exact hfinal.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)

theorem gaussianPathSpeed3_spatial {P₀ : TriGauss.Mat} (B : TriGauss.Mat)
    (Y₀ X₀ Ydot Xdot : Point3) :
    gaussianPathSpeed3 P₀ B Y₀ X₀ Ydot Xdot =
      gaussianPathSpeed3 P₀ B Y₀ X₀ Ydot 0 -
        dot3 Xdot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
  dsimp [gaussianPathSpeed3, gaussianPathQuadraticDot3]
  have hlin : dot3 (Xdot-Ydot) (P₀⁻¹ *ᵥ (X₀-Y₀)) =
      dot3 Xdot (P₀⁻¹ *ᵥ (X₀-Y₀)) -
        dot3 Ydot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
    simp [dot3, Finset.sum_sub_distrib, sub_mul]
  have hzero : dot3 (0-Ydot) (P₀⁻¹ *ᵥ (X₀-Y₀)) =
      -dot3 Ydot (P₀⁻¹ *ᵥ (X₀-Y₀)) := by
    simp [dot3]
  rw [hlin]
  rw [hzero]
  ring

def gaussianVelocityScore3 {n : ℕ}
    (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3) (u : ℝ) (i : Fin n) (X : Point3) : ℝ :=
  gaussianPathSpeed3 (Q u i) (Qdot u i) (Y u i) X (Ydot u i) 0

/-- Along the diagonal coordinate chart, the Gaussian component derivative
reduces to its fixed-coordinate parameter score minus the spatial score
paired with the chart velocity. -/
theorem gaussianFamily3_chartPath_hasDerivAt {n : ℕ}
    (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3) (M : Point3) (u₀ : ℝ)
    (i : Fin n) (X : Point3)
    (hQ : HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : (Q u₀ i).PosDef) :
    HasDerivAt
      (fun u => gaussianFamily3 Q Y u i (diagonalChart3 M u₀ u X))
      (gaussianFamily3 Q Y u₀ i X *
        (gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X -
          dot3 (fun k => M k * X k) (gaussianScoreFamily3 Q Y u₀ i X))) u₀ := by
  have hchart : HasDerivAt (fun u => diagonalChart3 M u₀ u X)
      (fun k => M k * X k) u₀ := by
    apply hasDerivAt_pi.mpr
    intro k
    have h := diagonal_factor_hasDerivAt3 (M k) u₀
    simpa [diagonalChart3] using h.mul_const (X k)
  have hraw := gaussian_normal_path_hasDerivAt (fun u => Q u i)
    (fun u => Y u i) (fun u => diagonalChart3 M u₀ u X)
    (Qdot u₀ i) (Ydot u₀ i) (fun k => M k*X k) u₀ hQ hY hchart hpos
  have hshift := gaussianPathSpeed3_spatial (P₀ := Q u₀ i) (Qdot u₀ i) (Y u₀ i) X
    (Ydot u₀ i) (fun k => M k*X k)
  have hspeed : gaussianPathSpeed3 (Q u₀ i) (Qdot u₀ i) (Y u₀ i) X
        (Ydot u₀ i) (fun k => M k*X k) =
      gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X -
        dot3 (fun k => M k*X k) (gaussianScoreFamily3 Q Y u₀ i X) := by
    simpa [gaussianVelocityScore3, gaussianScoreFamily3, TriGauss.score] using hshift
  have hvalue : HasDerivAt
      (fun u => TriGauss.normal (Q u i) (Y u i) (diagonalChart3 M u₀ u X))
      (TriGauss.normal (Q u₀ i) (Y u₀ i) X *
        (gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X -
          dot3 (fun k => M k*X k) (gaussianScoreFamily3 Q Y u₀ i X))) u₀ := by
    apply hraw.congr_deriv
    have hm := congrArg (fun z => TriGauss.normal (Q u₀ i) (Y u₀ i) X * z) hspeed
    simpa [diagonalChart3_base] using hm
  have hfun : (fun u => gaussianFamily3 Q Y u i (diagonalChart3 M u₀ u X)) =
      (fun u => TriGauss.normal (Q u i) (Y u i) (diagonalChart3 M u₀ u X)) := rfl
  simpa [gaussianFamily3] using hvalue.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

/-- The full component density derivative, including the Jacobian of the
diagonal chart. -/
theorem gaussianChartDensity3_hasDerivAt {n : ℕ}
    (Q Qdot : ℝ → Fin n → TriGauss.Mat)
    (Y Ydot : ℝ → Fin n → Point3) (M : Point3) (u₀ : ℝ)
    (i : Fin n) (X : Point3)
    (hQ : HasDerivAt (fun u => Q u i) (Qdot u₀ i) u₀)
    (hY : HasDerivAt (fun u => Y u i) (Ydot u₀ i) u₀)
    (hpos : (Q u₀ i).PosDef) :
    HasDerivAt
      (fun u => chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X)
      (chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X) u₀ := by
  have hJac := diagonalJacobian3_hasDerivAt M u₀
  have hF := gaussianFamily3_chartPath_hasDerivAt Q Qdot Y Ydot M u₀ i X hQ hY hpos
  have hprod := hJac.mul hF
  have hjac0 := diagonalJacobian3_base M u₀
  have hchart0 := diagonalChart3_base M X u₀
  rw [hchart0] at hprod
  have hvalue :
      (∑ k, M k) * gaussianFamily3 Q Y u₀ i X +
        diagonalJacobian3 M u₀ u₀ *
          (gaussianFamily3 Q Y u₀ i X *
            (gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X -
              dot3 (fun k => M k*X k) (gaussianScoreFamily3 Q Y u₀ i X))) =
      chartDensity3 (gaussianFamily3 Q Y) M u₀ u₀ i X *
        correctedSpeed3
          (fun i X => gaussianVelocityScore3 Q Qdot Y Ydot u₀ i X)
          (fun i X => gaussianScoreFamily3 Q Y u₀ i X) M i X := by
    dsimp [chartDensity3, correctedSpeed3, dot3]
    rw [hjac0, hchart0]
    simp only [Fin.sum_univ_succ]
    ring
  have hfinal := hprod.congr_deriv hvalue
  have hfun : (fun u => chartDensity3 (gaussianFamily3 Q Y) M u₀ u i X) =
      fun u => diagonalJacobian3 M u₀ u *
        gaussianFamily3 Q Y u i (diagonalChart3 M u₀ u X) := rfl
  exact hfinal.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrFun hfun u)

/-- Pointwise differentiation of the finite-mixture score representation in
three dimensions.  This isolates the sole posterior derivative input; the
remaining product and finite-sum rules are proved here. -/
theorem scorePointwise3_hasDerivAt_of_components
    {n : ℕ} (w : Fin n → ℝ)
    (R : ℝ → Fin n → Point3 → ℝ)
    (V Vdot : ℝ → Fin n → Point3)
    (S : ℝ → Fin n → Point3 → Point3)
    (T : ℝ → Fin n → Point3 → ℝ)
    (gradT : ℝ → Point3 → Point3) (s : ℝ) (X : Point3)
    (hR : ∀ i, HasDerivAt (fun q => R q i X)
      (R s i X * T s i X) s)
    (hV : ∀ i, HasDerivAt (fun q => V q i) (Vdot s i) s)
    (hP : ∀ j, HasDerivAt
      (fun q => observedNegativeScore3 w (R q) (S q) X j)
      (gradT s X j) s) :
    HasDerivAt (fun q => scorePointwise3 w R V S q X)
      (scoreDerivativePointwise3 w R V Vdot S T gradT s X) s := by
  have hNeg : HasDerivAt (fun q => observedNegativeScore3 w (R q) (S q) X)
      (gradT s X) s := hasDerivAt_pi.mpr hP
  have hDot (i : Fin n) : HasDerivAt
      (fun q => dot3 (V q i) (observedNegativeScore3 w (R q) (S q) X))
      (dot3 (Vdot s i) (observedNegativeScore3 w (R s) (S s) X) +
        dot3 (V s i) (gradT s X)) s :=
    dot3_path_hasDerivAt (fun q => V q i)
      (fun q => observedNegativeScore3 w (R q) (S q) X)
      (Vdot s i) (gradT s X) s (hV i) hNeg
  have hsum : HasDerivAt
      (fun q => ∑ i : Fin n, w i * R q i X *
        dot3 (V q i) (observedNegativeScore3 w (R q) (S q) X))
      (∑ i : Fin n, w i *
        (R s i X * T s i X *
            dot3 (V s i) (observedNegativeScore3 w (R s) (S s) X) +
          R s i X * (dot3 (Vdot s i) (observedNegativeScore3 w (R s) (S s) X) +
            dot3 (V s i) (gradT s X)))) s := by
    apply HasDerivAt.fun_sum
    intro i hi
    convert ((hR i).mul (hDot i)).const_mul (w i) using 1
    · ext q
      simp only [Pi.mul_apply]
      ring
  change HasDerivAt (fun q => ∑ i : Fin n, w i * R q i X *
    dot3 (V q i) (observedNegativeScore3 w (R q) (S q) X)) _ s
  apply hsum.congr_deriv
  unfold scoreDerivativePointwise3
  calc
    (∑ i, w i *
        (R s i X * T s i X *
            dot3 (V s i) (observedNegativeScore3 w (R s) (S s) X) +
          R s i X * (dot3 (Vdot s i) (observedNegativeScore3 w (R s) (S s) X) +
            dot3 (V s i) (gradT s X)))) =
        ∑ i, (w i * R s i X *
            dot3 (Vdot s i) (observedNegativeScore3 w (R s) (S s) X) +
          w i * R s i X * (T s i X *
            dot3 (V s i) (observedNegativeScore3 w (R s) (S s) X)) +
          w i * R s i X * dot3 (V s i) (gradT s X)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, w i * R s i X *
          dot3 (Vdot s i) (observedNegativeScore3 w (R s) (S s) X)) +
        (∑ i, w i * R s i X * (T s i X *
          dot3 (V s i) (observedNegativeScore3 w (R s) (S s) X))) +
        ∑ i, w i * R s i X * dot3 (V s i) (gradT s X) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := rfl

end TriBayes
end
end Landau.Sharp
