module
public import Sharp.TriSpeed28Det
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace TriGauss

def HasPointDerivAt (Y : ℝ → Point) (m : Point) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => Y s i) (m i) t

theorem mulVecPoint_hasDerivAt (M : ℝ → Mat) (z : ℝ → Point)
    (B : Mat) (w : Point) (t : ℝ)
    (hM : HasMatDerivAt M B t) (hz : HasPointDerivAt z w t) :
    HasPointDerivAt (fun s => M s *ᵥ z s) (B *ᵥ z t + M t *ᵥ w) t := by
  intro i
  have h0 := (hM i 0).mul (hz 0)
  have h1 := (hM i 1).mul (hz 1)
  have h2 := (hM i 2).mul (hz 2)
  have hraw := (h0.add h1).add h2
  have hfun : (fun s => (M s *ᵥ z s) i) =
      fun s => M s i 0 * z s 0 + M s i 1 * z s 1 + M s i 2 * z s 2 := by
    funext s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hderiv :
      (B i 0 * z t 0 + M t i 0 * w 0 +
        (B i 1 * z t 1 + M t i 1 * w 1) +
        (B i 2 * z t 2 + M t i 2 * w 2)) = (B *ᵥ z t + M t *ᵥ w) i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  exact (hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)).congr_deriv hderiv

theorem vdotPath_hasDerivAt (x y : ℝ → Point) (u v : Point) (t : ℝ)
    (hx : HasPointDerivAt x u t) (hy : HasPointDerivAt y v t) :
    HasDerivAt (fun s => vdot (x s) (y s))
      (vdot u (y t) + vdot (x t) v) t := by
  have h0 := (hx 0).mul (hy 0)
  have h1 := (hx 1).mul (hy 1)
  have h2 := (hx 2).mul (hy 2)
  have hraw := (h0.add h1).add h2
  have hfun : (fun s => vdot (x s) (y s)) =
      fun s => x s 0 * y s 0 + x s 1 * y s 1 + x s 2 * y s 2 := by
    funext s
    simp [vdot, Fin.sum_univ_succ]
    ring
  have hderiv :
      (u 0 * y t 0 + x t 0 * v 0 +
        (u 1 * y t 1 + x t 1 * v 1) +
        (u 2 * y t 2 + x t 2 * v 2)) = vdot u (y t) + vdot (x t) v := by
    simp [vdot, Fin.sum_univ_succ]
    ring
  exact (hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)).congr_deriv hderiv

theorem vdot_comm (x y : Point) : vdot x y = vdot y x := by
  unfold vdot
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem vdot_add_right (x y z : Point) :
    vdot x (y + z) = vdot x y + vdot x z := by
  unfold vdot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.add_apply]
  ring

theorem vdot_neg_right (x y : Point) : vdot x (-y) = -vdot x y := by
  unfold vdot
  calc
    (∑ i, x i * (-y i)) = ∑ i, -(x i * y i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = -∑ i, x i * y i := by rw [Finset.sum_neg_distrib]

theorem subFixedPoint_hasDerivAt (Y : ℝ → Point) (m X : Point) (t : ℝ)
    (hY : HasPointDerivAt Y m t) :
    HasPointDerivAt (fun s => X - Y s) (-m) t := by
  intro i
  have hraw := (hasDerivAt_const t (X i)).sub (hY i)
  have hfun : (fun s => (X - Y s) i) = fun s => X i - Y s i := by
    funext s
    rfl
  have h := hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hfun s)
  simpa using h

theorem score_hasDerivAt_raw (P : ℝ → Mat) (Y : ℝ → Point)
    (B : Mat) (m X : Point) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hY : HasPointDerivAt Y m t)
    (hpos : (P t).PosDef) :
    HasPointDerivAt (fun s => score (P s) (Y s) X)
      (-( (P t)⁻¹ * B * (P t)⁻¹) *ᵥ (X - Y t) + (P t)⁻¹ *ᵥ (-m)) t := by
  have hInv := inv_hasDerivAt P B t hP hpos
  have hDisp := subFixedPoint_hasDerivAt Y m X t hY
  have hScore := mulVecPoint_hasDerivAt (fun s => (P s)⁻¹) (fun s => X - Y s)
    (-((P t)⁻¹ * B * (P t)⁻¹)) (-m) t hInv hDisp
  have hfun : (fun s => (P s)⁻¹ *ᵥ (X - Y s)) =
      fun s => score (P s) (Y s) X := by
    funext s
    rfl
  intro i
  have hi := hScore i
  exact hi.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun (congrFun hfun s) i)

theorem score_hasDerivAt (P : ℝ → Mat) (Y : ℝ → Point)
    (B : Mat) (m X : Point) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hY : HasPointDerivAt Y m t)
    (hpos : (P t).PosDef) :
    HasPointDerivAt (fun s => score (P s) (Y s) X)
      (-( (P t)⁻¹ *ᵥ (B *ᵥ (score (P t) (Y t) X))) -
        (P t)⁻¹ *ᵥ m) t := by
  have hraw := score_hasDerivAt_raw P Y B m X t hP hY hpos
  intro i
  have hi := hraw i
  have hmove : ((P t)⁻¹ * B * (P t)⁻¹) *ᵥ (X - Y t) =
      (P t)⁻¹ *ᵥ (B *ᵥ (score (P t) (Y t) X)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hmean : (P t)⁻¹ *ᵥ (-m) = -((P t)⁻¹ *ᵥ m) :=
    Matrix.mulVec_neg m (P t)⁻¹
  have hderiv :
      (-( (P t)⁻¹ * B * (P t)⁻¹)) *ᵥ (X - Y t) + (P t)⁻¹ *ᵥ (-m) =
        -((P t)⁻¹ *ᵥ (B *ᵥ (score (P t) (Y t) X))) - (P t)⁻¹ *ᵥ m := by
    rw [Matrix.neg_mulVec, hmove, hmean]
    simp [sub_eq_add_neg]
  exact hi.congr_deriv (congrFun hderiv i)

theorem vdot_inv_mulVec_comm (A : Mat) (hA : A.PosDef) (x y : Point) :
    vdot x (A⁻¹ *ᵥ y) = vdot (A⁻¹ *ᵥ x) y := by
  change x ⬝ᵥ A⁻¹ *ᵥ y = (A⁻¹ *ᵥ x) ⬝ᵥ y
  calc
    x ⬝ᵥ A⁻¹ *ᵥ y = y ⬝ᵥ A⁻¹ *ᵥ x :=
      hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm
    _ = A⁻¹ *ᵥ x ⬝ᵥ y := dotProduct_comm _ _

theorem vdot_invB_quadratic (A B : Mat) (hA : A.PosDef) (x : Point) :
    vdot x ((A⁻¹ * B * A⁻¹) *ᵥ x) =
      vdot (A⁻¹ *ᵥ x) (B *ᵥ (A⁻¹ *ᵥ x)) := by
  calc
    vdot x ((A⁻¹ * B * A⁻¹) *ᵥ x) =
        vdot x (A⁻¹ *ᵥ (B *ᵥ (A⁻¹ *ᵥ x))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = vdot (A⁻¹ *ᵥ x) (B *ᵥ (A⁻¹ *ᵥ x)) :=
      vdot_inv_mulVec_comm A hA x (B *ᵥ (A⁻¹ *ᵥ x))

theorem precisionQuadratic_hasDerivAt (P : ℝ → Mat) (Y : ℝ → Point)
    (B : Mat) (m X : Point) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hY : HasPointDerivAt Y m t)
    (hpos : (P t).PosDef) :
    HasDerivAt (fun s => vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s)))
      (-(vdot (score (P t) (Y t) X) (B *ᵥ (score (P t) (Y t) X))) -
        2 * vdot m (score (P t) (Y t) X)) t := by
  let z : ℝ → Point := fun s => X - Y s
  let S : ℝ → Point := fun s => score (P s) (Y s) X
  let A : Mat := P t
  let z₀ : Point := X - Y t
  let S₀ : Point := score A (Y t) X
  have hz : HasPointDerivAt z (-m) t := by
    intro i
    have hh := subFixedPoint_hasDerivAt Y m X t hY i
    simpa [z] using hh
  have hSraw := score_hasDerivAt_raw P Y B m X t hP hY hpos
  have hS : HasPointDerivAt S
      (-(A⁻¹ * B * A⁻¹) *ᵥ z₀ + A⁻¹ *ᵥ (-m)) t := by
    intro i
    have hi := hSraw i
    have hfun : (fun s => S s i) = (fun s => score (P s) (Y s) X i) := by
      rfl
    have h' := hi.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrFun hfun s)
    simpa [S, A, z₀] using h'
  have hQ := vdotPath_hasDerivAt z S (-m)
    (-(A⁻¹ * B * A⁻¹) *ᵥ z₀ + A⁻¹ *ᵥ (-m)) t hz hS
  have hQfun : (fun s => vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) =
      fun s => vdot (z s) (S s) := by
    funext s
    rfl
  have hQ' := hQ.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hQfun s)
  have hquad : vdot z₀ ((A⁻¹ * B * A⁻¹) *ᵥ z₀) =
      vdot S₀ (B *ᵥ S₀) := by
    simpa [S₀, score] using vdot_invB_quadratic A B hpos z₀
  have hcross : vdot z₀ (A⁻¹ *ᵥ m) = vdot S₀ m := by
    simpa [S₀, score] using vdot_inv_mulVec_comm A hpos z₀ m
  have hcomm : vdot m S₀ = vdot S₀ m := by
    exact vdot_comm m S₀
  have hvalue :
      vdot (-m) S₀ + vdot z₀
        (-(A⁻¹ * B * A⁻¹) *ᵥ z₀ + A⁻¹ *ᵥ (-m)) =
          -(vdot S₀ (B *ᵥ S₀)) - 2 * vdot m S₀ := by
    rw [show vdot (-m) S₀ = -vdot m S₀ by simp [vdot]]
    rw [show vdot z₀
        (-(A⁻¹ * B * A⁻¹) *ᵥ z₀ + A⁻¹ *ᵥ (-m)) =
          -vdot z₀ ((A⁻¹ * B * A⁻¹) *ᵥ z₀) - vdot z₀ (A⁻¹ *ᵥ m) by
            have hneg : A⁻¹ *ᵥ (-m) = -(A⁻¹ *ᵥ m) := by
              exact Matrix.mulVec_neg m A⁻¹
            have hmatneg : (-(A⁻¹ * B * A⁻¹)) *ᵥ z₀ =
                -((A⁻¹ * B * A⁻¹) *ᵥ z₀) :=
              Matrix.neg_mulVec z₀ (A⁻¹ * B * A⁻¹)
            rw [hneg, hmatneg, vdot_add_right, vdot_neg_right, vdot_neg_right]
            ring]
    rw [hquad, hcross, hcomm]
    ring
  exact hQ'.congr_deriv hvalue

/-- The three-dimensional nondegenerate Gaussian density has the expected
logarithmic path derivative for simultaneous motion of its mean and covariance. -/
theorem normal_hasDerivAt (P : ℝ → Mat) (Y : ℝ → Point)
    (B : Mat) (m X : Point) (t : ℝ)
    (hP : HasMatDerivAt P B t) (hY : HasPointDerivAt Y m t)
    (hpos : (P t).PosDef) :
    HasDerivAt (fun s => normal (P s) (Y s) X)
      (normal (P t) (Y t) X *
        (vdot m (score (P t) (Y t) X) +
          (vdot (score (P t) (Y t) X) (B *ᵥ (score (P t) (Y t) X)) -
            Matrix.trace ((P t)⁻¹ * B)) / 2)) t := by
  let A : Mat := P t
  let S₀ : Point := score A (Y t) X
  let qD : ℝ := -vdot S₀ (B *ᵥ S₀) - 2 * vdot m S₀
  let dD : ℝ := detSpeed A B
  let K : ℝ := gauss 1 (0 : Point)
  have hdet := det_hasDerivAt P B t hP
  have hdetne : A.det ≠ 0 := by
    dsimp [A]
    exact hpos.det_pos.ne'
  have htrace : dD / A.det = Matrix.trace (A⁻¹ * B) := by
    dsimp [dD]
    rw [detSpeed_eq_det_trace_inv A B hdetne]
    field_simp [hdetne]
  have hroot := hdet.sqrt hdetne
  have hsqrt : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr (by
    dsimp [A]
    exact hpos.det_pos)
  have hinvRoot : HasDerivAt (fun s => (Real.sqrt ((P s).det))⁻¹)
      ((Real.sqrt A.det)⁻¹ * (-(dD / (2 * A.det)))) t := by
    have hroot' : HasDerivAt (fun s => Real.sqrt ((P s).det))
        (dD / (2 * Real.sqrt A.det)) t := by
      exact hroot.congr_deriv (by dsimp [dD, A])
    have hinv := hroot'.inv hsqrt.ne'
    exact hinv.congr_deriv (by
      rw [Real.sq_sqrt (le_of_lt (by simpa [A] using hpos.det_pos))]
      field_simp [hdetne, A]
      ring)
  have hQ := precisionQuadratic_hasDerivAt P Y B m X t hP hY hpos
  have hQ' : HasDerivAt
      (fun s => vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) qD t := by
    have hv : -(vdot (score (P t) (Y t) X) (B *ᵥ (score (P t) (Y t) X))) -
        2 * vdot m (score (P t) (Y t) X) = qD := by
      dsimp [qD, S₀, A]
    exact hQ.congr_deriv hv
  have hArg : HasDerivAt
      (fun s => -(vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) / 2)
      (-(qD / 2)) t := by
    have h := hQ'.const_mul (-(1 / 2 : ℝ))
    have hfun : (fun s => -(vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) / 2) =
        fun s => (-(1 / 2 : ℝ)) * vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s)) := by
      funext s
      ring
    have h' := h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrFun hfun s)
    exact h'.congr_deriv (by ring)
  have hexp : HasDerivAt
      (fun s => Real.exp (-(vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) / 2))
      (Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2) * (-(qD / 2))) t := by
    simpa [A] using hArg.exp
  have hfactor := hinvRoot.mul hexp
  have hcoef : -(dD / (2 * A.det)) - qD / 2 =
      vdot m S₀ + (vdot S₀ (B *ᵥ S₀) - Matrix.trace (A⁻¹ * B)) / 2 := by
    rw [show dD / (2 * A.det) = (dD / A.det) / 2 by field_simp [hdetne]]
    rw [htrace]
    dsimp [qD]
    ring
  have hfactorValue :
      (Real.sqrt A.det)⁻¹ * (-(dD / (2 * A.det))) *
          Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2) +
        (Real.sqrt A.det)⁻¹ *
          (Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2) * (-(qD / 2))) =
        ((Real.sqrt A.det)⁻¹ *
          Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2)) *
          (vdot m S₀ + (vdot S₀ (B *ᵥ S₀) - Matrix.trace (A⁻¹ * B)) / 2) := by
    rw [← hcoef]
    ring
  have hfactor' := hfactor.congr_deriv hfactorValue
  have hK : HasDerivAt (fun _ : ℝ => K) 0 t := hasDerivAt_const t K
  have hprod := hK.mul hfactor'
  have hfun : (fun s => K * ((Real.sqrt ((P s).det))⁻¹ *
      Real.exp (-(vdot (X - Y s) ((P s)⁻¹ *ᵥ (X - Y s))) / 2))) =
      fun s => normal (P s) (Y s) X := by
    funext s
    simp [normal, K, div_eq_mul_inv, Matrix.inv_def, Ring.inverse_eq_inv]
    ring
  have hprod' := hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (congrFun hfun s).symm)
  have hfinalValue :
      0 * ((Real.sqrt A.det)⁻¹ *
          Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2)) +
        K * (((Real.sqrt A.det)⁻¹ *
          Real.exp (-(vdot (X - Y t) (A⁻¹ *ᵥ (X - Y t))) / 2)) *
          (vdot m S₀ + (vdot S₀ (B *ᵥ S₀) - Matrix.trace (A⁻¹ * B)) / 2)) =
        normal (P t) (Y t) X *
          (vdot m (score (P t) (Y t) X) +
            (vdot (score (P t) (Y t) X) (B *ᵥ (score (P t) (Y t) X)) -
              Matrix.trace ((P t)⁻¹ * B)) / 2) := by
    dsimp [normal, A, S₀, K]
    ring
  exact hprod'.congr_deriv hfinalValue

end TriGauss
end
end Landau.Sharp
