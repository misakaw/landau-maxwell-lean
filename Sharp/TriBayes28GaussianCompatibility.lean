module
public import Sharp.TriBayes28PosteriorPath
public import Sharp.TriSpeed28Path
public import Sharp.TriGauss28Moments
public import Sharp.TriGauss28Differential
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace TriBayes

theorem gaussianScore_component_D (P : TriGauss.Mat) (Y X : Point3)
    (i j : Fin 3) :
    D j (fun Z => TriGauss.score P Y Z i) X =
      (P⁻¹ *ᵥ e j) i := by
  have hsm : ContDiff ℝ ∞ (fun Z : Point3 => TriGauss.score P Y Z i) := by
    rw [show (fun Z : Point3 => TriGauss.score P Y Z i) =
        fun Z => ∑ k : Fin 3, P⁻¹ i k * (Z k - Y k) by
          funext Z
          simp [TriGauss.score, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).sub contDiff_const)
  have hline := contDiff_coordinateGradient3 hsm X j
  have hupd (z : ℝ) : Function.update X j z = X + (z-X j) • e j := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp [e]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk, e]
  have hfun : (fun z : ℝ => TriGauss.score P Y (Function.update X j z) i) =
      fun z => TriGauss.score P Y X i + (z-X j) * (P⁻¹ *ᵥ e j) i := by
    funext z
    rw [hupd]
    simp only [TriGauss.score, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hid : HasDerivAt (fun z : ℝ => z-X j) 1 (X j) := by
    simpa using (hasDerivAt_id (X j)).sub_const (X j)
  have hcalc : HasDerivAt
      (fun z : ℝ => TriGauss.score P Y (Function.update X j z) i)
      ((P⁻¹ *ᵥ e j) i) (X j) := by
    rw [hfun]
    have h := (hasDerivAt_const (X j) (TriGauss.score P Y X i)).add
      (hid.mul_const ((P⁻¹ *ᵥ e j) i))
    convert h using 1
    ring
  have hderiv := hline.unique hcalc
  exact hderiv

theorem gaussianScoreQuadratic_D {P B : TriGauss.Mat} (hP : P.PosDef)
    (hB : B.IsSymm) (Y m X : Point3) (j : Fin 3) :
    D j (fun Z => TriGauss.scoreQuadratic P Y m B Z) X =
      ((P⁻¹ *ᵥ m) + P⁻¹ *ᵥ (B *ᵥ TriGauss.score P Y X)) j := by
  let S : Point3 → Point3 := fun Z => TriGauss.score P Y Z
  let BS : Point3 → Point3 := fun Z => B *ᵥ S Z
  have hS (k : Fin 3) : ContDiff ℝ ∞ (fun Z : Point3 => S Z k) := by
    rw [show (fun Z : Point3 => S Z k) =
        fun Z => ∑ l : Fin 3, P⁻¹ k l * (Z l-Y l) by
          funext Z
          simp [S, TriGauss.score, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun l _ => contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) l).sub contDiff_const)
  have hBS (k : Fin 3) : ContDiff ℝ ∞ (fun Z : Point3 => BS Z k) := by
    rw [show (fun Z : Point3 => BS Z k) =
        fun Z => ∑ l : Fin 3, B k l * S Z l by
          funext Z
          simp [BS, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hS l)
  have hSD (k : Fin 3) (Z : Point3) :
      D j (fun W => S W k) Z = (P⁻¹ *ᵥ e j) k := by
    simpa [S] using gaussianScore_component_D P Y Z k j
  have hBSD (k : Fin 3) (Z : Point3) :
      D j (fun W => BS W k) Z = (B *ᵥ (P⁻¹ *ᵥ e j)) k := by
    rw [show (fun W : Point3 => BS W k) =
        fun W => ∑ l : Fin 3, B k l * S W l by
          funext W
          simp [BS, Matrix.mulVec, dotProduct]]
    rw [D_sum j Z Finset.univ (fun l W => B k l * S W l)
      (fun l _ => contDiff_const.mul (hS l))]
    simp_rw [D_mul j Z contDiff_const (hS _), D_const]
    simp_rw [hSD]
    simp only [zero_mul, zero_add]
    rfl
  have hlinear : D j (fun Z => vdot (S Z) m) X = (P⁻¹ *ᵥ m) j := by
    rw [show (fun Z : Point3 => vdot (S Z) m) =
        fun Z => ∑ k : Fin 3, S Z k * m k by
          funext Z
          simp [vdot]]
    rw [D_sum j X Finset.univ (fun k Z => S Z k * m k)
      (fun k _ => (hS k).mul contDiff_const)]
    simp_rw [D_mul j X (hS _) contDiff_const, D_const, hSD]
    simp only [mul_zero, add_zero]
    calc
      (∑ k : Fin 3, (P⁻¹ *ᵥ e j) k * m k) =
          dotProduct (P⁻¹ *ᵥ e j) m := rfl
      _ = dotProduct m (P⁻¹ *ᵥ e j) := dotProduct_comm _ _
      _ = dotProduct (e j) (P⁻¹ *ᵥ m) :=
        hP.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      _ = (P⁻¹ *ᵥ m) j := by simp [dotProduct, e]
  have hquad : D j (fun Z => vdot (S Z) (B *ᵥ S Z)) X =
      2 * ((P⁻¹ * B) *ᵥ S X) j := by
    rw [show (fun Z : Point3 => vdot (S Z) (B *ᵥ S Z)) =
        fun Z => ∑ k : Fin 3, S Z k * BS Z k by
          funext Z
          simp [BS, vdot]]
    rw [D_sum j X Finset.univ (fun k Z => S Z k * BS Z k)
      (fun k _ => (hS k).mul (hBS k))]
    simp_rw [D_mul j X (hS _) (hBS _), hSD, hBSD]
    have hPinv := hP.inv.isHermitian.isSymm
    have hfirst :
        (∑ k : Fin 3, (P⁻¹ *ᵥ e j) k * (B *ᵥ S X) k) =
          ((P⁻¹ * B) *ᵥ S X) j := by
      calc
        _ = dotProduct (P⁻¹ *ᵥ e j) (B *ᵥ S X) := rfl
        _ = dotProduct (B *ᵥ S X) (P⁻¹ *ᵥ e j) := dotProduct_comm _ _
        _ = dotProduct (e j) (P⁻¹ *ᵥ (B *ᵥ S X)) := by
          exact hPinv.dotProduct_mulVec_comm (x := B *ᵥ S X) (y := e j)
        _ = dotProduct (P⁻¹ *ᵥ (B *ᵥ S X)) (e j) := dotProduct_comm _ _
        _ = ((P⁻¹ * B) *ᵥ S X) j := by
          rw [Matrix.mulVec_mulVec]
          simp [dotProduct, e]
    have hsecond :
        (∑ k : Fin 3, S X k * (B *ᵥ (P⁻¹ *ᵥ e j)) k) =
          ((P⁻¹ * B) *ᵥ S X) j := by
      calc
        _ = dotProduct (S X) (B *ᵥ (P⁻¹ *ᵥ e j)) := rfl
        _ = dotProduct (P⁻¹ *ᵥ e j) (B *ᵥ S X) := by
          exact hB.dotProduct_mulVec_comm (x := S X) (y := P⁻¹ *ᵥ e j)
        _ = dotProduct (B *ᵥ S X) (P⁻¹ *ᵥ e j) := dotProduct_comm _ _
        _ = dotProduct (e j) (P⁻¹ *ᵥ (B *ᵥ S X)) := by
          exact hPinv.dotProduct_mulVec_comm (x := B *ᵥ S X) (y := e j)
        _ = dotProduct (P⁻¹ *ᵥ (B *ᵥ S X)) (e j) := dotProduct_comm _ _
        _ = ((P⁻¹ * B) *ᵥ S X) j := by
          rw [Matrix.mulVec_mulVec]
          simp [dotProduct, e]
    dsimp [BS]
    rw [Finset.sum_add_distrib]
    rw [hfirst, hsecond]
    ring
  have hfun : (fun Z : Point3 => TriGauss.scoreQuadratic P Y m B Z) =
      fun Z => vdot (S Z) m +
        (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B)) / 2 := by
    funext Z
    rfl
  rw [hfun]
  rw [D_add j X (by
      have : ContDiff ℝ ∞ (fun Z : Point3 => vdot (S Z) m) := by
        exact ContDiff.sum fun k _ => (hS k).mul contDiff_const
      exact this) (by
      have hq : ContDiff ℝ ∞ (fun Z : Point3 => vdot (S Z) (B *ᵥ S Z)) := by
        exact ContDiff.sum fun k _ => (hS k).mul (hBS k)
      exact (hq.sub contDiff_const).div_const 2)]
  rw [hlinear]
  have hqD : D j (fun Z => (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B))/2) X =
      ((P⁻¹ * B) *ᵥ S X) j := by
    have hqSmooth : ContDiff ℝ ∞ (fun Z : Point3 => vdot (S Z) (B *ᵥ S Z)) :=
      ContDiff.sum fun k _ => (hS k).mul (hBS k)
    have hconst : ContDiff ℝ ∞ (fun _ : Point3 => Matrix.trace (P⁻¹ * B)) :=
      contDiff_const
    rw [show (fun Z : Point3 =>
        (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B))/2) =
        fun Z => (1/2 : ℝ) *
          (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B)) by
          funext Z
          ring]
    rw [D_mul j X contDiff_const (hqSmooth.sub hconst), D_const]
    simp only [zero_mul, zero_add]
    rw [D_sub j X hqSmooth hconst, D_const, hquad]
    ring
  rw [hqD]
  rw [Matrix.mulVec_mulVec]
  rfl

def gaussianFamilyPathSpeed3 {n : ℕ}
    (Q : ℝ → Fin n → TriGauss.Mat) (Y : ℝ → Fin n → Point3)
    (B : Fin n → TriGauss.Mat) (m : Fin n → Point3)
    (u : ℝ) (i : Fin n) (X : Point3) : ℝ :=
  TriGauss.scoreQuadratic (Q u i) (Y u i) (m i) (B i) X

/-- For a finite mixture of smooth Gaussian components, the observed score's
time derivative is the spatial derivative of the posterior component speed.
Only positive definiteness at the base parameter is needed for this pointwise
identity; mixture domination is handled separately by `Bayes.differentiate3`. -/
theorem gaussianObservedScore_hasDerivAt3 {n : ℕ}
    (w : Fin n → ℝ) (Q : ℝ → Fin n → TriGauss.Mat)
    (Y : ℝ → Fin n → Point3) (B : Fin n → TriGauss.Mat)
    (m : Fin n → Point3) (s : ℝ) (X : Point3) (j : Fin 3)
    (hreg : Regular w
      (fun i Z => TriGauss.normal (Q s i) (Y s i) Z)
      (fun i Z => TriGauss.score (Q s i) (Y s i) Z)
      (fun i Z => gaussianFamilyPathSpeed3 Q Y B m s i Z))
    (hQ : ∀ i, TriGauss.HasMatDerivAt (fun u => Q u i) (B i) s)
    (hY : ∀ i j, HasDerivAt (fun u => Y u i j) (m i j) s)
    (hpos : ∀ i, (Q s i).PosDef)
    (hB : ∀ i, (B i).IsSymm) :
    HasDerivAt
      (fun u => observedNegativeScore3 w
        (fun i Z => TriGauss.normal (Q u i) (Y u i) Z)
        (fun i Z => TriGauss.score (Q u i) (Y u i) Z) X j)
      (D j (AngleMix.posterior w
        (fun i Z => TriGauss.normal (Q s i) (Y s i) Z)
        (fun i Z => gaussianFamilyPathSpeed3 Q Y B m s i Z)) X) s := by
  apply observedNegativeScore3_hasDerivAt_of_compatibility
    (w := w)
    (R := fun u i Z => TriGauss.normal (Q u i) (Y u i) Z)
    (S := fun u i Z => TriGauss.score (Q u i) (Y u i) Z)
    (T := gaussianFamilyPathSpeed3 Q Y B m)
    (s := s) (X := X) (j := j) hreg
  · exact (hreg.pos X).pos.ne'
  · intro i
    have hmean : TriGauss.HasPointDerivAt (fun u => Y u i) (m i) s := hY i
    have hraw := TriGauss.normal_hasDerivAt (fun u => Q u i) (fun u => Y u i)
      (B i) (m i) X s (hQ i) hmean (hpos i)
    have hcomm := TriGauss.vdot_comm (m i) (TriGauss.score (Q s i) (Y s i) X)
    have hvalue :
        TriGauss.normal (Q s i) (Y s i) X *
          (vdot (m i) (TriGauss.score (Q s i) (Y s i) X) +
            (vdot (TriGauss.score (Q s i) (Y s i) X)
                (B i *ᵥ TriGauss.score (Q s i) (Y s i) X) -
              Matrix.trace ((Q s i)⁻¹ * B i)) / 2) =
        TriGauss.normal (Q s i) (Y s i) X *
          gaussianFamilyPathSpeed3 Q Y B m s i X := by
      simp [gaussianFamilyPathSpeed3, TriGauss.scoreQuadratic, hcomm]
    exact hraw.congr_deriv hvalue
  · intro i
    have hmean : TriGauss.HasPointDerivAt (fun u => Y u i) (m i) s := hY i
    have hraw := TriGauss.score_hasDerivAt (fun u => Q u i) (fun u => Y u i)
      (B i) (m i) X s (hQ i) hmean (hpos i)
    have hgrad := gaussianScoreQuadratic_D (hpos i) (hB i)
      (Y s i) (m i) X j
    have hvalue :
        (-((Q s i)⁻¹ *ᵥ (B i *ᵥ TriGauss.score (Q s i) (Y s i) X)) -
          (Q s i)⁻¹ *ᵥ (m i)) j =
        -D j (fun Z => TriGauss.scoreQuadratic (Q s i) (Y s i) (m i) (B i) Z) X := by
      rw [hgrad]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    have hcomponent := (hraw j).congr_deriv hvalue
    exact hcomponent

end TriBayes
end
end Landau.Sharp
