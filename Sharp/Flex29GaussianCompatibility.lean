module
public import Sharp.Flex29PosteriorPath
public import Sharp.Flex29Path
public import Sharp.Flex29Moments
public import Sharp.Flex29Density
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

theorem gaussianScore_component_D (P : Mat d) (Y X : Space d)
    (i j : Fin d) :
    D j (fun Z => Flex.score P Y Z i) X =
      (P⁻¹ *ᵥ e j) i := by
  have hsm : ContDiff ℝ ∞ (fun Z : Space d => Flex.score P Y Z i) := by
    rw [show (fun Z : Space d => Flex.score P Y Z i) =
        fun Z => ∑ k : Fin d, P⁻¹ i k * (Z k - Y k) by
          funext Z
          simp [Flex.score, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin d => ℝ) k).sub contDiff_const)
  have hline := contDiff_coordinateGradientD hsm X j
  have hupd (z : ℝ) : Function.update X j z = X + (z-X j) • e j := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp [e]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk, e]
  have hfun : (fun z : ℝ => Flex.score P Y (Function.update X j z) i) =
      fun z => Flex.score P Y X i + (z-X j) * (P⁻¹ *ᵥ e j) i := by
    funext z
    rw [hupd]
    simp only [Flex.score, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hid : HasDerivAt (fun z : ℝ => z-X j) 1 (X j) := by
    simpa using (hasDerivAt_id (X j)).sub_const (X j)
  have hcalc : HasDerivAt
      (fun z : ℝ => Flex.score P Y (Function.update X j z) i)
      ((P⁻¹ *ᵥ e j) i) (X j) := by
    rw [hfun]
    have h := (hasDerivAt_const (X j) (Flex.score P Y X i)).add
      (hid.mul_const ((P⁻¹ *ᵥ e j) i))
    convert h using 1
    ring
  have hderiv := hline.unique hcalc
  exact hderiv

theorem gaussianScoreQuadratic_D {P B : Mat d} (hP : P.PosDef)
    (hB : B.IsSymm) (Y m X : Space d) (j : Fin d) :
    D j (fun Z => Flex.scoreQuadratic P Y m B Z) X =
      ((P⁻¹ *ᵥ m) + P⁻¹ *ᵥ (B *ᵥ Flex.score P Y X)) j := by
  let S : Space d → Space d := fun Z => Flex.score P Y Z
  let BS : Space d → Space d := fun Z => B *ᵥ S Z
  have hS (k : Fin d) : ContDiff ℝ ∞ (fun Z : Space d => S Z k) := by
    rw [show (fun Z : Space d => S Z k) =
        fun Z => ∑ l : Fin d, P⁻¹ k l * (Z l-Y l) by
          funext Z
          simp [S, Flex.score, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun l _ => contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin d => ℝ) l).sub contDiff_const)
  have hBS (k : Fin d) : ContDiff ℝ ∞ (fun Z : Space d => BS Z k) := by
    rw [show (fun Z : Space d => BS Z k) =
        fun Z => ∑ l : Fin d, B k l * S Z l by
          funext Z
          simp [BS, Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hS l)
  have hSD (k : Fin d) (Z : Space d) :
      D j (fun W => S W k) Z = (P⁻¹ *ᵥ e j) k := by
    simpa [S] using gaussianScore_component_D P Y Z k j
  have hBSD (k : Fin d) (Z : Space d) :
      D j (fun W => BS W k) Z = (B *ᵥ (P⁻¹ *ᵥ e j)) k := by
    rw [show (fun W : Space d => BS W k) =
        fun W => ∑ l : Fin d, B k l * S W l by
          funext W
          simp [BS, Matrix.mulVec, dotProduct]]
    rw [D_sum j Z Finset.univ (fun l W => B k l * S W l)
      (fun l _ => contDiff_const.mul (hS l))]
    simp_rw [D_mul j Z contDiff_const (hS _), D_const]
    simp_rw [hSD]
    simp only [zero_mul, zero_add]
    rfl
  have hlinear : D j (fun Z => vdot (S Z) m) X = (P⁻¹ *ᵥ m) j := by
    rw [show (fun Z : Space d => vdot (S Z) m) =
        fun Z => ∑ k : Fin d, S Z k * m k by
          funext Z
          simp [vdot]]
    rw [D_sum j X Finset.univ (fun k Z => S Z k * m k)
      (fun k _ => (hS k).mul contDiff_const)]
    simp_rw [D_mul j X (hS _) contDiff_const, D_const, hSD]
    simp only [mul_zero, add_zero]
    calc
      (∑ k : Fin d, (P⁻¹ *ᵥ e j) k * m k) =
          dotProduct (P⁻¹ *ᵥ e j) m := rfl
      _ = dotProduct m (P⁻¹ *ᵥ e j) := dotProduct_comm _ _
      _ = dotProduct (e j) (P⁻¹ *ᵥ m) :=
        hP.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      _ = (P⁻¹ *ᵥ m) j := by simp [dotProduct, e]
  have hquad : D j (fun Z => vdot (S Z) (B *ᵥ S Z)) X =
      2 * ((P⁻¹ * B) *ᵥ S X) j := by
    rw [show (fun Z : Space d => vdot (S Z) (B *ᵥ S Z)) =
        fun Z => ∑ k : Fin d, S Z k * BS Z k by
          funext Z
          simp [BS, vdot]]
    rw [D_sum j X Finset.univ (fun k Z => S Z k * BS Z k)
      (fun k _ => (hS k).mul (hBS k))]
    simp_rw [D_mul j X (hS _) (hBS _), hSD, hBSD]
    have hPinv := hP.inv.isHermitian.isSymm
    have hfirst :
        (∑ k : Fin d, (P⁻¹ *ᵥ e j) k * (B *ᵥ S X) k) =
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
        (∑ k : Fin d, S X k * (B *ᵥ (P⁻¹ *ᵥ e j)) k) =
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
  have hfun : (fun Z : Space d => Flex.scoreQuadratic P Y m B Z) =
      fun Z => vdot (S Z) m +
        (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B)) / 2 := by
    funext Z
    rfl
  rw [hfun]
  rw [D_add j X (by
      have : ContDiff ℝ ∞ (fun Z : Space d => vdot (S Z) m) := by
        exact ContDiff.sum fun k _ => (hS k).mul contDiff_const
      exact this) (by
      have hq : ContDiff ℝ ∞ (fun Z : Space d => vdot (S Z) (B *ᵥ S Z)) := by
        exact ContDiff.sum fun k _ => (hS k).mul (hBS k)
      exact (hq.sub contDiff_const).div_const 2)]
  rw [hlinear]
  have hqD : D j (fun Z => (vdot (S Z) (B *ᵥ S Z) - Matrix.trace (P⁻¹ * B))/2) X =
      ((P⁻¹ * B) *ᵥ S X) j := by
    have hqSmooth : ContDiff ℝ ∞ (fun Z : Space d => vdot (S Z) (B *ᵥ S Z)) :=
      ContDiff.sum fun k _ => (hS k).mul (hBS k)
    have hconst : ContDiff ℝ ∞ (fun _ : Space d => Matrix.trace (P⁻¹ * B)) :=
      contDiff_const
    rw [show (fun Z : Space d =>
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

def gaussianFamilyPathSpeedD {n : ℕ}
    (Q : ℝ → Fin n → (Mat d)) (Y : ℝ → Fin n → Space d)
    (B : Fin n → (Mat d)) (m : Fin n → Space d)
    (u : ℝ) (i : Fin n) (X : Space d) : ℝ :=
  Flex.scoreQuadratic (Q u i) (Y u i) (m i) (B i) X

/-- For a finite mixture of smooth Gaussian components, the observed score's
time derivative is the spatial derivative of the posterior component speed.
Only positive definiteness at the base parameter is needed for this pointwise
identity; mixture domination is handled separately by `Bayes.differentiateD`. -/
theorem gaussianObservedScore_hasDerivAtD {n : ℕ}
    (w : Fin n → ℝ) (Q : ℝ → Fin n → (Mat d))
    (Y : ℝ → Fin n → Space d) (B : Fin n → (Mat d))
    (m : Fin n → Space d) (s : ℝ) (X : Space d) (j : Fin d)
    (hreg : Regular w
      (fun i Z => Flex.normal (Q s i) (Y s i) Z)
      (fun i Z => Flex.score (Q s i) (Y s i) Z)
      (fun i Z => gaussianFamilyPathSpeedD Q Y B m s i Z))
    (hQ : ∀ i, Flex.HasMatDerivAt (fun u => Q u i) (B i) s)
    (hY : ∀ i j, HasDerivAt (fun u => Y u i j) (m i j) s)
    (hpos : ∀ i, (Q s i).PosDef)
    (hB : ∀ i, (B i).IsSymm) :
    HasDerivAt
      (fun u => observedNegativeScoreD w
        (fun i Z => Flex.normal (Q u i) (Y u i) Z)
        (fun i Z => Flex.score (Q u i) (Y u i) Z) X j)
      (D j (AngleMix.posterior w
        (fun i Z => Flex.normal (Q s i) (Y s i) Z)
        (fun i Z => gaussianFamilyPathSpeedD Q Y B m s i Z)) X) s := by
  apply observedNegativeScore3_hasDerivAt_of_compatibility
    (w := w)
    (R := fun u i Z => Flex.normal (Q u i) (Y u i) Z)
    (S := fun u i Z => Flex.score (Q u i) (Y u i) Z)
    (T := gaussianFamilyPathSpeedD Q Y B m)
    (s := s) (X := X) (j := j) hreg
  · exact (hreg.pos X).pos.ne'
  · intro i
    have hmean : Flex.HasPointDerivAt (fun u => Y u i) (m i) s := hY i
    have hraw := Flex.normal_hasDerivAt (fun u => Q u i) (fun u => Y u i)
      (B i) (m i) X s (hQ i) hmean (hpos i)
    have hcomm := Flex.vdot_comm (m i) (Flex.score (Q s i) (Y s i) X)
    have hvalue :
        Flex.normal (Q s i) (Y s i) X *
          (vdot (m i) (Flex.score (Q s i) (Y s i) X) +
            (vdot (Flex.score (Q s i) (Y s i) X)
                (B i *ᵥ Flex.score (Q s i) (Y s i) X) -
              Matrix.trace ((Q s i)⁻¹ * B i)) / 2) =
        Flex.normal (Q s i) (Y s i) X *
          gaussianFamilyPathSpeedD Q Y B m s i X := by
      simp [gaussianFamilyPathSpeedD, Flex.scoreQuadratic, hcomm]
    exact hraw.congr_deriv hvalue
  · intro i
    have hmean : Flex.HasPointDerivAt (fun u => Y u i) (m i) s := hY i
    have hraw := Flex.score_hasDerivAt (fun u => Q u i) (fun u => Y u i)
      (B i) (m i) X s (hQ i) hmean (hpos i)
    have hgrad := gaussianScoreQuadratic_D (hpos i) (hB i)
      (Y s i) (m i) X j
    have hvalue :
        (-((Q s i)⁻¹ *ᵥ (B i *ᵥ Flex.score (Q s i) (Y s i) X)) -
          (Q s i)⁻¹ *ᵥ (m i)) j =
        -D j (fun Z => Flex.scoreQuadratic (Q s i) (Y s i) (m i) (B i) Z) X := by
      rw [hgrad]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    have hcomponent := (hraw j).congr_deriv hvalue
    exact hcomponent

end Flex
end
end Landau.Sharp
