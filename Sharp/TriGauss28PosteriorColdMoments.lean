module
public import Sharp.TriGauss28PosteriorCold
public import Sharp.TriGauss28Moments
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

namespace TriGauss

/-- The transverse trace of the precision matrix. -/
def coldTraceInv (P : Mat) : ℝ :=
  (P⁻¹) (coldIndex 0) (coldIndex 0) + (P⁻¹) (coldIndex 1) (coldIndex 1)

/-- The exact fourth moment of the two transverse Gaussian score coordinates. -/
def coldScoreFourthMoment (P : Mat) : ℝ :=
  let a := (P⁻¹) (coldIndex 0) (coldIndex 0)
  let b := (P⁻¹) (coldIndex 1) (coldIndex 1)
  let c := (P⁻¹) (coldIndex 0) (coldIndex 1)
  3*a^2 + 2*(a*b + 2*c^2) + 3*b^2

private theorem inverse_cold_minor_nonneg {P : Mat} (hP : P.PosDef) :
    (P⁻¹) (coldIndex 0) (coldIndex 0) * (P⁻¹) (coldIndex 1) (coldIndex 1) -
      ((P⁻¹) (coldIndex 0) (coldIndex 1))^2 ≥ 0 := by
  have hQ : (P⁻¹).PosDef := hP.inv
  have he : Function.Injective coldIndex := by
    intro i j hij
    have hv := congrArg Fin.val hij
    simp [coldIndex] at hv
    omega
  have hminor := hQ.submatrix he
  have hdet : 0 < (P⁻¹) (coldIndex 0) (coldIndex 0) *
      (P⁻¹) (coldIndex 1) (coldIndex 1) -
      (P⁻¹) (coldIndex 0) (coldIndex 1) *
        (P⁻¹) (coldIndex 1) (coldIndex 0) := by
    simpa [Matrix.det_fin_two] using hminor.det_pos
  have hsym : (P⁻¹) (coldIndex 1) (coldIndex 0) =
      (P⁻¹) (coldIndex 0) (coldIndex 1) := by
    have ht : (P⁻¹)ᵀ = P⁻¹ := hQ.isHermitian.isSymm
    have heq := congrArg (fun A : Mat => A (coldIndex 0) (coldIndex 1)) ht
    simpa using heq
  rw [hsym] at hdet
  linarith

/-- The true two-coordinate fourth score moment, from the four-coordinate Wick identity. -/
theorem gaussian_cold_score_fourth_mean {P : Mat} (hP : P.PosDef) (Y : Point) :
    Mean volume (coldScoreFourthMoment P)
      (fun X : Point => (coldNormSq (score P Y X))^2 * normal P Y X) := by
  let i := coldIndex 0
  let j := coldIndex 1
  let a := (P⁻¹) i i
  let b := (P⁻¹) j j
  let c := (P⁻¹) i j
  have h1raw := score_mean_four hP Y i i i i
  have h1 : Mean volume (3*a^2)
      (fun X : Point => (score P Y X i)^4 * normal P Y X) := by
    have hv : (P⁻¹) i i * (P⁻¹) i i + (P⁻¹) i i * (P⁻¹) i i +
        (P⁻¹) i i * (P⁻¹) i i = 3*a^2 := by dsimp [a]; ring
    have hm := h1raw.change_value hv
    exact hm.congr (fun X => by ring)
  have h12raw := score_mean_four hP Y i i j j
  have h12 : Mean volume (a*b + 2*c^2)
      (fun X : Point => (score P Y X i)^2 * (score P Y X j)^2 * normal P Y X) := by
    have hv : (P⁻¹) i i * (P⁻¹) j j + (P⁻¹) i j * (P⁻¹) i j +
        (P⁻¹) i j * (P⁻¹) i j = a*b + 2*c^2 := by dsimp [a,b,c]; ring
    have hm := h12raw.change_value hv
    exact hm.congr (fun X => by ring)
  have h2raw := score_mean_four hP Y j j j j
  have h2 : Mean volume (3*b^2)
      (fun X : Point => (score P Y X j)^4 * normal P Y X) := by
    have hv : (P⁻¹) j j * (P⁻¹) j j + (P⁻¹) j j * (P⁻¹) j j +
        (P⁻¹) j j * (P⁻¹) j j = 3*b^2 := by dsimp [b]; ring
    have hm := h2raw.change_value hv
    exact hm.congr (fun X => by ring)
  have hsum := (h1.add (h12.scale 2)).add h2
  have hv : 3*a^2 + 2*(a*b + 2*c^2) + 3*b^2 = coldScoreFourthMoment P := by
    simp [coldScoreFourthMoment, a, b, c, i, j]
  have hf : (fun X : Point =>
      (score P Y X i)^4 * normal P Y X +
        2*((score P Y X i)^2*(score P Y X j)^2*normal P Y X) +
        (score P Y X j)^4 * normal P Y X) =
      (fun X : Point => (coldNormSq (score P Y X))^2 * normal P Y X) := by
    funext X
    simp [coldNormSq, Fin.sum_univ_two, i, j]
    ring
  exact (hsum.change_value hv).congr (fun X => congrFun hf X)

/-- The transverse fourth score moment is bounded by three times the squared
precision trace. -/
theorem gaussian_cold_score_fourth_bound {P : Mat} (hP : P.PosDef) (Y : Point) :
    (∫ X : Point, normal P Y X * (coldNormSq (score P Y X))^2) ≤
      3*(coldTraceInv P)^2 := by
  have hm := gaussian_cold_score_fourth_mean hP Y
  have hminor := inverse_cold_minor_nonneg hP
  have hformula : coldScoreFourthMoment P ≤ 3*(coldTraceInv P)^2 := by
    dsimp [coldScoreFourthMoment, coldTraceInv, coldIndex] at *
    nlinarith [hminor]
  calc
    (∫ X : Point, normal P Y X * (coldNormSq (score P Y X))^2) =
        ∫ X : Point, (coldNormSq (score P Y X))^2 * normal P Y X := by
          apply integral_congr_ae
          filter_upwards [] with X
          ring
    _ = coldScoreFourthMoment P := hm.value
    _ ≤ 3*(coldTraceInv P)^2 := hformula

/-- On a normalized finite Gaussian mixture, the transverse-noise estimate
needs only the displayed fourth-moment assumptions. All numerator integrability
is obtained from the actual Gaussian score moments and normal mass. -/
theorem gaussian_cold_noise_bound_56_14 {n : ℕ}
    (P : Fin n → Mat) (Y H : Fin n → Point) (w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (hw : ∀ i, 0 ≤ w i)
    (hwSum : ∑ i, w i = 1) (h : ℝ) (hh : 0 < h)
    (hH4 : ∑ i, w i*(coldNormSq (H i))^2 ≤ 56*h^2)
    (htrace : ∑ i, w i*(coldTraceInv (P i))^2 ≤ 14/3) :
    (∫ X : Point, ∑ j : Fin 2, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (TiltMixed.noise w
        (fun k X => normal (P k) (Y k) X)
        (fun k _ => H k (coldIndex j))
        (fun k X => score (P k) (Y k) X (coldIndex j)) i X)^2) X) ≤ 28*h := by
  let D : Fin n → Point → ℝ := fun i X => normal (P i) (Y i) X
  let FH : Fin n → Point → ℝ := fun i _ => (coldNormSq (H i))^2
  let FS : Fin n → Point → ℝ := fun i X => (coldNormSq (score (P i) (Y i) X))^2
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hHcomp : ∀ i, Integrable (fun X : Point => D i X * FH i X) volume := by
    intro i
    have hn := (normal_integrable (hP i) (Y i)).const_mul ((coldNormSq (H i))^2)
    apply hn.congr
    filter_upwards [] with X
    simp [D, FH, mul_comm]
  have hHnum := integral_numerator_sum w D FH hHcomp
  have hHval : (∫ X : Point, AngleMix.numerator w D FH X) =
      ∑ i, w i*(coldNormSq (H i))^2 := by
    rw [hHnum.2]
    apply Finset.sum_congr rfl
    intro i hi
    have hmass := normal_integral (hP i) (Y i)
    calc
      w i * (∫ X : Point, D i X * FH i X) =
          w i*((coldNormSq (H i))^2 * (∫ X : Point, D i X)) := by
            congr 1
            rw [show (fun X : Point => D i X * FH i X) =
              fun X => (coldNormSq (H i))^2 * D i X by funext X; simp [D,FH,mul_comm]]
            rw [integral_const_mul]
      _ = w i*(coldNormSq (H i))^2 := by simp [D, hmass]
  have hScomp : ∀ i, Integrable (fun X : Point => D i X * FS i X) volume := by
    intro i
    have hm := gaussian_cold_score_fourth_mean (hP i) (Y i)
    have heq : (fun X : Point => D i X * FS i X) =
        fun X : Point => (coldNormSq (score (P i) (Y i) X))^2 * normal (P i) (Y i) X := by
      funext X
      simp [D, FS, mul_comm]
    rw [heq]
    exact hm.integrable
  have hSnum := integral_numerator_sum w D FS hScomp
  have hSval : (∫ X : Point, AngleMix.numerator w D FS X) =
      ∑ i, w i*(∫ X : Point, D i X*FS i X) := hSnum.2
  have hSbound : (∫ X : Point, AngleMix.numerator w D FS X) ≤ 14 := by
    rw [hSval]
    calc
      (∑ i, w i*(∫ X : Point, D i X*FS i X)) ≤
          ∑ i, w i*(3*(coldTraceInv (P i))^2) := by
            apply Finset.sum_le_sum
            intro i hi
            have hsingle := gaussian_cold_score_fourth_bound (hP i) (Y i)
            have hEq : (∫ X : Point, D i X*FS i X) =
                ∫ X : Point, normal (P i) (Y i) X *
                  (coldNormSq (score (P i) (Y i) X))^2 := by
              apply integral_congr_ae
              filter_upwards [] with X
              simp [D, FS]
            rw [hEq]
            exact mul_le_mul_of_nonneg_left hsingle (hw i)
      _ = 3*(∑ i, w i*(coldTraceInv (P i))^2) := by
            rw [Finset.mul_sum]
            congr 1
            ext i
            ring
      _ ≤ 14 := by nlinarith [htrace]
  have hentry : ∀ i X, 0 ≤ w i*D i X := by
    intro i X
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hDcont : ∀ i, Continuous (D i) := fun i =>
    (normal_smooth (P i) (Y i)).continuous
  have hScont : ∀ i, Continuous (fun X : Point => score (P i) (Y i) X) := by
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun X : Point => ((P i)⁻¹ *ᵥ (X - Y i)) j)
    fun_prop
  have hH4' : (∫ X : Point, AngleMix.numerator w D
      (fun i _ => (coldNormSq (H i))^2) X) ≤ 56*h^2 := by
    rw [hHval]
    exact hH4
  have hc := finite_mixture_cold_noise_bound w D H
      (fun i X => score (P i) (Y i) X) h 56 14
      hentry hpositive hDcont hScont hh
      (by simpa [FH] using hHnum.1)
      (by simpa [FS] using hSnum.1)
      hH4' hSbound
  have hcoeff : (56/4+14:ℝ) = 28 := by norm_num
  simpa [D, hcoeff] using hc

end TriGauss
end
end Landau.Sharp
