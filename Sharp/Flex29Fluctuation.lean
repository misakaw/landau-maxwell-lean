module
public import Sharp.Flex29Posterior
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix MatrixOrder ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

open AngleMix TiltMixed

/-- A single posterior coordinate for a finite Gaussian mixture, with arbitrary precision cap. -/
theorem gaussian_axial_noise_bound {n : ℕ}
    (P : Fin n → (Mat d)) (Y : Fin n → Space d) (H w : Fin n → ℝ)
    (hP : ∀ i, (P i).PosDef) (j : Fin d) (L c : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hH2 : ∑ i, w i*(H i)^2 ≤ L)
    (hH4 : ∑ i, w i*(H i)^4 ≤ 3*L^2)
    (hvar0 : ∀ i, 0 ≤ ((P i)⁻¹) j j)
    (hvar : ∀ i, ((P i)⁻¹) j j ≤ c) :
    Integrable (fun X : Space d => AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (TiltMixed.noise w
        (fun k X => normal (P k) (Y k) X)
        (fun k _ => H k) (fun k X => score (P k) (Y k) X j) i X)^2) X) volume ∧
    (∫ X : Space d, AngleMix.numerator w
      (fun i X => normal (P i) (Y i) X)
      (fun i X => (TiltMixed.noise w
        (fun k X => normal (P k) (Y k) X)
        (fun k _ => H k) (fun k X => score (P k) (Y k) X j) i X)^2) X) ≤
      2*c*L := by
  let a : ℝ := c/L
  let R : Fin n → Space d → ℝ := fun i X => normal (P i) (Y i) X
  let g : Fin n → Space d → ℝ := fun i _ => H i
  let S : Fin n → Space d → ℝ := fun i X => score (P i) (Y i) X j
  have ha : 0 < a := by dsimp [a]; positivity
  have hpositive := gaussian_mixture_density_pos P Y w hP hw hwSum
  have hpos : ∀ X, TiltMixed.Positive w R X := by
    intro X
    refine ⟨?_, hpositive X⟩
    intro i
    exact mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le
  have hcostI : Integrable (fun X : Space d => AngleMix.numerator w R
      (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) volume := by
    simpa [R, g, S] using (gaussian_axial_cost_integral P Y H w hP j a).1
  have hcostV := gaussian_axial_cost_value P Y H w hP j a
  have hcontR : ∀ i, Continuous (R i) := fun i => (normal_smooth (P i) (Y i)).continuous
  have hcontg : ∀ i, Continuous (g i) := fun i => continuous_const
  have hcontS : ∀ i, Continuous (S i) := by
    intro i
    change Continuous (fun X : Space d => ((P i)⁻¹ *ᵥ (X - Y i)) j)
    fun_prop
  have hnoiseC := noise_numerator_continuous w R g S hcontR hcontg hcontS hpositive
  have hnoiseI : Integrable (fun X : Space d => AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume := by
    have hdom : Integrable (fun X : Space d => (1/(4*a))*AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) volume :=
      hcostI.const_mul (1/(4*a))
    apply hdom.mono' hnoiseC.aestronglyMeasurable
    filter_upwards [] with X
    have hn0 : 0 ≤ AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X := by
      unfold AngleMix.numerator
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (hw i) (normal_pos (hP i) (Y i) X).le)
        (sq_nonneg (TiltMixed.noise w R g S i X))
    have hpt := TiltMixed.Positive.noise_sq (hpos X) g S (le_of_lt ha)
    change 4*a*AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
      AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X at hpt
    have hdiv : AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
        (1/(4*a))*AngleMix.numerator w R
          (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
      calc
        AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X ≤
            AngleMix.numerator w R
              (fun i X => (a*(g i X)^2+(S i X)^2)^2) X/(4*a) :=
                (le_div_iff₀ (by positivity : 0 < 4*a)).2 (by
                  calc
                    AngleMix.numerator w R
                        (fun i X => (TiltMixed.noise w R g S i X)^2) X*(4*a) =
                      4*a*AngleMix.numerator w R
                        (fun i X => (TiltMixed.noise w R g S i X)^2) X := by ring
                    _ ≤ AngleMix.numerator w R
                        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := hpt)
        _ = (1/(4*a))*AngleMix.numerator w R
              (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg hn0]
    exact hdiv
  have hbound : 4*a*(∫ X : Space d, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤
      ∫ X : Space d, AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
    calc
      4*a*(∫ X : Space d, AngleMix.numerator w R
          (fun i X => (TiltMixed.noise w R g S i X)^2) X) =
        ∫ X : Space d, 4*a*AngleMix.numerator w R
          (fun i X => (TiltMixed.noise w R g S i X)^2) X := by
            rw [integral_const_mul]
      _ ≤ ∫ X : Space d, AngleMix.numerator w R
          (fun i X => (a*(g i X)^2+(S i X)^2)^2) X := by
            have hnoise' : Integrable (fun X : Space d => AngleMix.numerator w R
                (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume := by
              exact hnoiseI
            have hnoiseI : Integrable (fun X : Space d => 4*a*AngleMix.numerator w R
                (fun i X => (TiltMixed.noise w R g S i X)^2) X) volume :=
              hnoise'.const_mul (4*a)
            apply integral_mono_ae hnoiseI hcostI
            filter_upwards [] with X
            exact TiltMixed.Positive.noise_sq (hpos X) g S (le_of_lt ha)
  have hcostBound := weighted_axial_cost_bound hw hwSum hH2 hH4 hvar0 hvar
    (le_of_lt ha) hc.le
  have hcostEight : ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
      3*(((P i)⁻¹) j j)^2) ≤ 8*c^2 := by
    have hrel : a*L = c := by dsimp [a]; field_simp
    have hcostBound' : ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) ≤ 3*a^2*L^2 + 2*a*c*L + 3*c^2 := by
      exact hcostBound
    have hEq : 3*a^2*L^2 + 2*a*c*L + 3*c^2 = 8*c^2 := by
      calc
        3*a^2*L^2 + 2*a*c*L + 3*c^2 =
            3*(a*L)^2 + 2*c*(a*L) + 3*c^2 := by ring
        _ = 8*c^2 := by rw [hrel]; ring
    exact hcostBound'.trans_eq hEq
  have hmain : 4*a*(∫ X : Space d, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ 8*c^2 := by
    have hcostV' : (∫ X : Space d, AngleMix.numerator w R
        (fun i X => (a*(g i X)^2+(S i X)^2)^2) X) =
      ∑ i, w i*(a^2*(H i)^4 + 2*a*(H i)^2*((P i)⁻¹) j j +
        3*(((P i)⁻¹) j j)^2) := by
          simpa [R, g, S] using hcostV
    rw [hcostV'] at hbound
    exact hbound.trans hcostEight
  have hnoiseBound : (∫ X : Space d, AngleMix.numerator w R
      (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ 2*c*L := by
    have htmp : (∫ X : Space d, AngleMix.numerator w R
        (fun i X => (TiltMixed.noise w R g S i X)^2) X) ≤ (8*c^2)/(4*a) := by
      apply (le_div_iff₀ (show 0 < 4*a by positivity)).2
      calc
        (∫ X : Space d, AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X)*(4*a) =
          4*a*(∫ X : Space d, AngleMix.numerator w R
            (fun i X => (TiltMixed.noise w R g S i X)^2) X) := by ring
        _ ≤ 8*c^2 := hmain
    have hrel : a*L = c := by dsimp [a]; field_simp
    have hdiv : (8*c^2)/(4*a) = 2*c*L := by
      apply (div_eq_iff (by positivity : 4*a ≠ 0)).2
      calc
        8*c^2 = 8*c*(a*L) := by rw [hrel]; ring
        _ = (2*c*L)*(4*a) := by ring
    rw [hdiv] at htmp
    exact htmp
  exact ⟨hnoiseI,hnoiseBound⟩

#print axioms gaussian_axial_noise_bound

end Flex
end
end Landau.Sharp
