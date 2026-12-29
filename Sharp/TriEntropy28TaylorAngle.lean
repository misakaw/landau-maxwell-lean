module
public import Sharp.TriEntropy28TaylorProbe
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Set Filter
open scoped Matrix
noncomputable section
set_option autoImplicit false
namespace TriEntropy
open TriBayes TriGauss AngleMix

theorem rotateTest_cap {B : ℝ} (_hB : 0 ≤ B) {H J : Point3}
    (hH : VecCap B H) (hJ : VecCap B J) (a : ℝ) :
    VecCap (2*B) (rotateTest H J a) := by
  intro j
  rw [rotateTest, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    |Real.cos a * H j + Real.sin a * J j| ≤
        |Real.cos a| * |H j| + |Real.sin a| * |J j| := by
      simpa only [abs_mul] using abs_add_le (Real.cos a * H j) (Real.sin a * J j)
    _ ≤ B+B := by
      apply add_le_add
      · simpa only [one_mul] using
          (mul_le_mul (Real.abs_cos_le_one a) (hH j) (abs_nonneg _) (by norm_num))
      · simpa only [one_mul] using
          (mul_le_mul (Real.abs_sin_le_one a) (hJ j) (abs_nonneg _) (by norm_num))
    _ = 2*B := by ring

theorem crossTest_cap {B : ℝ} (_hB : 0 ≤ B) {H J : Point3}
    (hH : VecCap B H) (hJ : VecCap B J) (a : ℝ) :
    VecCap (2*B) (crossTest H J a) := by
  intro j
  rw [crossTest, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    |(-Real.sin a) * H j + Real.cos a * J j| ≤
        |-Real.sin a| * |H j| + |Real.cos a| * |J j| := by
      simpa only [abs_mul] using abs_add_le ((-Real.sin a) * H j) (Real.cos a * J j)
    _ ≤ B+B := by
      apply add_le_add
      · simpa only [abs_neg, one_mul] using
          (mul_le_mul (Real.abs_sin_le_one a) (hH j) (abs_nonneg _) (by norm_num))
      · simpa only [one_mul] using
          (mul_le_mul (Real.abs_cos_le_one a) (hJ j) (abs_nonneg _) (by norm_num))
    _ = 2*B := by ring

theorem angleMean_cap {B : ℝ} (hB : 0 ≤ B) {m b c : Point3}
    (hm : VecCap B m) (hb : VecCap B b) (hc : VecCap B c) (β θ : ℝ) :
    VecCap (3*B) (angleMean m b c β θ) := by
  intro j
  rw [angleMean, Pi.add_apply]
  have hr := rotateTest_cap hB hb hc (β*θ) j
  have hmj := hm j
  calc
    |m j + rotateTest b c (β*θ) j| ≤ |m j| + |rotateTest b c (β*θ) j| := abs_add_le _ _
    _ ≤ B+2*B := add_le_add hmj hr
    _ = 3*B := by ring

theorem angleMeanDot_cap {B : ℝ} (hB : 0 ≤ B) {b c : Point3}
    (hb : VecCap B b) (hc : VecCap B c) (β θ : ℝ) (hβ : |β| ≤ 1) :
    VecCap (2*B) (β • crossTest b c (β*θ)) := by
  intro j
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  calc
    |β| * |crossTest b c (β*θ) j| ≤ 1*(2*B) :=
      mul_le_mul hβ (crossTest_cap hB hb hc (β*θ) j) (abs_nonneg _) (by norm_num)
    _ = 2*B := by ring

end TriEntropy
end
end Landau.Sharp
