module
public import Sharp.Veil29MeasureComponentFormula
public import Sharp.Veil29MeasureMoment
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Landau.Velocity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Veil29

theorem jointScaleComponent_deriv_bound
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x : Space 1) (c q ε : ℝ) (ω : Ω) (hc : 0 < c)
    (hpath : ∀ z ∈ Metric.ball q ε,
      Real.sqrt c ≤ jointScalePath σ τ z ω) :
    ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u x ω) z‖ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ *
          (|τ ω - σ ω| / Real.sqrt c * ((x 0)^2 / c + 1)) := by
  intro z hz
  have hwroot : Real.sqrt c ≤ jointScalePath σ τ z ω := hpath z hz
  have hwpos : 0 < jointScalePath σ τ z ω :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hwroot
  have hwSq : c ≤ jointScalePath σ τ z ω ^ 2 := by
    have hroot0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hw0 : 0 ≤ jointScalePath σ τ z ω := le_trans hroot0 hwroot
    have hh := (sq_le_sq₀ hroot0 hw0).2 hwroot
    rw [Real.sq_sqrt hc.le] at hh
    exact hh
  have hxratio : (x 0 / jointScalePath σ τ z ω)^2 ≤ (x 0)^2 / c := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg (x 0)) hc hwSq
  have hxratio0 : 0 ≤ (x 0 / jointScalePath σ τ z ω)^2 := sq_nonneg _
  have hpoly : |(x 0 / jointScalePath σ τ z ω)^2 - 1| ≤ (x 0)^2 / c + 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hgauss : ‖jointScaleComponent σ τ z x ω‖ ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ := by
    have hden : Real.sqrt (Real.pi * (2*c)) ≤
        Real.sqrt (Real.pi * (2*jointScalePath σ τ z ω ^ 2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left hwSq (by positivity : 0 ≤ 2*Real.pi)]
    have hden0 : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
    have hden1 : 0 < Real.sqrt (Real.pi *
        (2*jointScalePath σ τ z ω ^ 2)) := by positivity
    have hinv : (Real.sqrt (Real.pi *
        (2*jointScalePath σ τ z ω ^ 2)))⁻¹ ≤
          (Real.sqrt (Real.pi * (2*c)))⁻¹ :=
      (inv_le_inv₀ hden1 hden0).2 hden
    change |gauss (d := 1) (jointScalePath σ τ z ω ^ 2) x| ≤ _
    rw [abs_of_pos (gauss_pos x (sq_pos_of_pos hwpos))]
    exact (gauss_bound (d := 1) x (sq_pos_of_pos hwpos)).trans (by simpa using hinv)
  have hratio : |(τ ω - σ ω) / jointScalePath σ τ z ω| ≤
      |τ ω - σ ω| / Real.sqrt c := by
    rw [abs_div, abs_of_pos hwpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hc) hwroot
  have hderiv := jointScaleComponent_hasDerivAt_formula σ τ x z ω hwpos
  have hderivEq : deriv (fun u => jointScaleComponent σ τ u x ω) z =
      jointScaleComponent σ τ z x ω *
        ((τ ω - σ ω) / jointScalePath σ τ z ω) *
          ((x 0 / jointScalePath σ τ z ω)^2 - 1) := hderiv.deriv
  rw [hderivEq, Real.norm_eq_abs, abs_mul, abs_mul]
  rw [Real.norm_eq_abs] at hgauss
  have hcr : |jointScaleComponent σ τ z x ω| *
      |(τ ω - σ ω) / jointScalePath σ τ z ω| ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ *
          (|τ ω - σ ω| / Real.sqrt c) :=
    mul_le_mul hgauss hratio (abs_nonneg _) (by positivity)
  have hscale0 : 0 ≤ (Real.sqrt (Real.pi * (2*c)))⁻¹ *
      (|τ ω - σ ω| / Real.sqrt c) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpoly hscale0
  calc
    |jointScaleComponent σ τ z x ω| *
        |(τ ω - σ ω) / jointScalePath σ τ z ω| *
          |(x 0 / jointScalePath σ τ z ω)^2 - 1| ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ *
        (|τ ω - σ ω| / Real.sqrt c * ((x 0)^2 / c + 1)) := by
      calc
        _ ≤ ((Real.sqrt (Real.pi * (2*c)))⁻¹ *
            (|τ ω - σ ω| / Real.sqrt c)) *
              |(x 0 / jointScalePath σ τ z ω)^2 - 1| :=
          mul_le_mul_of_nonneg_right hcr (abs_nonneg _)
        _ ≤ (Real.sqrt (Real.pi * (2*c)))⁻¹ *
            (|τ ω - σ ω| / Real.sqrt c * ((x 0)^2 / c + 1)) := by
          nlinarith [hmul]

theorem jointScaleScoreComponent_deriv_bound
    {Ω : Type*} [MeasurableSpace Ω] (σ τ : Ω → ℝ)
    (x c q ε : ℝ) (ω : Ω) (hc : 0 < c)
    (hpath : ∀ z ∈ Metric.ball q ε,
      Real.sqrt c ≤ jointScalePath σ τ z ω) :
    ∀ z ∈ Metric.ball q ε,
      ‖deriv (fun u => jointScaleComponent σ τ u (fun _ : Fin 1 => x) ω *
        (-(x) / jointScalePath σ τ u ω ^ 2)) z‖ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ *
          (|τ ω - σ ω| * |x| / (Real.sqrt c)^3 * (x^2 / c + 3)) := by
  intro z hz
  let X : Space 1 := fun _ => x
  let w : ℝ := jointScalePath σ τ z ω
  have hwroot : Real.sqrt c ≤ w := hpath z hz
  have hwpos : 0 < w := lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hwroot
  have hwSq : c ≤ w ^ 2 := by
    have hr0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    have hw0 : 0 ≤ w := le_trans hr0 hwroot
    have hh := (sq_le_sq₀ hr0 hw0).2 hwroot
    rw [Real.sq_sqrt hc.le] at hh
    exact hh
  have hx2 : (x / w)^2 ≤ x^2 / c := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg x) hc hwSq
  have hpoly : |(x / w)^2 - 1| ≤ x^2 / c + 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [hx2, sq_nonneg (x / w)]
  have hgauss : |jointScaleComponent σ τ z X ω| ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ := by
    have hden : Real.sqrt (Real.pi * (2*c)) ≤
        Real.sqrt (Real.pi * (2*w^2)) := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left hwSq (by positivity : 0 ≤ 2*Real.pi)]
    have hden0 : 0 < Real.sqrt (Real.pi * (2*c)) := by positivity
    have hden1 : 0 < Real.sqrt (Real.pi * (2*w^2)) := by positivity
    have hinv : (Real.sqrt (Real.pi * (2*w^2)))⁻¹ ≤
        (Real.sqrt (Real.pi * (2*c)))⁻¹ := (inv_le_inv₀ hden1 hden0).2 hden
    change |gauss (d := 1) (w^2) X| ≤ _
    rw [abs_of_pos (gauss_pos X (sq_pos_of_pos hwpos))]
    exact (gauss_bound (d := 1) X (sq_pos_of_pos hwpos)).trans (by simpa using hinv)
  have hratio : |(τ ω - σ ω) / w| ≤ |τ ω - σ ω| / Real.sqrt c := by
    rw [abs_div, abs_of_pos hwpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hc) hwroot
  have hF : |-(x) / w^2| ≤ |x| / c := by
    rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hwpos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc hwSq
  have hFd : |2*x*(τ ω - σ ω)/w^3| ≤
      2 * (|x| * |τ ω - σ ω|) / (Real.sqrt c)^3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hwpos 3)]
    rw [show |(2:ℝ)| = 2 by norm_num]
    have hpow : (Real.sqrt c)^3 ≤ w^3 := by
      exact pow_le_pow_left₀ (Real.sqrt_nonneg c) hwroot 3
    have hnum : 0 ≤ 2 * (|x| * |τ ω - σ ω|) := by positivity
    calc
      2 * |x| * |τ ω - σ ω| / w^3 =
          2 * (|x| * |τ ω - σ ω|) / w^3 := by ring
      _ ≤ 2 * (|x| * |τ ω - σ ω|) / (Real.sqrt c)^3 :=
        div_le_div_of_nonneg_left hnum (by positivity) hpow
  have hT : |((τ ω - σ ω) / w) * ((x / w)^2 - 1)| ≤
      |τ ω - σ ω| / Real.sqrt c * (x^2 / c + 1) := by
    rw [abs_mul]
    exact mul_le_mul hratio hpoly (abs_nonneg _) (by positivity)
  have hTF : |((τ ω - σ ω) / w) * ((x / w)^2 - 1) *
      (-(x) / w^2)| ≤
      (|τ ω - σ ω| / Real.sqrt c * (x^2 / c + 1)) * (|x| / c) := by
    rw [abs_mul, abs_mul]
    rw [abs_mul] at hT
    exact mul_le_mul hT hF (abs_nonneg _) (by positivity)
  have hsum : |((τ ω - σ ω) / w) * ((x / w)^2 - 1) *
      (-(x) / w^2) + 2*x*(τ ω - σ ω)/w^3| ≤
      |τ ω - σ ω| * |x| / (Real.sqrt c)^3 * (x^2 / c + 3) := by
    calc
      _ ≤ |((τ ω - σ ω) / w) * ((x / w)^2 - 1) *
            (-(x) / w^2)| + |2*x*(τ ω - σ ω)/w^3| := abs_add_le _ _
      _ ≤ (|τ ω - σ ω| / Real.sqrt c * (x^2 / c + 1)) *
            (|x| / c) + 2 * (|x| * |τ ω - σ ω|) / (Real.sqrt c)^3 :=
        add_le_add hTF hFd
      _ = |τ ω - σ ω| * |x| / (Real.sqrt c)^3 * (x^2 / c + 3) := by
        have hr0 : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
        field_simp [hr0, hc.ne']
        rw [Real.sq_sqrt hc.le]
        ring
  have hderiv := jointScaleScoreComponent_hasDerivAt_formula σ τ X z ω hwpos
  have hderivEq : deriv (fun u => jointScaleComponent σ τ u X ω *
      (-(x) / jointScalePath σ τ u ω ^ 2)) z =
      jointScaleComponent σ τ z X ω *
        (((τ ω - σ ω) / w) * ((x / w)^2 - 1) *
          (-(x) / w^2) + 2*x*(τ ω - σ ω)/w^3) := by
    simpa [w] using hderiv.deriv
  rw [hderivEq, Real.norm_eq_abs, abs_mul]
  calc
    |jointScaleComponent σ τ z X ω| *
        |((τ ω - σ ω) / w) * ((x / w)^2 - 1) *
          (-(x) / w^2) + 2*x*(τ ω - σ ω)/w^3| ≤
      (Real.sqrt (Real.pi * (2*c)))⁻¹ *
        (|τ ω - σ ω| * |x| / (Real.sqrt c)^3 * (x^2 / c + 3)) := by
      exact mul_le_mul hgauss hsum (abs_nonneg _) (by positivity)

end Veil29
end
end Landau.Sharp
