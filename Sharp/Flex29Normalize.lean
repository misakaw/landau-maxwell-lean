module
public import Sharp.Flex29Density
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Flex
variable {d : ℕ}

theorem covarianceSqrt_data (P : Mat d) (hP : P.PosDef) :
    (CFC.sqrt P)^2 = P ∧ (CFC.sqrt P).IsHermitian ∧
      (CFC.sqrt P).det = Real.sqrt P.det := by
  have hpsd : P.PosSemidef := hP.posSemidef
  have hsquare : (CFC.sqrt P)^2 = P := CFC.sq_sqrt P hpsd.nonneg
  have hherm : (CFC.sqrt P).IsHermitian := by
    simpa using (CFC.sqrt_nonneg P).isHermitian
  have hdet : (CFC.sqrt P).det = Real.sqrt P.det := by
    simpa using hpsd.det_sqrt
  exact ⟨hsquare, hherm, hdet⟩

theorem covarianceSqrt_quadratic {P : Mat d} (hP : P.PosDef) (z : Space d) :
    vdot ((CFC.sqrt P) *ᵥ z) (P⁻¹ *ᵥ ((CFC.sqrt P) *ᵥ z)) = r2 z := by
  let S : Mat d := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hsq : S*S=P := by simpa [S, pow_two] using hdata.1
  have hsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hdet : S.det ≠ 0 := by
    rw [show S.det = Real.sqrt P.det by simpa [S] using hdata.2.2]
    exact (Real.sqrt_pos.2 hP.det_pos).ne'
  have hdetUnit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : S*S⁻¹=1 := Matrix.mul_nonsing_inv S hdetUnit
  have hPInvS : P⁻¹*S=S⁻¹ := by
    calc
      P⁻¹*S = (S*S)⁻¹*S := by rw [← hsq]
      _ = (S⁻¹*S⁻¹)*S := by rw [Matrix.mul_inv_rev]
      _ = S⁻¹*(S⁻¹*S) := by rw [Matrix.mul_assoc]
      _ = S⁻¹*1 := by rw [Matrix.nonsing_inv_mul S hdetUnit]
      _ = S⁻¹ := by simp
  calc
    vdot (S *ᵥ z) (P⁻¹ *ᵥ (S *ᵥ z)) =
        vdot (S *ᵥ z) ((P⁻¹*S) *ᵥ z) := by rw [← Matrix.mulVec_mulVec]
    _ = vdot (S *ᵥ z) (S⁻¹ *ᵥ z) := by rw [hPInvS]
    _ = vdot (S⁻¹ *ᵥ z) (S *ᵥ z) := by
      simp [vdot, mul_comm]
    _ = vdot z (S *ᵥ (S⁻¹ *ᵥ z)) := by
      change (S⁻¹ *ᵥ z) ⬝ᵥ S *ᵥ z = z ⬝ᵥ S *ᵥ (S⁻¹ *ᵥ z)
      exact hsym.dotProduct_mulVec_comm.symm
    _ = r2 z := by
      rw [Matrix.mulVec_mulVec, hinv]
      simp [vdot_self]

theorem normal_sqrt_pullback {P : Mat d} (hP : P.PosDef) (z : Space d) :
    normal P 0 ((CFC.sqrt P) *ᵥ z) = gauss (d := d) 1 z / Real.sqrt P.det := by
  simp only [normal, sub_zero]
  rw [covarianceSqrt_quadratic hP]
  unfold gauss
  simp [r2]
  ring

theorem normal_integral_centered {P : Mat d} (hP : P.PosDef) :
    (∫ x : Space d, normal P 0 x) = 1 := by
  let S : Mat d := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hSsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hSdet : S.det = Real.sqrt P.det := by simpa [S] using hdata.2.2
  have hSdetpos : 0 < S.det := hSdet.symm ▸ Real.sqrt_pos.2 hP.det_pos
  have hSdet0 : S.det ≠ 0 := hSdetpos.ne'
  have hmap0 : Measure.map S.mulVecLin (volume : Measure (Space d)) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet0
    simpa [abs_of_pos hSdetpos] using hm
  have hchange :
      (∫ z : Space d, normal P 0 (S *ᵥ z)) =
        S.det⁻¹ * (∫ x : Space d, normal P 0 x) := by
    calc
      (∫ z : Space d, normal P 0 (S *ᵥ z)) =
          ∫ x : Space d, normal P 0 x ∂Measure.map S.mulVecLin volume := by
        symm
        exact integral_map (by fun_prop)
          ((normal_smooth P 0).continuous.aestronglyMeasurable)
      _ = ∫ x : Space d, normal P 0 x ∂(ENNReal.ofReal (S.det⁻¹) • volume) := by
        rw [hmap0]
      _ = S.det⁻¹ * (∫ x : Space d, normal P 0 x) := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hSdetpos.le)]
  have hpull : (∫ z : Space d, normal P 0 (S *ᵥ z)) = S.det⁻¹ := by
    calc
      (∫ z : Space d, normal P 0 (S *ᵥ z)) =
          ∫ z : Space d, gauss (d := d) 1 z / Real.sqrt P.det := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact normal_sqrt_pullback hP z
      _ = (Real.sqrt P.det)⁻¹ * (∫ z : Space d, gauss (d := d) 1 z) := by
        rw [show (fun z : Space d => gauss (d := d) 1 z / Real.sqrt P.det) =
          fun z => (Real.sqrt P.det)⁻¹ * gauss (d := d) 1 z by
            funext z
            ring, integral_const_mul]
      _ = S.det⁻¹ := by rw [integral_gauss d (by norm_num), hSdet]; simp
  have heq : S.det⁻¹ * (∫ x : Space d, normal P 0 x) = S.det⁻¹ := by
    rw [← hchange, hpull]
  have hI : (∫ x : Space d, normal P 0 x) = 1 := by
    field_simp [hSdet0] at heq ⊢
    exact heq
  exact hI

theorem normal_integrable_centered' {P : Mat d} (hP : P.PosDef) :
    Integrable (normal P (0 : Space d)) := by
  by_contra hn
  have hh := integral_undef hn
  rw [normal_integral_centered hP] at hh
  exact one_ne_zero hh

theorem normal_integral {P : Mat d} (hP : P.PosDef) (Y : Space d) :
    (∫ x : Space d, normal P Y x) = 1 := by
  have hfun : (fun x : Space d => normal P Y x) = fun x => normal P 0 (x - Y) := by
    funext x
    simp [normal]
  rw [hfun, integral_sub_right_eq_self (normal P 0) Y, normal_integral_centered hP]

theorem normal_integrable {P : Mat d} (hP : P.PosDef) (Y : Space d) :
    Integrable (normal P Y) := by
  by_contra hn
  have hh := integral_undef hn
  rw [normal_integral hP] at hh
  exact one_ne_zero hh

end Flex
end
end Landau.Sharp
