module
public import Sharp.Flex29Quadratic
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

def scoreQuadratic (P : Mat d) (Y m : Space d) (B : Mat d) (X : Space d) : ℝ :=
  vdot (score P Y X) m +
    (vdot (score P Y X) (B *ᵥ (score P Y X)) - Matrix.trace (P⁻¹ * B)) / 2

theorem covarianceSqrt_inverse_mul {P : Mat d} (hP : P.PosDef) (z : Space d) :
    P⁻¹ *ᵥ ((CFC.sqrt P) *ᵥ z) = (CFC.sqrt P)⁻¹ *ᵥ z := by
  let S : Mat d := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hdet : S.det ≠ 0 := by
    rw [show S.det = Real.sqrt P.det by simpa [S] using hdata.2.2]
    exact (Real.sqrt_pos.2 hP.det_pos).ne'
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have hPS : P⁻¹ * S = S⁻¹ := by
    calc
      P⁻¹ * S = (S * S)⁻¹ * S := by rw [← hsq]
      _ = (S⁻¹ * S⁻¹) * S := by rw [Matrix.mul_inv_rev]
      _ = S⁻¹ * (S⁻¹ * S) := by rw [Matrix.mul_assoc]
      _ = S⁻¹ * 1 := by rw [Matrix.nonsing_inv_mul S hu]
      _ = S⁻¹ := by simp
  change P⁻¹ *ᵥ (S *ᵥ z) = S⁻¹ *ᵥ z
  rw [Matrix.mulVec_mulVec, hPS]

theorem quadratic_eq_vdot (B : Mat d) (z : Space d) :
    quadratic B z = vdot z (B *ᵥ z) := by
  unfold quadratic vdot
  simp only [Matrix.mulVec]
  calc
    (∑ i, ∑ j, B i j * z i * z j) =
        ∑ i, ∑ j, z i * (B i j * z j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ∑ i, z i * ∑ j, B i j * z j := by
          congr 1
          ext i
          rw [Finset.mul_sum]

theorem scoreQuadratic_sqrt_pullback {P : Mat d} (hP : P.PosDef)
    (Y m : Space d) (B : Mat d) (z : Space d) :
    scoreQuadratic P Y m B (Y + (CFC.sqrt P) *ᵥ z) =
      standardScoreQuad ((CFC.sqrt P)⁻¹ *ᵥ m)
        ((CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹) z := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hLsq : L * L = P⁻¹ := by
    dsimp [L]
    rw [← hsq, Matrix.mul_inv_rev]
  have hscore : score P Y (Y + S *ᵥ z) = L *ᵥ z := by
    simp [score, S, L, covarianceSqrt_inverse_mul hP]
  have hlin : vdot (L *ᵥ z) m = linear (L *ᵥ m) z := by
    calc
      vdot (L *ᵥ z) m = m ⬝ᵥ L *ᵥ z := by
        change (L *ᵥ z) ⬝ᵥ m = m ⬝ᵥ L *ᵥ z
        exact dotProduct_comm _ _
      _ = z ⬝ᵥ L *ᵥ m := hLsym.dotProduct_mulVec_comm
      _ = linear (L *ᵥ m) z := by
        change z ⬝ᵥ L *ᵥ m = (L *ᵥ m) ⬝ᵥ z
        exact dotProduct_comm _ _
  have hquad : vdot (L *ᵥ z) (B *ᵥ (L *ᵥ z)) =
      quadratic (L * B * L) z := by
    calc
      vdot (L *ᵥ z) (B *ᵥ (L *ᵥ z)) =
          vdot (B *ᵥ (L *ᵥ z)) (L *ᵥ z) := by
        change (L *ᵥ z) ⬝ᵥ (B *ᵥ (L *ᵥ z)) =
          (B *ᵥ (L *ᵥ z)) ⬝ᵥ (L *ᵥ z)
        exact dotProduct_comm _ _
      _ = vdot z (L *ᵥ (B *ᵥ (L *ᵥ z))) := hLsym.dotProduct_mulVec_comm
      _ = vdot z ((L * B * L) *ᵥ z) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = quadratic (L * B * L) z := (quadratic_eq_vdot _ _).symm
  have htrace : Matrix.trace (L * B * L) = Matrix.trace (P⁻¹ * B) := by
    rw [Matrix.trace_mul_cycle L B L, hLsq]
  rw [scoreQuadratic, hscore, hlin, hquad]
  simp only [standardScoreQuad, S, L]
  rw [htrace]

theorem normal_weighted_integral_change {P : Mat d} (hP : P.PosDef)
    (f : Space d → ℝ) (hf : Continuous f) :
    (∫ x : Space d, f x * normal P 0 x) =
      (∫ z : Space d, f ((CFC.sqrt P) *ᵥ z) * gauss (d := d) 1 z) := by
  let S : Mat d := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hSdet : S.det = Real.sqrt P.det := by simpa [S] using hdata.2.2
  have hSdetpos : 0 < S.det := hSdet.symm ▸ Real.sqrt_pos.2 hP.det_pos
  have hSdet0 : S.det ≠ 0 := hSdetpos.ne'
  have hmap : Measure.map S.mulVecLin (volume : Measure (Space d)) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet0
    simpa [abs_of_pos hSdetpos] using hm
  have hchange :
      (∫ z : Space d, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
        S.det⁻¹ * (∫ x : Space d, f x * normal P 0 x) := by
    calc
      (∫ z : Space d, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
          ∫ x : Space d, f x * normal P 0 x ∂Measure.map S.mulVecLin volume := by
        symm
        exact integral_map (by fun_prop)
          ((hf.mul (normal_smooth P 0).continuous).aestronglyMeasurable)
      _ = ∫ x : Space d, f x * normal P 0 x ∂(ENNReal.ofReal (S.det⁻¹) • volume) := by
        rw [hmap]
      _ = S.det⁻¹ * (∫ x : Space d, f x * normal P 0 x) := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hSdetpos.le)]
  have hpull :
      (∫ z : Space d, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
        S.det⁻¹ * (∫ z : Space d, f (S *ᵥ z) * gauss (d := d) 1 z) := by
    calc
      (∫ z : Space d, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
          ∫ z : Space d, S.det⁻¹ * (f (S *ᵥ z) * gauss (d := d) 1 z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [normal_sqrt_pullback hP z, hSdet]
        ring
      _ = S.det⁻¹ * (∫ z : Space d, f (S *ᵥ z) * gauss (d := d) 1 z) :=
        integral_const_mul _ _
  have heq : S.det⁻¹ * (∫ x : Space d, f x * normal P 0 x) =
      S.det⁻¹ * (∫ z : Space d, f (S *ᵥ z) * gauss (d := d) 1 z) := by
    rw [← hchange, hpull]
  have hI := mul_left_cancel₀ (inv_ne_zero hSdet0) heq
  simpa [S] using hI

theorem normal_weighted_integrable_iff {P : Mat d} (hP : P.PosDef)
    (f : Space d → ℝ) (hf : Continuous f) :
    Integrable (fun x : Space d => f x * normal P 0 x) ↔
      Integrable (fun z : Space d => f ((CFC.sqrt P) *ᵥ z) * gauss (d := d) 1 z) := by
  let S : Mat d := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hSdet : S.det = Real.sqrt P.det := by simpa [S] using hdata.2.2
  have hSdetpos : 0 < S.det := hSdet.symm ▸ Real.sqrt_pos.2 hP.det_pos
  have hSdet0 : S.det ≠ 0 := hSdetpos.ne'
  have hmap : Measure.map S.mulVecLin (volume : Measure (Space d)) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet0
    simpa [abs_of_pos hSdetpos] using hm
  let g : Space d → ℝ := fun x => f x * normal P 0 x
  have hg : Continuous g := hf.mul (normal_smooth P 0).continuous
  have hscale : Integrable g volume ↔ Integrable g (Measure.map S.mulVecLin volume) := by
    rw [hmap]
    exact (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hSdetpos)) ENNReal.ofReal_ne_top).symm
  have hcomp : Integrable g (Measure.map S.mulVecLin volume) ↔
      Integrable (g ∘ S.mulVecLin) volume :=
    integrable_map_measure hg.aestronglyMeasurable (by fun_prop)
  have hpoint : ∀ z : Space d,
      g (S *ᵥ z) = S.det⁻¹ * (f (S *ᵥ z) * gauss (d := d) 1 z) := by
    intro z
    dsimp [g]
    rw [normal_sqrt_pullback hP z, hSdet]
    ring
  have hcunit : IsUnit (S.det⁻¹) := isUnit_iff_ne_zero.mpr (inv_ne_zero hSdet0)
  have hconst : Integrable (fun z : Space d => S.det⁻¹ *
        (f (S *ᵥ z) * gauss (d := d) 1 z)) ↔
      Integrable (fun z : Space d => f (S *ᵥ z) * gauss (d := d) 1 z) :=
    integrable_const_mul_iff hcunit _
  have he : (g ∘ S.mulVecLin : Space d → ℝ) = fun z =>
      S.det⁻¹ * (f (S *ᵥ z) * gauss (d := d) 1 z) := by
    funext z
    exact hpoint z
  have hcomp' : Integrable (g ∘ S.mulVecLin) volume ↔
      Integrable (fun z : Space d => f (S *ᵥ z) * gauss (d := d) 1 z) := by
    rw [he]
    exact hconst
  have hfinal := hscale.trans (hcomp.trans hcomp')
  simpa [g, S] using hfinal

theorem mean_scoreQuadratic_sq_centered {P : Mat d} (hP : P.PosDef)
    (m : Space d) (B : Mat d) (hB : Bᵀ = B) :
    Mean volume
      (vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2)
      (fun X : Space d => scoreQuadratic P 0 m B X ^ 2 * normal P 0 X) := by
  let S : Mat d := CFC.sqrt P
  let L : Mat d := S⁻¹
  let C : Mat d := L * B * L
  have hdata := covarianceSqrt_data P hP
  have hsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hLsq : L * L = P⁻¹ := by
    dsimp [L]
    rw [← hsq, Matrix.mul_inv_rev]
  have hCsym : Cᵀ = C := by
    calc
      Cᵀ = Lᵀ * (Bᵀ * Lᵀ) := by simp [C, Matrix.transpose_mul]
      _ = Lᵀ * Bᵀ * Lᵀ := by rw [Matrix.mul_assoc]
      _ = C := by rw [hLsym.eq, hB]
  have hlinval : linear (L *ᵥ m) (L *ᵥ m) = vdot m (P⁻¹ *ᵥ m) := by
    calc
      linear (L *ᵥ m) (L *ᵥ m) = vdot (L *ᵥ m) (L *ᵥ m) := rfl
      _ = vdot m (L *ᵥ (L *ᵥ m)) :=
        (hLsym.dotProduct_mulVec_comm (x := m) (y := L *ᵥ m)).symm
      _ = vdot m (P⁻¹ *ᵥ m) := by rw [Matrix.mulVec_mulVec, hLsq]
  have htraceC : Matrix.trace (C * C) = Matrix.trace (B * P⁻¹ * B * P⁻¹) := by
    calc
      Matrix.trace (C * C) = Matrix.trace (L * (B * (L * L) * B) * L) := by
        congr 1
        dsimp [C]
        noncomm_ring
      _ = Matrix.trace (L * L * (B * (L * L) * B)) := by
        rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (B * (L * L) * B * (L * L)) := by
        rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (B * P⁻¹ * B * P⁻¹) := by rw [hLsq]
  let f : Space d → ℝ := fun X => scoreQuadratic P 0 m B X ^ 2
  have hf : Continuous f := by
    dsimp [f, scoreQuadratic, score, vdot]
    fun_prop
  have hstd := mean_standardScoreQuad_sq (L *ᵥ m) C hCsym
  have hpull (z : Space d) : scoreQuadratic P 0 m B (S *ᵥ z) =
      standardScoreQuad (L *ᵥ m) C z := by
    have h := scoreQuadratic_sqrt_pullback hP 0 m B z
    simpa [S, L, C] using h
  have hstdFun : (fun z : Space d => f (S *ᵥ z) * gauss (d := d) 1 z) =
      (fun z : Space d => standardScoreQuad (L *ᵥ m) C z ^ 2 * gauss (d := d) 1 z) := by
    funext z
    dsimp [f]
    rw [hpull z]
  have hstdInt : Integrable
      (fun z : Space d => f (S *ᵥ z) * gauss (d := d) 1 z) := by
    rw [hstdFun]
    exact hstd.integrable
  have hactualInt : Integrable (fun X : Space d => f X * normal P 0 X) := by
    have hiff := normal_weighted_integrable_iff hP f hf
    have hright : Integrable
        (fun z : Space d => f ((CFC.sqrt P) *ᵥ z) * gauss (d := d) 1 z) := by
      simpa [S] using hstdInt
    exact hiff.mpr hright
  have hval : linear (L *ᵥ m) (L *ᵥ m) + Matrix.trace (C * C) / 2 =
      vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := by
    rw [hlinval, htraceC]
  refine ⟨hactualInt, ?_⟩
  calc
    (∫ X : Space d, f X * normal P 0 X) =
        ∫ z : Space d, f (S *ᵥ z) * gauss (d := d) 1 z := by
      simpa [S] using normal_weighted_integral_change hP f hf
    _ = ∫ z : Space d, standardScoreQuad (L *ᵥ m) C z ^ 2 * gauss (d := d) 1 z := by
      rw [hstdFun]
    _ = linear (L *ᵥ m) (L *ᵥ m) + Matrix.trace (C * C) / 2 := hstd.value
    _ = vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := hval

theorem mean_scoreQuadratic_sq {P : Mat d} (hP : P.PosDef)
    (Y m : Space d) (B : Mat d) (hB : Bᵀ = B) :
    Mean volume
      (vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2)
      (fun X : Space d => scoreQuadratic P Y m B X ^ 2 * normal P Y X) := by
  let gY : Space d → ℝ := fun X => scoreQuadratic P Y m B X ^ 2 * normal P Y X
  let g0 : Space d → ℝ := fun X => scoreQuadratic P 0 m B X ^ 2 * normal P 0 X
  have hc := mean_scoreQuadratic_sq_centered hP m B hB
  have hshift (x : Space d) : gY (x + Y) = g0 x := by
    simp [gY, g0, scoreQuadratic, score, normal]
  have hchange : gY = fun x => g0 (x - Y) := by
    funext x
    have h := hshift (x - Y)
    simpa using h
  have hcomp : Integrable (fun x : Space d => g0 (x + -Y)) :=
    (measurePreserving_add_right volume (-Y)).integrable_comp_of_integrable hc.integrable
  have hgy : Integrable gY := by
    have he : (fun x : Space d => g0 (x + -Y)) = gY := by
      simpa [sub_eq_add_neg] using hchange.symm
    simpa only [he] using hcomp
  refine ⟨hgy, ?_⟩
  calc
    (∫ x : Space d, gY x) = ∫ x : Space d, g0 (x - Y) := by rw [hchange]
    _ = ∫ x : Space d, g0 x := integral_sub_right_eq_self g0 Y
    _ = vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := hc.value

end Flex
end
end Landau.Sharp
