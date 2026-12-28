module
public import Sharp.TriGauss28Normalize
public import Sharp.ScoreMom28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix
open scoped Matrix MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace TriGauss

def linear (u z : Point) : ℝ := ∑ i, u i * z i

def quadratic (B : Mat) (z : Point) : ℝ :=
  ∑ i, ∑ j, B i j * z i * z j

theorem linear_e (i : Fin 3) (z : Point) : linear (e i) z = z i := by
  simp [linear, e]

theorem mean_linear_one (u : Point) :
    Mean volume 0 (fun z : Point => linear u z * gauss (d := 3) 1 z) := by
  have hs : Mean volume (∑ i : Fin 3, u i * 0)
      (fun z : Point => ∑ i : Fin 3, u i * (z i * gauss (d := 3) 1 z)) := by
    apply Mean.univ
    intro i
    exact (mean_gauss_coord (d := 3) i (by norm_num)).scale (u i)
  have hv : (∑ i : Fin 3, u i * 0) = 0 := by simp
  have hf : (fun z : Point => ∑ i : Fin 3, u i * (z i * gauss (d := 3) 1 z)) =
      fun z => linear u z * gauss (d := 3) 1 z := by
    funext z
    simp [linear, Fin.sum_univ_succ]
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_two (u v : Point) :
    Mean volume (linear u v)
      (fun z : Point => linear u z * linear v z * gauss (d := 3) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (if i = j then 1 else 0))
      (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
        u i * v j * (z i * z j * gauss (d := 3) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    exact (mean_gauss_pair (d := 3) i j (by norm_num)).scale (u i * v j)
  have hv : (∑ i : Fin 3, ∑ j : Fin 3,
      u i * v j * (if i = j then 1 else 0)) = linear u v := by
    simp [linear, Fin.sum_univ_succ]
  have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
      u i * v j * (z i * z j * gauss (d := 3) 1 z)) =
      fun z => linear u z * linear v z * gauss (d := 3) 1 z := by
    funext z
    simp [linear, Fin.sum_univ_succ]
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_three (u v w : Point) :
    Mean volume 0 (fun z : Point =>
      linear u z * linear v z * linear w z * gauss (d := 3) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, u i * v j * w k * 0)
      (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        u i * v j * w k * (z i * z j * z k * gauss (d := 3) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    exact (ScoreMom28.mean_gauss_three (d := 3) i j k).scale (u i * v j * w k)
  have hv : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, u i * v j * w k * 0) = 0 := by
    simp
  have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      u i * v j * w k * (z i * z j * z k * gauss (d := 3) 1 z)) =
      fun z => linear u z * linear v z * linear w z * gauss (d := 3) 1 z := by
    funext z
    simp [linear, Fin.sum_univ_succ]
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_four (u v w q : Point) :
    Mean volume
      (linear u v * linear w q + linear u w * linear v q + linear u q * linear v w)
      (fun z : Point => linear u z * linear v z * linear w z * linear q z *
        gauss (d := 3) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        u i * v j * w k * q l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0)))
      (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        u i * v j * w k * q l * (z i * z j * z k * z l * gauss (d := 3) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    apply Mean.univ
    intro l
    exact (ScoreMom28.mean_gauss_four (d := 3) i j k l).scale (u i * v j * w k * q l)
  have hv : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      u i * v j * w k * q l *
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
      linear u v * linear w q + linear u w * linear v q + linear u q * linear v w := by
    simp [linear, Fin.sum_univ_succ]
    ring
  have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      u i * v j * w k * q l * (z i * z j * z k * z l * gauss (d := 3) 1 z)) =
      fun z => linear u z * linear v z * linear w z * linear q z *
        gauss (d := 3) 1 z := by
    funext z
    simp [linear, Fin.sum_univ_succ]
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

def standardScoreQuad (m : Point) (B : Mat) (z : Point) : ℝ :=
  linear m z + (quadratic B z - Matrix.trace B) / 2

theorem mean_standardScoreQuad_sq (m : Point) (B : Mat)
    (hB : Bᵀ = B) :
    Mean volume (linear m m + Matrix.trace (B * B) / 2)
      (fun z : Point => standardScoreQuad m B z ^ 2 * gauss (d := 3) 1 z) := by
  have hbsym : ∀ i j : Fin 3, B i j = B j i := by
    intro i j
    have h := congrArg (fun M : Mat => M i j) hB
    simpa using h.symm
  let qbar := Matrix.trace B
  let A : Point → ℝ := fun z => linear m z
  let Q : Point → ℝ := fun z => quadratic B z
  have hA : Mean volume 0 (fun z : Point => A z * gauss (d := 3) 1 z) := by
    simpa [A] using mean_linear_one m
  have hA2 : Mean volume (linear m m)
      (fun z : Point => A z ^ 2 * gauss (d := 3) 1 z) := by
    have h := mean_linear_two m m
    exact h.congr (fun z => by dsimp [A]; rw [pow_two])
  have hAQ : Mean volume 0
      (fun z : Point => A z * Q z * gauss (d := 3) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin 3, ∑ j : Fin 3, B i j * 0)
        (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
          B i j * (linear m z * z i * z j * gauss (d := 3) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      simpa only [linear_e] using (mean_linear_three m (e i) (e j)).scale (B i j)
    have hv : (∑ i : Fin 3, ∑ j : Fin 3, B i j * 0) = 0 := by simp
    have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
        B i j * (linear m z * z i * z j * gauss (d := 3) 1 z)) =
        fun z => A z * Q z * gauss (d := 3) 1 z := by
      funext z
      simp [A, Q, quadratic, Fin.sum_univ_succ]
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hAcenter : Mean volume 0
      (fun z : Point => A z * (Q z - qbar) * gauss (d := 3) 1 z) := by
    have h := hAQ.sub (hA.scale qbar)
    exact (h.change_value (by simp)).congr (fun z => by simp [A]; ring)
  have hQ : Mean volume qbar (fun z : Point => Q z * gauss (d := 3) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin 3, ∑ j : Fin 3, B i j * (if i = j then 1 else 0))
        (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
          B i j * (z i * z j * gauss (d := 3) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      exact (mean_gauss_pair (d := 3) i j (by norm_num)).scale (B i j)
    have hv : (∑ i : Fin 3, ∑ j : Fin 3,
        B i j * (if i = j then 1 else 0)) = qbar := by
      simp [qbar, Matrix.trace, Fin.sum_univ_succ]
    have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3,
        B i j * (z i * z j * gauss (d := 3) 1 z)) =
        fun z => Q z * gauss (d := 3) 1 z := by
      funext z
      simp [Q, quadratic, Fin.sum_univ_succ]
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hQ2 : Mean volume (qbar ^ 2 + 2 * Matrix.trace (B * B))
      (fun z : Point => Q z ^ 2 * gauss (d := 3) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          B i j * B k l *
            ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
             (if i = k then 1 else 0) * (if j = l then 1 else 0) +
             (if i = l then 1 else 0) * (if j = k then 1 else 0)))
        (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          B i j * B k l * (z i * z j * z k * z l * gauss (d := 3) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      apply Mean.univ
      intro k
      apply Mean.univ
      intro l
      exact (ScoreMom28.mean_gauss_four (d := 3) i j k l).scale (B i j * B k l)
    have hv : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        B i j * B k l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
        qbar ^ 2 + 2 * Matrix.trace (B * B) := by
      simp [qbar, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, hbsym]
      ring
    have hf : (fun z : Point => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        B i j * B k l * (z i * z j * z k * z l * gauss (d := 3) 1 z)) =
        fun z => Q z ^ 2 * gauss (d := 3) 1 z := by
      funext z
      simp [Q, quadratic, Fin.sum_univ_succ]
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hQcenter2 : Mean volume (2 * Matrix.trace (B * B))
      (fun z : Point => (Q z - qbar) ^ 2 * gauss (d := 3) 1 z) := by
    have hconst := (mean_gauss 3 (by norm_num : (0:ℝ) < 1)).scale (qbar ^ 2)
    have h := (hQ2.sub (hQ.scale (2 * qbar))).add hconst
    exact (h.change_value (by ring)).congr (fun z => by ring)
  have hfinal := (hA2.add hAcenter).add (hQcenter2.scale (1/4))
  have hv : linear m m + 0 + (1/4) * (2 * Matrix.trace (B * B)) =
      linear m m + Matrix.trace (B * B) / 2 := by ring
  refine (hfinal.change_value hv).congr (fun z => ?_)
  simp [standardScoreQuad, A, Q]
  ring

def scoreQuadratic (P : Mat) (Y m : Point) (B : Mat) (X : Point) : ℝ :=
  vdot (score P Y X) m +
    (vdot (score P Y X) (B *ᵥ (score P Y X)) - Matrix.trace (P⁻¹ * B)) / 2

theorem covarianceSqrt_inverse_mul {P : Mat} (hP : P.PosDef) (z : Point) :
    P⁻¹ *ᵥ ((CFC.sqrt P) *ᵥ z) = (CFC.sqrt P)⁻¹ *ᵥ z := by
  let S : Mat := CFC.sqrt P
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

theorem quadratic_eq_vdot (B : Mat) (z : Point) :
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

theorem scoreQuadratic_sqrt_pullback {P : Mat} (hP : P.PosDef)
    (Y m : Point) (B : Mat) (z : Point) :
    scoreQuadratic P Y m B (Y + (CFC.sqrt P) *ᵥ z) =
      standardScoreQuad ((CFC.sqrt P)⁻¹ *ᵥ m)
        ((CFC.sqrt P)⁻¹ * B * (CFC.sqrt P)⁻¹) z := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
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

theorem normal_weighted_integral_change {P : Mat} (hP : P.PosDef)
    (f : Point → ℝ) (hf : Continuous f) :
    (∫ x : Point, f x * normal P 0 x) =
      (∫ z : Point, f ((CFC.sqrt P) *ᵥ z) * gauss (d := 3) 1 z) := by
  let S : Mat := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hSdet : S.det = Real.sqrt P.det := by simpa [S] using hdata.2.2
  have hSdetpos : 0 < S.det := hSdet.symm ▸ Real.sqrt_pos.2 hP.det_pos
  have hSdet0 : S.det ≠ 0 := hSdetpos.ne'
  have hmap : Measure.map S.mulVecLin (volume : Measure Point) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet0
    simpa [abs_of_pos hSdetpos] using hm
  have hchange :
      (∫ z : Point, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
        S.det⁻¹ * (∫ x : Point, f x * normal P 0 x) := by
    calc
      (∫ z : Point, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
          ∫ x : Point, f x * normal P 0 x ∂Measure.map S.mulVecLin volume := by
        symm
        exact integral_map (by fun_prop)
          ((hf.mul (normal_smooth P 0).continuous).aestronglyMeasurable)
      _ = ∫ x : Point, f x * normal P 0 x ∂(ENNReal.ofReal (S.det⁻¹) • volume) := by
        rw [hmap]
      _ = S.det⁻¹ * (∫ x : Point, f x * normal P 0 x) := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hSdetpos.le)]
  have hpull :
      (∫ z : Point, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
        S.det⁻¹ * (∫ z : Point, f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    calc
      (∫ z : Point, f (S *ᵥ z) * normal P 0 (S *ᵥ z)) =
          ∫ z : Point, S.det⁻¹ * (f (S *ᵥ z) * gauss (d := 3) 1 z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [normal_sqrt_pullback hP z, hSdet]
        ring
      _ = S.det⁻¹ * (∫ z : Point, f (S *ᵥ z) * gauss (d := 3) 1 z) :=
        integral_const_mul _ _
  have heq : S.det⁻¹ * (∫ x : Point, f x * normal P 0 x) =
      S.det⁻¹ * (∫ z : Point, f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    rw [← hchange, hpull]
  have hI := mul_left_cancel₀ (inv_ne_zero hSdet0) heq
  simpa [S] using hI

theorem normal_weighted_integrable_iff {P : Mat} (hP : P.PosDef)
    (f : Point → ℝ) (hf : Continuous f) :
    Integrable (fun x : Point => f x * normal P 0 x) ↔
      Integrable (fun z : Point => f ((CFC.sqrt P) *ᵥ z) * gauss (d := 3) 1 z) := by
  let S : Mat := CFC.sqrt P
  have hdata := covarianceSqrt_data P hP
  have hSdet : S.det = Real.sqrt P.det := by simpa [S] using hdata.2.2
  have hSdetpos : 0 < S.det := hSdet.symm ▸ Real.sqrt_pos.2 hP.det_pos
  have hSdet0 : S.det ≠ 0 := hSdetpos.ne'
  have hmap : Measure.map S.mulVecLin (volume : Measure Point) =
      ENNReal.ofReal (S.det⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hSdet0
    simpa [abs_of_pos hSdetpos] using hm
  let g : Point → ℝ := fun x => f x * normal P 0 x
  have hg : Continuous g := hf.mul (normal_smooth P 0).continuous
  have hscale : Integrable g volume ↔ Integrable g (Measure.map S.mulVecLin volume) := by
    rw [hmap]
    exact (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hSdetpos)) ENNReal.ofReal_ne_top).symm
  have hcomp : Integrable g (Measure.map S.mulVecLin volume) ↔
      Integrable (g ∘ S.mulVecLin) volume :=
    integrable_map_measure hg.aestronglyMeasurable (by fun_prop)
  have hpoint : ∀ z : Point,
      g (S *ᵥ z) = S.det⁻¹ * (f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    intro z
    dsimp [g]
    rw [normal_sqrt_pullback hP z, hSdet]
    ring
  have hcunit : IsUnit (S.det⁻¹) := isUnit_iff_ne_zero.mpr (inv_ne_zero hSdet0)
  have hconst : Integrable (fun z : Point => S.det⁻¹ *
        (f (S *ᵥ z) * gauss (d := 3) 1 z)) ↔
      Integrable (fun z : Point => f (S *ᵥ z) * gauss (d := 3) 1 z) :=
    integrable_const_mul_iff hcunit _
  have he : (g ∘ S.mulVecLin : Point → ℝ) = fun z =>
      S.det⁻¹ * (f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    funext z
    exact hpoint z
  have hcomp' : Integrable (g ∘ S.mulVecLin) volume ↔
      Integrable (fun z : Point => f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    rw [he]
    exact hconst
  have hfinal := hscale.trans (hcomp.trans hcomp')
  simpa [g, S] using hfinal

theorem mean_scoreQuadratic_sq_centered {P : Mat} (hP : P.PosDef)
    (m : Point) (B : Mat) (hB : Bᵀ = B) :
    Mean volume
      (vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2)
      (fun X : Point => scoreQuadratic P 0 m B X ^ 2 * normal P 0 X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  let C : Mat := L * B * L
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
  let f : Point → ℝ := fun X => scoreQuadratic P 0 m B X ^ 2
  have hf : Continuous f := by
    dsimp [f, scoreQuadratic, score, vdot]
    fun_prop
  have hstd := mean_standardScoreQuad_sq (L *ᵥ m) C hCsym
  have hpull (z : Point) : scoreQuadratic P 0 m B (S *ᵥ z) =
      standardScoreQuad (L *ᵥ m) C z := by
    have h := scoreQuadratic_sqrt_pullback hP 0 m B z
    simpa [S, L, C] using h
  have hstdFun : (fun z : Point => f (S *ᵥ z) * gauss (d := 3) 1 z) =
      (fun z : Point => standardScoreQuad (L *ᵥ m) C z ^ 2 * gauss (d := 3) 1 z) := by
    funext z
    dsimp [f]
    rw [hpull z]
  have hstdInt : Integrable
      (fun z : Point => f (S *ᵥ z) * gauss (d := 3) 1 z) := by
    rw [hstdFun]
    exact hstd.integrable
  have hactualInt : Integrable (fun X : Point => f X * normal P 0 X) := by
    have hiff := normal_weighted_integrable_iff hP f hf
    have hright : Integrable
        (fun z : Point => f ((CFC.sqrt P) *ᵥ z) * gauss (d := 3) 1 z) := by
      simpa [S] using hstdInt
    exact hiff.mpr hright
  have hval : linear (L *ᵥ m) (L *ᵥ m) + Matrix.trace (C * C) / 2 =
      vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := by
    rw [hlinval, htraceC]
  refine ⟨hactualInt, ?_⟩
  calc
    (∫ X : Point, f X * normal P 0 X) =
        ∫ z : Point, f (S *ᵥ z) * gauss (d := 3) 1 z := by
      simpa [S] using normal_weighted_integral_change hP f hf
    _ = ∫ z : Point, standardScoreQuad (L *ᵥ m) C z ^ 2 * gauss (d := 3) 1 z := by
      rw [hstdFun]
    _ = linear (L *ᵥ m) (L *ᵥ m) + Matrix.trace (C * C) / 2 := hstd.value
    _ = vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := hval

theorem mean_scoreQuadratic_sq {P : Mat} (hP : P.PosDef)
    (Y m : Point) (B : Mat) (hB : Bᵀ = B) :
    Mean volume
      (vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2)
      (fun X : Point => scoreQuadratic P Y m B X ^ 2 * normal P Y X) := by
  let gY : Point → ℝ := fun X => scoreQuadratic P Y m B X ^ 2 * normal P Y X
  let g0 : Point → ℝ := fun X => scoreQuadratic P 0 m B X ^ 2 * normal P 0 X
  have hc := mean_scoreQuadratic_sq_centered hP m B hB
  have hshift (x : Point) : gY (x + Y) = g0 x := by
    simp [gY, g0, scoreQuadratic, score, normal]
  have hchange : gY = fun x => g0 (x - Y) := by
    funext x
    have h := hshift (x - Y)
    simpa using h
  have hcomp : Integrable (fun x : Point => g0 (x + -Y)) :=
    (measurePreserving_add_right volume (-Y)).integrable_comp_of_integrable hc.integrable
  have hgy : Integrable gY := by
    have he : (fun x : Point => g0 (x + -Y)) = gY := by
      simpa [sub_eq_add_neg] using hchange.symm
    simpa only [he] using hcomp
  refine ⟨hgy, ?_⟩
  calc
    (∫ x : Point, gY x) = ∫ x : Point, g0 (x - Y) := by rw [hchange]
    _ = ∫ x : Point, g0 x := integral_sub_right_eq_self g0 Y
    _ = vdot m (P⁻¹ *ᵥ m) + Matrix.trace (B * P⁻¹ * B * P⁻¹) / 2 := hc.value

theorem mean_score_test {P : Mat} (hP : P.PosDef) (Y : Point)
    (f : Point → ℝ) (hf : Continuous f) (a : ℝ)
    (hstd : Mean volume a (fun z : Point => f ((CFC.sqrt P)⁻¹ *ᵥ z) *
      gauss (d := 3) 1 z)) :
    Mean volume a (fun X : Point => f (score P Y X) * normal P Y X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  let f0 : Point → ℝ := fun X => f (score P 0 X)
  have hf0 : Continuous f0 := by
    dsimp [f0, score]
    fun_prop
  have hscore0 (z : Point) : score P 0 (S *ᵥ z) = L *ᵥ z := by
    simpa [S, L, score] using covarianceSqrt_inverse_mul hP z
  have hstd0 : Mean volume a
      (fun z : Point => f0 (S *ᵥ z) * gauss (d := 3) 1 z) := by
    have hfEq : (fun z : Point => f0 (S *ᵥ z) * gauss (d := 3) 1 z) =
        (fun z : Point => f (L *ᵥ z) * gauss (d := 3) 1 z) := by
      funext z
      simp [f0, hscore0]
    exact hstd.congr (fun z => (congrFun hfEq z).symm)
  have hcenterInt : Integrable (fun X : Point => f0 X * normal P 0 X) := by
    apply (normal_weighted_integrable_iff hP f0 hf0).mpr
    simpa [S, L] using hstd0.integrable
  have hcenter : Mean volume a (fun X : Point => f0 X * normal P 0 X) := by
    refine ⟨hcenterInt, ?_⟩
    calc
      (∫ X : Point, f0 X * normal P 0 X) =
          ∫ z : Point, f0 (S *ᵥ z) * gauss (d := 3) 1 z := by
        simpa [S] using normal_weighted_integral_change hP f0 hf0
      _ = a := hstd0.value
  let gY : Point → ℝ := fun X => f (score P Y X) * normal P Y X
  let g0 : Point → ℝ := fun X => f0 X * normal P 0 X
  have hshift (x : Point) : gY (x + Y) = g0 x := by
    simp [gY, g0, f0, score, normal]
  have hchange : gY = fun x => g0 (x - Y) := by
    funext x
    have h := hshift (x - Y)
    simpa using h
  have hcomp : Integrable (fun x : Point => g0 (x + -Y)) :=
    (measurePreserving_add_right volume (-Y)).integrable_comp_of_integrable hcenter.integrable
  have hgy : Integrable gY := by
    have he : (fun x : Point => g0 (x + -Y)) = gY := by
      simpa [sub_eq_add_neg] using hchange.symm
    simpa only [he] using hcomp
  refine ⟨hgy, ?_⟩
  calc
    (∫ x : Point, gY x) = ∫ x : Point, g0 (x - Y) := by rw [hchange]
    _ = ∫ x : Point, g0 x := integral_sub_right_eq_self g0 Y
    _ = a := hcenter.value

theorem linear_score_coord (L : Mat) (hL : L.IsSymm) (i : Fin 3) (z : Point) :
    linear (L *ᵥ e i) z = (L *ᵥ z) i := by
  calc
    linear (L *ᵥ e i) z = vdot (L *ᵥ e i) z := rfl
    _ = vdot z (L *ᵥ e i) := by
      change (L *ᵥ e i) ⬝ᵥ z = z ⬝ᵥ (L *ᵥ e i)
      exact dotProduct_comm _ _
    _ = vdot (e i) (L *ᵥ z) := hL.dotProduct_mulVec_comm.symm
    _ = (L *ᵥ z) i := by simp [vdot, e]

theorem score_coeff_dot {P : Mat} (hP : P.PosDef) (i j : Fin 3) :
    linear ((CFC.sqrt P)⁻¹ *ᵥ e i) ((CFC.sqrt P)⁻¹ *ᵥ e j) = (P⁻¹) i j := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hsq : S * S = P := by simpa [S, pow_two] using hdata.1
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hLsq : L * L = P⁻¹ := by
    dsimp [L]
    rw [← hsq, Matrix.mul_inv_rev]
  calc
    linear (L *ᵥ e i) (L *ᵥ e j) = vdot (L *ᵥ e i) (L *ᵥ e j) := rfl
    _ = vdot (e i) (L *ᵥ (L *ᵥ e j)) := by
      change (L *ᵥ e i) ⬝ᵥ (L *ᵥ e j) = (e i) ⬝ᵥ L *ᵥ (L *ᵥ e j)
      calc
        (L *ᵥ e i) ⬝ᵥ (L *ᵥ e j) = (L *ᵥ e j) ⬝ᵥ (L *ᵥ e i) := dotProduct_comm _ _
        _ = (e i) ⬝ᵥ L *ᵥ (L *ᵥ e j) :=
          (hLsym.dotProduct_mulVec_comm (x := e i) (y := L *ᵥ e j)).symm
    _ = vdot (e i) (P⁻¹ *ᵥ e j) := by rw [Matrix.mulVec_mulVec, hLsq]
    _ = (P⁻¹) i j := by simp [vdot, e, Matrix.mulVec, dotProduct]

theorem score_mean_one {P : Mat} (hP : P.PosDef) (Y : Point) (i : Fin 3) :
    Mean volume 0 (fun X : Point => score P Y X i * normal P Y X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_one (L *ᵥ e i)
  have hstd : Mean volume 0
      (fun z : Point => (L *ᵥ z) i * gauss (d := 3) 1 z) :=
    hs.congr (fun z => by rw [linear_score_coord L hLsym i z])
  have hf : Continuous (fun s : Point => s i) := continuous_apply i
  have hstd' : Mean volume 0
      (fun z : Point => (((CFC.sqrt P)⁻¹ *ᵥ z) i) * gauss (d := 3) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i) hf 0 hstd'

theorem score_mean_two {P : Mat} (hP : P.PosDef) (Y : Point)
    (i j : Fin 3) :
    Mean volume (P⁻¹ i j)
      (fun X : Point => score P Y X i * score P Y X j * normal P Y X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_two (L *ᵥ e i) (L *ᵥ e j)
  have hval : linear (L *ᵥ e i) (L *ᵥ e j) = P⁻¹ i j := by
    simpa [S, L] using score_coeff_dot hP i j
  have hstd : Mean volume (P⁻¹ i j)
      (fun z : Point => (L *ᵥ z) i * (L *ᵥ z) j * gauss (d := 3) 1 z) := by
    have hv := hs.change_value hval
    exact hv.congr (fun z => by rw [linear_score_coord L hLsym i z,
      linear_score_coord L hLsym j z])
  have hf : Continuous (fun s : Point => s i * s j) := (continuous_apply i).mul (continuous_apply j)
  have hstd' : Mean volume (P⁻¹ i j)
      (fun z : Point => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        gauss (d := 3) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i * s j) hf (P⁻¹ i j) hstd'

theorem score_mean_three {P : Mat} (hP : P.PosDef) (Y : Point)
    (i j k : Fin 3) :
    Mean volume 0
      (fun X : Point => score P Y X i * score P Y X j * score P Y X k * normal P Y X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_three (L *ᵥ e i) (L *ᵥ e j) (L *ᵥ e k)
  have hstd : Mean volume 0
      (fun z : Point => (L *ᵥ z) i * (L *ᵥ z) j * (L *ᵥ z) k *
        gauss (d := 3) 1 z) := by
    exact hs.congr (fun z => by
      rw [linear_score_coord L hLsym i z, linear_score_coord L hLsym j z,
        linear_score_coord L hLsym k z])
  have hf : Continuous (fun s : Point => s i * s j * s k) := by fun_prop
  have hstd' : Mean volume 0
      (fun z : Point => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        ((CFC.sqrt P)⁻¹ *ᵥ z) k * gauss (d := 3) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y (fun s => s i * s j * s k) hf 0 hstd'

theorem score_mean_four {P : Mat} (hP : P.PosDef) (Y : Point)
    (i j k l : Fin 3) :
    Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun X : Point => score P Y X i * score P Y X j * score P Y X k *
        score P Y X l * normal P Y X) := by
  let S : Mat := CFC.sqrt P
  let L : Mat := S⁻¹
  have hdata := covarianceSqrt_data P hP
  have hSsym : S.IsSymm := by simpa [S] using hdata.2.1.isSymm
  have hLsym : L.IsSymm := by
    dsimp [L]
    exact hSsym.inv
  have hs := mean_linear_four (L *ᵥ e i) (L *ᵥ e j) (L *ᵥ e k) (L *ᵥ e l)
  have hval :
      linear (L *ᵥ e i) (L *ᵥ e j) * linear (L *ᵥ e k) (L *ᵥ e l) +
      linear (L *ᵥ e i) (L *ᵥ e k) * linear (L *ᵥ e j) (L *ᵥ e l) +
      linear (L *ᵥ e i) (L *ᵥ e l) * linear (L *ᵥ e j) (L *ᵥ e k) =
      (P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k) := by
    rw [show linear (L *ᵥ e i) (L *ᵥ e j) = P⁻¹ i j by
      simpa [S, L] using score_coeff_dot hP i j,
      show linear (L *ᵥ e k) (L *ᵥ e l) = P⁻¹ k l by
      simpa [S, L] using score_coeff_dot hP k l,
      show linear (L *ᵥ e i) (L *ᵥ e k) = P⁻¹ i k by
      simpa [S, L] using score_coeff_dot hP i k,
      show linear (L *ᵥ e j) (L *ᵥ e l) = P⁻¹ j l by
      simpa [S, L] using score_coeff_dot hP j l,
      show linear (L *ᵥ e i) (L *ᵥ e l) = P⁻¹ i l by
      simpa [S, L] using score_coeff_dot hP i l,
      show linear (L *ᵥ e j) (L *ᵥ e k) = P⁻¹ j k by
      simpa [S, L] using score_coeff_dot hP j k]
  have hstd : Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun z : Point => (L *ᵥ z) i * (L *ᵥ z) j * (L *ᵥ z) k * (L *ᵥ z) l *
        gauss (d := 3) 1 z) := by
    have hv := hs.change_value hval
    exact hv.congr (fun z => by
      rw [linear_score_coord L hLsym i z, linear_score_coord L hLsym j z,
        linear_score_coord L hLsym k z, linear_score_coord L hLsym l z])
  have hf : Continuous (fun s : Point => s i * s j * s k * s l) := by fun_prop
  have hstd' : Mean volume
      ((P⁻¹ i j) * (P⁻¹ k l) + (P⁻¹ i k) * (P⁻¹ j l) + (P⁻¹ i l) * (P⁻¹ j k))
      (fun z : Point => ((CFC.sqrt P)⁻¹ *ᵥ z) i * ((CFC.sqrt P)⁻¹ *ᵥ z) j *
        ((CFC.sqrt P)⁻¹ *ᵥ z) k * ((CFC.sqrt P)⁻¹ *ᵥ z) l * gauss (d := 3) 1 z) := by
    simpa [S, L] using hstd
  simpa [score] using mean_score_test hP Y
    (fun s => s i * s j * s k * s l) hf _ hstd'

end TriGauss
end
end Landau.Sharp
