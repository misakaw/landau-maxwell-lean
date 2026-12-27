module
public import Sharp.FullMatrix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Angular MeasureTheory
open scoped MatrixOrder Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}

/-- Frobenius square of the symmetric part of a real matrix. -/
def symmetricEnergy (A : Mat d) : ℝ :=
  ∑ i, ∑ j, ((A i j + A j i) / 2) ^ 2

/-- The non-isotropic symmetric part left over after removing the trace mode. -/
def symmetricTraceSpread (A : Mat d) : ℝ :=
  symmetricEnergy A - A.trace ^ 2 / (d : ℝ)

/-- Exact decomposition behind `skew_trace`: the skew part is fixed by the
rank-two wedge, while every unused symmetric matrix mode appears as a
nonnegative trace-free Frobenius remainder. -/
theorem skew_trace_decomposition (A : Mat d) (v z : Space d) (r : ℝ)
    (he : ∀ i j, A i j - A j i = r * (v i * z j - v j * z i)) :
    (A * A).trace = A.trace ^ 2 / (d : ℝ) - r ^ 2 * areaSq v z / 2 +
      symmetricTraceSpread A := by
  have htrace : (A * A).trace = ∑ i, ∑ j, A i j * A j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hterm (i j : Fin d) : A i j * A j i =
      ((A i j + A j i) / 2) ^ 2 -
        (r / 2 * (v i * z j - v j * z i)) ^ 2 := by
    have hskew : (A i j - A j i) / 2 =
        r / 2 * (v i * z j - v j * z i) := by rw [he i j]; ring
    calc
      A i j * A j i = ((A i j + A j i) / 2) ^ 2 -
          ((A i j - A j i) / 2) ^ 2 := by ring
      _ = _ := by rw [hskew]
  have hwedge : (∑ i, ∑ j,
      (r / 2 * (v i * z j - v j * z i)) ^ 2) =
      r ^ 2 * areaSq v z / 2 := by
    have hwterm (i j : Fin d) :
        (r / 2 * (v i * z j - v j * z i)) ^ 2 =
          (r ^ 2 / 4) * (v i * z j - v j * z i) ^ 2 := by ring
    calc
      (∑ i, ∑ j, (r / 2 * (v i * z j - v j * z i)) ^ 2) =
          (r ^ 2 / 4) * ∑ i, ∑ j, (v i * z j - v j * z i) ^ 2 := by
        simp_rw [hwterm]
        simp only [← Finset.mul_sum]
      _ = r ^ 2 * areaSq v z / 2 := by
        rw [areaSq_eq]
        unfold half
        ring
  calc
    (A * A).trace = ∑ i, ∑ j, A i j * A j i := htrace
    _ = symmetricEnergy A - r ^ 2 * areaSq v z / 2 := by
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib]
      dsimp [symmetricEnergy]
      rw [hwedge]
    _ = A.trace ^ 2 / (d : ℝ) - r ^ 2 * areaSq v z / 2 +
        symmetricTraceSpread A := by
      dsimp [symmetricTraceSpread]
      ring

/-- The trace-free symmetric remainder in `skew_trace_decomposition` is
nonnegative. -/
theorem symmetricTraceSpread_nonneg (hd : 0 < d) (A : Mat d)
    (v z : Space d) (r : ℝ)
    (he : ∀ i j, A i j - A j i = r * (v i * z j - v j * z i)) :
    0 ≤ symmetricTraceSpread A := by
  have hs := skew_trace hd A v z r he
  rw [skew_trace_decomposition A v z r he] at hs
  linarith

private theorem costwork_factor {A : Mat d} (hp : A.PosDef) :
    ∃ C : Mat d, Cᵀ * C = A := by
  let C := CFC.sqrt A
  have hc : Cᵀ = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  exact ⟨C, by rw [hc]; exact CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg⟩

private theorem costwork_factor_pair {A C : Mat d} (h : Cᵀ * C = A)
    (v z : Space d) : dot (C *ᵥ v) (C *ᵥ z) = dot v (A *ᵥ z) := by
  change (C *ᵥ v) ⬝ᵥ C *ᵥ z = v ⬝ᵥ A *ᵥ z
  rw [← h, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

private theorem costwork_cycle (A B : Mat d) (a : ℝ) :
    (A * B - a • (1 : Mat d)).trace = (B * A - a • (1 : Mat d)).trace ∧
    ((A * B - a • (1 : Mat d)) * (A * B - a • (1 : Mat d))).trace =
      ((B * A - a • (1 : Mat d)) * (B * A - a • (1 : Mat d))).trace := by
  have h : (A * B * (A * B)).trace = (B * A * (B * A)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm _ B]
    simp only [mul_assoc]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, h, Matrix.trace_mul_comm A B, and_self]

/-- Weighted version of the exact skew-trace decomposition.  Here `B` is the
symmetric-square-root conjugate from the diffusion factorization.  Thus the
nonnegative term is a concrete Hessian/score remainder, rather than an
unspecified scalar slack. -/
theorem weighted_skew_trace_remainder (H A : Mat d)
    (hH : Hᵀ = H) (hA : A.PosDef) (v z : Space d) (r a : ℝ) :
    let p := A *ᵥ z
    let G := H * A + r • Matrix.vecMulVec v p - a • (1 : Mat d)
    let C := CFC.sqrt A
    let B := C * ((H + r • Matrix.vecMulVec v z) * Cᵀ) - a • (1 : Mat d)
    (G * G).trace = G.trace ^ 2 / (d : ℝ) -
      r ^ 2 * (dot v (A *ᵥ v) * dot z p - dot v p ^ 2) / 2 +
        symmetricTraceSpread B := by
  let p := A *ᵥ z
  let C := CFC.sqrt A
  let L := H + r • Matrix.vecMulVec v z
  let B := C * (L * Cᵀ) - a • (1 : Mat d)
  let G := H * A + r • Matrix.vecMulVec v p - a • (1 : Mat d)
  have hC : Cᵀ * C = A := by
    have hc : Cᵀ = C := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    rw [hc]
    exact CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hsym : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  have hL : L * Cᵀ * C = H * A + r • Matrix.vecMulVec v (A *ᵥ z) := by
    have hza : z ᵥ* A = A *ᵥ z :=
      (congrArg (fun M => z ᵥ* M) hsym).symm.trans (Matrix.vecMul_transpose A z)
    rw [mul_assoc, hC]
    unfold L
    rw [add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, hza]
  have hB : B = C * H * Cᵀ + r • Matrix.vecMulVec (C *ᵥ v) (C *ᵥ z) -
      a • (1 : Mat d) := by
    unfold B L
    rw [← mul_assoc, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  have hT : (C * H * Cᵀ)ᵀ = C * H * Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH, mul_assoc]
  have he (i j : Fin d) : B i j - B j i =
      r * ((C *ᵥ v) i * (C *ᵥ z) j - (C *ᵥ v) j * (C *ᵥ z) i) := by
    have ht : (C * H * Cᵀ) j i = (C * H * Cᵀ) i j :=
      congrArg (fun U : Mat d => U i j) hT
    simp only [hB, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, ht, Matrix.one_apply, eq_comm (a := j) (b := i)]
    ring
  have hdecomp := skew_trace_decomposition B (C *ᵥ v) (C *ᵥ z) r he
  obtain ⟨h₁, h₂⟩ := costwork_cycle (L * Cᵀ) C a
  rw [hL] at h₁ h₂
  rw [areaSq, costwork_factor_pair hC, costwork_factor_pair hC,
    costwork_factor_pair hC] at hdecomp
  dsimp only
  rw [h₁, h₂]
  exact hdecomp

/-- The weighted remainder is nonnegative, with no extra commutation
assumption between the Hessian and diffusion matrices. -/
theorem weighted_symmetricTraceSpread_nonneg (hd : 0 < d) (H A : Mat d)
    (hH : Hᵀ = H) (hA : A.PosDef) (v z : Space d) (r a : ℝ) :
    let C := CFC.sqrt A
    let B := C * ((H + r • Matrix.vecMulVec v z) * Cᵀ) - a • (1 : Mat d)
    0 ≤ symmetricTraceSpread B := by
  have hle := weighted_skew_trace hd H A hH hA v z r a
  have heq := weighted_skew_trace_remainder H A hH hA v z r a
  dsimp only at hle heq
  linarith

/-- The full diffusion estimate with its trace-free symmetric remainder kept.
The original `fullMatrix_trace` drops precisely this nonnegative term after
the diffusion-form comparison. -/
theorem fullMatrix_trace_remainder (M v p : Space d) (H : Mat d)
    (hH : Hᵀ = H) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (hm : ∀ i, 0 < M i)
    (hc : ∀ z, diagonalForm M v * dot z z ≤
       (dot v v + b) * (diagonalForm M z + areaSq v z / q)) :
    let A := fullMatrix M v q
    let z := A⁻¹ *ᵥ p
    let C := CFC.sqrt A
    let B := C * ((H + q⁻¹ • Matrix.vecMulVec v z) * Cᵀ) -
      (dot v p / q) • (1 : Mat d)
    let G := rateMatrix M v p H q
    G.trace ^ 2 / (d : ℝ) - (areaSq v p + b * dot p p) / (2 * q ^ 2) +
      symmetricTraceSpread B ≤ (G * G).trace := by
  let A := fullMatrix M v q
  let z := A⁻¹ *ᵥ p
  let C := CFC.sqrt A
  let B := C * ((H + q⁻¹ • Matrix.vecMulVec v z) * Cᵀ) -
    (dot v p / q) • (1 : Mat d)
  let G := rateMatrix M v p H q
  have hA : A.PosDef := fullMatrix_pos M v hq hm
  have hp : A *ᵥ z = p := by
    unfold z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hv : dot v (A *ᵥ v) = diagonalForm M v := by
    rw [fullMatrix_form, areaSq, pow_two, sub_self, zero_div, add_zero]
  have hrem := weighted_skew_trace_remainder H A hH hA v z q⁻¹ (dot v p / q)
  dsimp only at hrem
  rw [hp, hv] at hrem
  have he : dot z p = diagonalForm M z + areaSq v z / q := by
    rw [← hp, fullMatrix_form]
  have hzp : 0 ≤ dot z p := by
    rw [he]
    exact add_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hm i).le (sq_nonneg _)) (div_nonneg (areaSq_nonneg v z) hq.le)
  have hv' : 0 ≤ diagonalForm M v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
  have hcp : diagonalForm M v * dot z p ≤ (dot v v + b) * dot p p := by
    by_cases hs : dot z p = 0
    · rw [hs, mul_zero]
      exact mul_nonneg (add_nonneg (dot_square_nonneg v) hb) (dot_square_nonneg p)
    have hh := hc z
    rw [← he] at hh
    have hw := areaSq_nonneg z p
    unfold areaSq at hw
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hzp (Ne.symm hs))
    linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp hw) hv',
      mul_le_mul_of_nonneg_right hh (dot_square_nonneg p)]
  have hW : diagonalForm M v * dot z p - dot v p ^ 2 ≤
      areaSq v p + b * dot p p := by
    unfold areaSq
    nlinarith [hcp]
  have hW' : (diagonalForm M v * dot z p - dot v p ^ 2) / (2 * q ^ 2) ≤
      (areaSq v p + b * dot p p) / (2 * q ^ 2) :=
    div_le_div_of_nonneg_right hW (by positivity)
  have heq : q⁻¹ ^ 2 * (diagonalForm M v * dot z p - dot v p ^ 2) / 2 =
      (diagonalForm M v * dot z p - dot v p ^ 2) / (2 * q ^ 2) := by
    field_simp
  rw [heq] at hrem
  dsimp only
  unfold rateMatrix
  linarith [hrem, hW']

/-- In each coordinate plane the mixed correction is exactly a score paired
with a rotated score derivative, weighted by the diffusion contrast. -/
theorem crossCost_score_rotation {u : Space d → ℝ} (M : Space d)
    [IsProbabilityMeasure (law u)]
    (h : Regular u) (i j : Fin d) :
    crossCost u M i j = -(M i - M j) *
      bracket u (D j u) (D i (rot i j u)) := by
  unfold crossCost coupling
  rw [(h.identity_seven i j).1]
  ring

/-- Cauchy pricing of one mixed plane: its squared loss is controlled by the
diffusion contrast, the score energy on one axis, and the rotated gradient
energy on the other. -/
theorem crossCost_square_bound {u : Space d → ℝ} (M : Space d)
    [IsProbabilityMeasure (law u)]
    (h : Regular u) (i j : Fin d) :
    (crossCost u M i j) ^ 2 ≤ (M i - M j) ^ 2 *
      (info u j * planeGradient u i j i) := by
  have hc := cs (h.score j) (h.grad i j i)
  have hc' : (bracket u (D j u) (D i (rot i j u))) ^ 2 ≤
      info u j * planeGradient u i j i := by
    simpa [info, planeGradient] using hc
  calc
    (crossCost u M i j) ^ 2 = (M i - M j) ^ 2 *
        (bracket u (D j u) (D i (rot i j u))) ^ 2 := by
      rw [crossCost_score_rotation M h i j]
      ring
    _ ≤ (M i - M j) ^ 2 * (info u j * planeGradient u i j i) :=
      mul_le_mul_of_nonneg_left hc' (sq_nonneg _)

#print axioms skew_trace_decomposition
#print axioms symmetricTraceSpread_nonneg
#print axioms weighted_skew_trace_remainder
#print axioms weighted_symmetricTraceSpread_nonneg
#print axioms fullMatrix_trace_remainder
#print axioms crossCost_score_rotation
#print axioms crossCost_square_bound

end
end Landau.Sharp
