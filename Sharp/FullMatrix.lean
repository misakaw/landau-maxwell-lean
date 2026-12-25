module
public import Sharp.SkewTrace
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}


/-- The full spatial diffusion including the angular fields. -/
def fullMatrix (M v : Space d) (q : ℝ) : Mat d :=
  Matrix.diagonal M + q⁻¹ • (dot v v • (1 : Mat d) - Matrix.vecMulVec v v)

/-- The matrix entering the Fisher identity. -/
def rateMatrix (M v p : Space d) (H : Mat d) (q : ℝ) : Mat d :=
  H * fullMatrix M v q + q⁻¹ • Matrix.vecMulVec v p - (dot v p / q) • (1 : Mat d)

theorem fullMatrix_apply (M v z : Space d) (q : ℝ) (i : Fin d) :
    (fullMatrix M v q *ᵥ z) i =
      M i * z i + q⁻¹ * (dot v v * z i - v i * dot v z) := by
  simp only [fullMatrix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_diagonal,Matrix.vecMulVec_mulVec,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  change M i * z i + q⁻¹ * (dot v v * z i - v i * dot v z) = _
  rfl

theorem fullMatrix_form (M v z : Space d) (q : ℝ) :
    dot z (fullMatrix M v q *ᵥ z) = diagonalForm M z + areaSq v z / q := by
  have he (i : Fin d) : z i * (fullMatrix M v q *ᵥ z) i =
      M i * z i ^ 2 + q⁻¹ * (dot v v * (z i * z i) - dot v z * (v i * z i)) := by
    rw [fullMatrix_apply]
    ring
  change (∑ i, z i * (fullMatrix M v q *ᵥ z) i) = _
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  unfold diagonalForm areaSq dot
  ring

theorem fullMatrix_pos (M v : Space d) {q : ℝ} (hq : 0 < q) (hm : ∀ i, 0 < M i) :
    (fullMatrix M v q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [fullMatrix,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.diagonal_transpose,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_vecMulVec]
  intro z hz
  rw [star_trivial]
  change 0 < dot z (fullMatrix M v q *ᵥ z)
  rw [fullMatrix_form]
  apply add_pos_of_pos_of_nonneg _ (div_nonneg (areaSq_nonneg _ _) hq.le)
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (hm i) (sq_pos_of_ne_zero hi)⟩

theorem thermal_strict {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) : thermalFactor d t < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (relaxationRate_pos hd)) ht)

theorem prescribed_strict {μ : Measure (Space d)} (hd : 2 ≤ d) (hm : Standard μ)
    {t : ℝ} (ht : 0 < t) (i : Fin d) : 0 < prescribed μ t i := by
  unfold prescribed
  linarith only [thermal_strict hd ht,
    mul_nonneg (thermalFactor_pos d t).le (hm.diffusivity_nonneg hd i)]

/-- Pass from a quadratic-form estimate to the skew correction by
taking z to be the exact preimage of the score. -/
theorem fullMatrix_trace (hd : 0 < d) (M v p : Space d) (H : Mat d)
    (hH : Hᵀ = H) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hm : ∀ i, 0 < M i)
    (hc : ∀ z, diagonalForm M v * dot z z ≤
       (dot v v + b) * (diagonalForm M z + areaSq v z / q)) :
    let G := rateMatrix M v p H q
    G.trace ^ 2 / (d:ℝ) - (areaSq v p + b * dot p p) / (2*q^2) ≤ (G*G).trace := by
  let A := fullMatrix M v q
  have hA : A.PosDef := fullMatrix_pos M v hq hm
  let z := A⁻¹ *ᵥ p
  have hp : A *ᵥ z = p := by
    unfold z
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),Matrix.one_mulVec]
  have hv : dot v (A *ᵥ v) = diagonalForm M v := by
    rw [fullMatrix_form,areaSq,pow_two,sub_self,zero_div,add_zero]
  have h₀ := weighted_skew_trace hd H A hH hA v z q⁻¹ (dot v p / q)
  dsimp only at h₀ ⊢
  rw [hp,hv] at h₀
  have he : dot z p = diagonalForm M z + areaSq v z / q := by
    rw [← hp,fullMatrix_form]
  have hzp : 0 ≤ dot z p := by
    rw [he]
    exact add_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hm i).le (sq_nonneg _)) (div_nonneg (areaSq_nonneg v z) hq.le)
  have hv' : 0 ≤ diagonalForm M v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
  have hcp : diagonalForm M v * dot z p ≤ (dot v v + b) * dot p p := by
    by_cases hs : dot z p = 0
    · rw [hs,mul_zero]
      exact mul_nonneg (add_nonneg (dot_square_nonneg v) hb) (dot_square_nonneg p)
    have hh := hc z
    rw [← he] at hh
    have hw := areaSq_nonneg z p
    unfold areaSq at hw
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hzp (Ne.symm hs))
    linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp hw) hv',
      mul_le_mul_of_nonneg_right hh (dot_square_nonneg p)]
  refine le_trans (sub_le_sub_left ?_ _) h₀
  rw [show q⁻¹^2 * (diagonalForm M v * dot z p - dot v p ^ 2) / 2 =
    (diagonalForm M v * dot z p - dot v p ^ 2)/(2*q^2) by field_simp]
  exact div_le_div_of_nonneg_right (by unfold areaSq; linarith only [hcp]) (by positivity)

/-- Matrix bound for the original normalized Maxwell flow at any positive time. -/
theorem maxwell_trace {μ : Measure (Space d)} (hd : 2 ≤ d) (hm : Standard μ)
    {t : ℝ} (ht : 0 < t) (v p : Space d) (H : Mat d) (hH : Hᵀ = H) :
    let G := rateMatrix (prescribed μ t) v p H (order d)
    G.trace ^ 2 / (d:ℝ) -
      (areaSq v p + (d:ℝ) * thermalFactor d t * dot p p) / (2*(order d)^2) ≤
      (G*G).trace :=
  fullMatrix_trace (by omega) _ _ _ _ hH (order_pos hd)
    (mul_nonneg (Nat.cast_nonneg _) (thermalFactor_pos _ _).le)
    (prescribed_strict hd hm ht) (prescribed_form hd hm ht.le v)

#print axioms fullMatrix_pos
#print axioms fullMatrix_trace
#print axioms maxwell_trace
end
end Landau.Sharp
