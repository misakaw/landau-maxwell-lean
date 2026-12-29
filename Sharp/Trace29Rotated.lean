module
public import Sharp.Trace29Transport

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators

def frobeniusSq {d : ℕ} (A : Mat d) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

theorem weighted_square_bound {ι : Type*} [Fintype ι] (w b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * b i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (b i) ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i => w i) (g := fun i => w i * b i ^ 2)
    (r := fun i => w i * b i)
    (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => by nlinarith [sq_nonneg (b i), hw i])
  simpa using h

theorem weighted_frobenius_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (B : ι → Mat d) (δ y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwy : ∑ i, w i ≤ y)
    (hBsym : ∀ i, Matrix.transpose (B i) = B i)
    (hBsq : ∀ i, frobeniusSq (B i) ≤ δ ^ 2) :
    Matrix.trace ((∑ i, w i • B i) * (∑ i, w i • B i)) ≤ δ ^ 2 * y ^ 2 := by
  let A : Mat d := ∑ i, w i • B i
  have hAsym : Matrix.transpose A = A := by
    dsimp [A]
    simp only [Matrix.transpose_sum, Matrix.transpose_smul]
    congr 1
    funext i
    rw [hBsym i]
  have htrace : Matrix.trace (A*A) = frobeniusSq A := by
    have hsym (r s : Fin d) : A s r = A r s := by
      have he := congrArg (fun M : Mat d => M r s) hAsym
      simpa [Matrix.transpose_apply] using he
    simp [frobeniusSq, Matrix.trace, Matrix.mul_apply, hsym, pow_two]
  have hentry (r s : Fin d) :
      (A r s) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (B i r s) ^ 2 := by
    dsimp [A]
    simpa using weighted_square_bound w (fun i => B i r s) hw
  have hsum : frobeniusSq A ≤ (∑ i, w i) * ∑ i, w i * frobeniusSq (B i) := by
    let D := ∑ i, w i
    have hcomm : (∑ r : Fin d, ∑ s : Fin d, ∑ i, w i * (B i r s)^2) =
        ∑ i, w i * frobeniusSq (B i) := by
      calc
        _ = ∑ r : Fin d, ∑ i, ∑ s : Fin d, w i * (B i r s)^2 := by
          apply Finset.sum_congr rfl
          intro r hr
          exact Finset.sum_comm
        _ = ∑ i, ∑ r : Fin d, ∑ s : Fin d, w i * (B i r s)^2 := by
          exact Finset.sum_comm
        _ = _ := by
          simp_rw [← Finset.mul_sum]
          rfl
    calc
      _ ≤ ∑ r, ∑ s, (∑ i, w i) * ∑ i, w i * (B i r s) ^ 2 := by
        unfold frobeniusSq
        apply Finset.sum_le_sum
        intro r hr
        apply Finset.sum_le_sum
        intro s hs
        exact hentry r s
      _ = D * ∑ r, ∑ s, ∑ i, w i * (B i r s)^2 := by
        simp [D, Finset.mul_sum]
      _ = D * ∑ i, w i * frobeniusSq (B i) := by rw [hcomm]
  have hδsum : ∑ i, w i * frobeniusSq (B i) ≤ δ ^ 2 * ∑ i, w i := by
    calc
      _ ≤ ∑ i, w i * δ ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hBsq i) (hw i)
      _ = δ ^ 2 * ∑ i, w i := by
        simp [Finset.sum_mul, mul_comm]
  have htotal : frobeniusSq A ≤ δ ^ 2 * (∑ i, w i) ^ 2 := by
    have hmass : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
    nlinarith [mul_le_mul_of_nonneg_left hδsum hmass]
  change Matrix.trace (A*A) ≤ δ ^ 2 * y ^ 2
  rw [htrace]
  have hmass0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hmassSq : (∑ i, w i) ^ 2 ≤ y ^ 2 := by nlinarith [hwy]
  exact htotal.trans (mul_le_mul_of_nonneg_left hmassSq (sq_nonneg δ))

end Landau.Sharp.Trace29
end
