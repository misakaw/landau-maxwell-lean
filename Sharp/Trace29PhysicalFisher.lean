module
public import Sharp.Trace29MixtureFisher
public import Sharp.Trace29PhysicalUpper
public import Sharp.Trace29Beta

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators MatrixOrder

/-- Feed the physical covariance interpolation into the finite rotated
mixture estimate. The step trace fixes `tr Q`, the component bound fixes the
largest eigenvalue, and `sum l ≤ y` supplies the trace threshold for β. -/
theorem physical_rotated_mixture_fisher_bound {d : ℕ} [NeZero d]
    {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ₀ j θ ε : ℝ) (a : Fin d → ℝ) (y : ℝ)
    (hd : 2 ≤ d) (hj : j * ((d : ℝ) - 1) = 1) (hj0 : 0 ≤ j)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε : 0 ≤ ε) (hy : 0 < y)
    (hak : a k = 0) (hasum : ∑ b, a b = 0)
    (hasq : ∑ b, a b ^ 2 ≤ ε ^ 2)
    (hw : ∑ i, w i = y) (hl : ∀ i, 0 ≤ l i) (hly : ∑ i, l i ≤ y)
    (ha : ∀ b, a b ≤ j * δ₀)
    (hO : ∀ i, Matrix.transpose (O i) * O i = (1 : Mat d))
    (hO' : ∀ i, O i * Matrix.transpose (O i) = (1 : Mat d))
    (hplus : ∀ i b, 0 ≤ ε * physicalStepVariance k (w i) (l i) δ₀ j θ a b +
      l i * a b)
    (hminus : ∀ i b, 0 ≤ ε * physicalStepVariance k (w i) (l i) δ₀ j θ a b -
      l i * a b)
    (hQpos : (rotatedFamily O
      (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b)).PosDef) :
    Matrix.trace
      ((∑ i, l i • rotatedDiag (O i) a) *
       (rotatedFamily O
         (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b))⁻¹ *
       (∑ i, l i • rotatedDiag (O i) a) *
       (rotatedFamily O
         (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b))⁻¹) ≤
      3 * ε ^ 2 := by
  let Q : Mat d := rotatedFamily O
    (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b)
  let A : Mat d := ∑ i, l i • rotatedDiag (O i) a
  let D : ℝ := ∑ i, l i
  let β₀ : ℝ := y + j * D
  have hbetaeq : β₀ = ∑ i, (w i + j * l i) := by
    dsimp [β₀, D]
    calc
      y + j * ∑ i, l i = (∑ i, w i) + j * ∑ i, l i := by rw [hw]
      _ = (∑ i, w i) + ∑ i, j * l i := by rw [← Finset.mul_sum]
      _ = ∑ i, (w i + j * l i) := by rw [Finset.sum_add_distrib]
  have hβle : y ≤ β₀ := by
    dsimp [β₀, D]
    have hDnonneg : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl i
    have hprod : 0 ≤ j * ∑ i, l i := mul_nonneg hj0 hDnonneg
    linarith
  have hβpos : 0 < β₀ := lt_of_lt_of_le hy hβle
  have hβupper : β₀ ≤ (d : ℝ) * y / ((d : ℝ) - 1) := by
    have hq : 0 < d - 1 := by omega
    have hjq : j * ((d - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
      exact hj
    have hmain := beta_upper_of_excess hq j y D β₀ hjq hj0 hly (by rfl)
    simpa [Nat.cast_sub (by omega : 1 ≤ d), β₀, D] using hmain
  have htrace : Matrix.trace Q = (d : ℝ) * y := by
    dsimp [Q]
    apply physical_mixture_trace O _ w y hO
    · intro i
      exact physical_step_trace k (w i) (l i) δ₀ j θ a hj hak hasum
    · exact hw
  have hupper : Q ≤ β₀ • (1 : Mat d) := by
    have hu := physical_covariance_upper O k w l j δ₀ θ a β₀ hO' hl hj0
      hδ₀ hδ₁ hθ₀ hθ₁ ha hbetaeq
    simpa [Q] using hu
  have hQeq : Q = rotatedFamily O
      (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b) := rfl
  have hAeq : A = ∑ i, l i • rotatedDiag (O i) a := rfl
  have hscale : y ≤ β₀ := hβle
  have hres := rotated_mixture_fisher_bound O
    (fun i b => physicalStepVariance k (w i) (l i) δ₀ j θ a b) l a Q A β₀ ε y
    hd hβpos hε hy.le hscale hO hl hly hasq hQeq hAeq hplus hminus
    hQpos hupper htrace hβupper
  simpa [A, Q] using hres

end Landau.Sharp.Trace29
end
