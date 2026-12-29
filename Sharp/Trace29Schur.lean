module
public import Sharp.Trace29Inverse

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder
set_option maxHeartbeats 1800000

abbrev Vec (d : ℕ) := Fin d → ℝ

def quad {d : ℕ} (M : Mat d) (x : Vec d) : ℝ := x ⬝ᵥ (M *ᵥ x)

theorem bilinear_swap {d : ℕ} [DecidableEq (Fin d)] (M : Mat d)
    (hM : M.IsHermitian) (x y : Vec d) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  exact hM.isSymm.dotProduct_mulVec_comm

theorem quadratic_pair_identity {d : ℕ} [DecidableEq (Fin d)]
    (Q A : Mat d) (c : ℝ) (x u : Vec d)
    (hA : A.IsHermitian) (hQu : Q *ᵥ u = A *ᵥ x) :
    quad (c • Q + A) (c • x - u) + quad (c • Q - A) (c • x + u) =
      2*c*(c^2*quad Q x - quad Q u) := by
  have hswap := bilinear_swap A hA x u
  simp [quad, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, hswap, hQu]
  ring

theorem aq_from_two_psd {d : ℕ} [DecidableEq (Fin d)]
    (Q A : Mat d) (δ : ℝ) (hQ : Q.PosDef) (hA : A.IsHermitian)
    (hδ : 0 ≤ δ) (hplus : (δ • Q + A).PosSemidef)
    (hminus : (δ • Q - A).PosSemidef) :
    A * Q⁻¹ * A ≤ δ^2 • Q := by
  by_cases hδzero : δ = 0
  · have hplus0 : A.PosSemidef := by simpa [hδzero] using hplus
    have hminus0 : (-A).PosSemidef := by simpa [hδzero] using hminus
    have hApos : (0 : Mat d) ≤ A := by
      rw [Matrix.le_iff]
      simpa using hplus0
    have hAneg : A ≤ (0 : Mat d) := by
      rw [Matrix.le_iff]
      simpa using hminus0
    have hAzero : A = 0 := le_antisymm hAneg hApos
    simp [hδzero, hAzero]
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδzero)
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    have hQQinv : Q * Q⁻¹ = (1 : Mat d) := Matrix.mul_nonsing_inv Q hdet
    have hQinvHerm : (Q⁻¹).IsHermitian := hQ.inv.isHermitian
    have hprodHerm : (A * Q⁻¹ * A).IsHermitian := by
      change Matrix.transpose (A * Q⁻¹ * A) = A * Q⁻¹ * A
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hA.isSymm, hQinvHerm.isSymm]
      simp [Matrix.mul_assoc]
    have hscaledHerm : (δ^2 • Q).IsHermitian := by
      ext i j
      have hsym : Q j i = Q i j := by
        have hh := congrArg (fun M : Mat d => M i j) hQ.isHermitian.isSymm
        simpa [Matrix.transpose_apply] using hh
      change δ^2 * Q j i = δ^2 * Q i j
      exact congrArg (fun r : ℝ => δ^2 * r) hsym
    have hdiffHerm : (δ^2 • Q - A * Q⁻¹ * A).IsHermitian := hscaledHerm.sub hprodHerm
    apply Matrix.le_iff.mpr
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · exact hdiffHerm
    intro x
    let u : Vec d := Q⁻¹ *ᵥ (A *ᵥ x)
    have hQu : Q *ᵥ u = A *ᵥ x := by
      dsimp [u]
      calc
        Q *ᵥ (Q⁻¹ *ᵥ (A *ᵥ x)) = (Q * Q⁻¹) *ᵥ (A *ᵥ x) := by
          rw [Matrix.mulVec_mulVec]
        _ = (1 : Mat d) *ᵥ (A *ᵥ x) := by rw [hQQinv]
        _ = A *ᵥ x := Matrix.one_mulVec _
    have hp : 0 ≤ quad (δ • Q + A) (δ • x - u) := by
      simpa [quad] using hplus.dotProduct_mulVec_nonneg (δ • x - u)
    have hm : 0 ≤ quad (δ • Q - A) (δ • x + u) := by
      simpa [quad] using hminus.dotProduct_mulVec_nonneg (δ • x + u)
    have hid := quadratic_pair_identity Q A δ x u hA hQu
    have hmain : 0 ≤ 2*δ*(δ^2*quad Q x - quad Q u) := by
      unfold quad at hp hm hid ⊢
      linarith [hp, hm, hid]
    have hqu : quad Q u ≤ δ^2 * quad Q x := by
      nlinarith [hmain, hδpos]
    have htarget : x ⬝ᵥ ((A * Q⁻¹ * A) *ᵥ x) = quad Q u := by
      calc
        x ⬝ᵥ ((A * Q⁻¹ * A) *ᵥ x) = x ⬝ᵥ (A *ᵥ u) := by
          dsimp [u]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ (A *ᵥ x) := bilinear_swap A hA x u
        _ = u ⬝ᵥ (Q *ᵥ u) := by rw [← hQu]
        _ = quad Q u := rfl
    simp only [star_trivial]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, htarget]
    simpa [quad] using (sub_nonneg.mpr hqu)

end Landau.Sharp.Trace29
end
