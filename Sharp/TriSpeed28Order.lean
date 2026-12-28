module
public import Sharp.TriSpeed28Path
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
open scoped Matrix MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace TriGauss

theorem trace_mul_psd_nonneg (A C : Mat)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ Matrix.trace (A * C) := by
  let R : Mat := CFC.sqrt C
  have hR : Rᵀ = R := by
    dsimp [R]
    calc
      (CFC.sqrt C)ᵀ = (CFC.sqrt C)ᴴ := by simp
      _ = star (CFC.sqrt C) := (Matrix.star_eq_conjTranspose _).symm
      _ = CFC.sqrt C := (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
  have hR2 : R * R = C := by
    dsimp [R]
    simpa [pow_two] using CFC.sq_sqrt C hC.nonneg
  have hconj : (R * A * R).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same R
    simpa [hR] using h
  have htrace : Matrix.trace (A * C) = Matrix.trace (R * A * R) := by
    calc
      Matrix.trace (A * C) = Matrix.trace (A * (R * R)) := by rw [← hR2]
      _ = Matrix.trace (R * (A * R)) := Matrix.trace_mul_cycle' A R R
      _ = Matrix.trace (R * A * R) := by rw [← Matrix.mul_assoc]
  rw [htrace]
  exact hconj.trace_nonneg

def squareTrace (B P : Mat) : ℝ := Matrix.trace (B * P * B * P)

theorem squareTrace_mono (B P Q : Mat) (hB : B.IsHermitian)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : P ≤ Q) :
    squareTrace B P ≤ squareTrace B Q := by
  let D : Mat := Q - P
  have hD : D.PosSemidef := by
    dsimp [D]
    exact Matrix.le_iff.mp hPQ
  have hBD : (B * D * B).PosSemidef := by
    have h := hD.conjTranspose_mul_mul_same B
    have hBsym : Bᵀ = B := by
      calc
        Bᵀ = Bᴴ := by simp
        _ = star B := (Matrix.star_eq_conjTranspose _).symm
        _ = B := hB.star_eq
    simpa [hBsym] using h
  have hBP : (B * P * B).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same B
    have hBsym : Bᵀ = B := by
      calc
        Bᵀ = Bᴴ := by simp
        _ = star B := (Matrix.star_eq_conjTranspose _).symm
        _ = B := hB.star_eq
    simpa [hBsym] using h
  have hmat : B * Q * B * Q - B * P * B * P =
      B * D * B * Q + B * P * B * D := by
    dsimp [D]
    noncomm_ring
  have htrace := congrArg Matrix.trace hmat
  have hsplit : squareTrace B Q - squareTrace B P =
      Matrix.trace (B * D * B * Q) + Matrix.trace (B * P * B * D) := by
    dsimp [squareTrace]
    calc
      Matrix.trace (B * Q * B * Q) - Matrix.trace (B * P * B * P) =
          Matrix.trace (B * Q * B * Q - B * P * B * P) := by rw [Matrix.trace_sub]
      _ = Matrix.trace (B * D * B * Q + B * P * B * D) := htrace
      _ = Matrix.trace (B * D * B * Q) + Matrix.trace (B * P * B * D) := Matrix.trace_add _ _
  rw [← sub_nonneg]
  rw [hsplit]
  exact add_nonneg (trace_mul_psd_nonneg (B * D * B) Q hBD hQ)
    (trace_mul_psd_nonneg (B * P * B) D hBP hD)

theorem vdot_sub_left (x y z : Point) :
    vdot (x - y) z = vdot x z - vdot y z := by
  unfold vdot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.sub_apply]
  ring

theorem vdot_sub_right (x y z : Point) :
    vdot x (y - z) = vdot x y - vdot x z := by
  unfold vdot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.sub_apply]
  ring

theorem inv_quad_difference_nonneg (A B : Mat) (hA : A.PosDef)
    (hB : B.PosDef) (hAB : A ≤ B) (x : Point) :
    0 ≤ vdot x (A⁻¹ *ᵥ x) - vdot x (B⁻¹ *ᵥ x) := by
  let w : Point := A⁻¹ *ᵥ x
  let y : Point := B⁻¹ *ᵥ x
  let D : Mat := B - A
  have hD : D.PosSemidef := by
    dsimp [D]
    exact Matrix.le_iff.mp hAB
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hAw : A *ᵥ w = x := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  have hBy : B *ᵥ y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
  have hSym : vdot w (A *ᵥ y) = vdot y x := by
    calc
      vdot w (A *ᵥ y) = vdot y (A *ᵥ w) := by
        change w ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ w
        exact hA.isHermitian.isSymm.dotProduct_mulVec_comm
      _ = vdot y x := by rw [hAw]
  have hSquare : vdot (w - y) (A *ᵥ (w - y)) =
      vdot x w - 2 * vdot x y + vdot y (A *ᵥ y) := by
    calc
      vdot (w - y) (A *ᵥ (w - y)) =
          vdot w (A *ᵥ w) - vdot y (A *ᵥ w) -
            vdot w (A *ᵥ y) + vdot y (A *ᵥ y) := by
              rw [Matrix.mulVec_sub, vdot_sub_right, vdot_sub_left, vdot_sub_left]
              ring
      _ = vdot x w - 2 * vdot x y + vdot y (A *ᵥ y) := by
        rw [hAw, hSym, vdot_comm y x, vdot_comm w x]
        ring
  have hDterm : vdot y (D *ᵥ y) = vdot x y - vdot y (A *ᵥ y) := by
    dsimp [D]
    rw [Matrix.sub_mulVec, vdot_sub_right, hBy, vdot_comm y x]
  have hsplit : vdot x (A⁻¹ *ᵥ x) - vdot x (B⁻¹ *ᵥ x) =
      vdot (w - y) (A *ᵥ (w - y)) + vdot y (D *ᵥ y) := by
    rw [show w = A⁻¹ *ᵥ x by rfl, show y = B⁻¹ *ᵥ x by rfl]
    rw [hSquare, hDterm]
    dsimp [w, y]
    ring
  have hsqnonneg : 0 ≤ vdot (w - y) (A *ᵥ (w - y)) := by
    have h := hA.posSemidef.dotProduct_mulVec_nonneg (w-y)
    change 0 ≤ vdot (w - y) (A *ᵥ (w - y)) at h
    exact h
  have hDnonneg : 0 ≤ vdot y (D *ᵥ y) := by
    have h := hD.dotProduct_mulVec_nonneg y
    change 0 ≤ vdot y (D *ᵥ y) at h
    exact h
  rw [hsplit]
  exact add_nonneg hsqnonneg hDnonneg

theorem inv_antitone (A B : Mat) (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hdiff : (A⁻¹ - B⁻¹).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact hA.inv.isHermitian.sub hB.inv.isHermitian
    · intro x
      have h := inv_quad_difference_nonneg A B hA hB hAB x
      change 0 ≤ vdot x ((A⁻¹ - B⁻¹) *ᵥ x)
      rw [Matrix.sub_mulVec, vdot_sub_right]
      exact h
  exact Matrix.le_iff.mpr hdiff

theorem posSemidef_mul_of_commute (A B : Mat)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : Commute A B) :
    (A * B).PosSemidef := by
  let R : Mat := CFC.sqrt A
  have hR : Rᵀ = R := by
    dsimp [R]
    calc
      (CFC.sqrt A)ᵀ = (CFC.sqrt A)ᴴ := by simp
      _ = star (CFC.sqrt A) := (Matrix.star_eq_conjTranspose _).symm
      _ = CFC.sqrt A := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hR2 : R * R = A := by
    dsimp [R]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcommR : Commute R B := by
    dsimp [R]
    rw [CFC.sqrt_eq_real_sqrt A hA.nonneg]
    exact Commute.cfcₙ_real hcomm Real.sqrt
  have hconj : (R * B * R).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same R
    simpa [hR] using h
  have hEq : R * B * R = A * B := by
    calc
      R * B * R = R * (B * R) := by rw [Matrix.mul_assoc]
      _ = R * (R * B) := by rw [hcommR.eq.symm]
      _ = R * R * B := by rw [← Matrix.mul_assoc]
      _ = A * B := by rw [hR2]
  simpa [hEq] using hconj

theorem inv_le_chord (A : Mat) (lo hi : ℝ) (hA : A.PosDef)
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hloA : lo • (1 : Mat) ≤ A) (hAhi : A ≤ hi • (1 : Mat)) :
    A⁻¹ ≤ (lo * hi)⁻¹ • ((lo + hi) • (1 : Mat) - A) := by
  let Dlo : Mat := A - lo • (1 : Mat)
  let Dhi : Mat := hi • (1 : Mat) - A
  have hDlo : Dlo.PosSemidef := by
    dsimp [Dlo]
    exact Matrix.le_iff.mp hloA
  have hDhi : Dhi.PosSemidef := by
    dsimp [Dhi]
    exact Matrix.le_iff.mp hAhi
  have hcomm : Commute Dlo Dhi := by
    change Dlo * Dhi = Dhi * Dlo
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Dlo, Dhi, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring
  have hprod : (Dlo * Dhi).PosSemidef :=
    posSemidef_mul_of_commute Dlo Dhi hDlo hDhi hcomm
  have hcommA : Commute A (Dlo * Dhi) := by
    change A * (Dlo * Dhi) = (Dlo * Dhi) * A
    dsimp [Dlo, Dhi]
    noncomm_ring
  have hAprod : (A * (Dlo * Dhi)).PosSemidef :=
    posSemidef_mul_of_commute A (Dlo * Dhi) hA.posSemidef hprod hcommA
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hcong : ((A⁻¹)ᵀ * (A * (Dlo * Dhi)) * A⁻¹).PosSemidef :=
    hAprod.conjTranspose_mul_mul_same A⁻¹
  have hInvSym : (A⁻¹)ᵀ = A⁻¹ := by
    simpa using hA.inv.isHermitian.eq
  have hcong' : (A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹).PosSemidef := by
    simpa [hInvSym] using hcong
  have hcancel : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hright : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hDprod : Dlo * Dhi = (lo + hi) • (A : Mat) - A * A - (lo * hi) • (1 : Mat) := by
    calc
      Dlo * Dhi = (A - lo • (1 : Mat)) * (hi • (1 : Mat) - A) := by rfl
      _ = A * (hi • (1 : Mat)) - A * A - (lo • (1 : Mat)) * (hi • (1 : Mat)) +
          (lo • (1 : Mat)) * A := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        noncomm_ring
      _ = (lo + hi) • (A : Mat) - A * A - (lo * hi) • (1 : Mat) := by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_smul]
        module
  have hform : A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹ =
      (lo + hi) • (1 : Mat) - A - (lo * hi) • A⁻¹ := by
    calc
      A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹ = Dlo * Dhi * A⁻¹ := by
        calc
          A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹ = (A⁻¹ * A) * (Dlo * Dhi) * A⁻¹ := by
            noncomm_ring
          _ = (1 * (Dlo * Dhi)) * A⁻¹ := by rw [hcancel]
          _ = Dlo * Dhi * A⁻¹ := by simp
      _ = ((lo + hi) • A - A * A - (lo * hi) • (1 : Mat)) * A⁻¹ := by rw [hDprod]
      _ = ((lo + hi) • A) * A⁻¹ - (A * A) * A⁻¹ - ((lo * hi) • (1 : Mat)) * A⁻¹ := by
        rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = (lo + hi) • (A * A⁻¹) - (A * A) * A⁻¹ - (lo * hi) • ((1 : Mat) * A⁻¹) := by
        rw [Matrix.smul_mul, Matrix.smul_mul]
      _ = (lo + hi) • (1 : Mat) - A - (lo * hi) • A⁻¹ := by
        have hAA : (A * A) * A⁻¹ = A := by
          calc
            (A * A) * A⁻¹ = A * (A * A⁻¹) := by rw [Matrix.mul_assoc]
            _ = A := by rw [hright, Matrix.mul_one]
        rw [hright, hAA, Matrix.one_mul]
  have hpositive : 0 < lo * hi := mul_pos hlo hhi
  have hscaled : (((lo * hi)⁻¹) •
      (A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹)).PosSemidef := by
    exact hcong'.smul (inv_nonneg.mpr hpositive.le)
  have hdiff : (((lo * hi)⁻¹) • ((lo + hi) • (1 : Mat) - A) - A⁻¹).PosSemidef := by
    have hEq : ((lo * hi)⁻¹) • (A⁻¹ * (A * (Dlo * Dhi)) * A⁻¹) =
        ((lo * hi)⁻¹) • ((lo + hi) • (1 : Mat) - A) - A⁻¹ := by
      rw [hform]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        field_simp [ne_of_gt hpositive]
      · simp [hij]
        field_simp [ne_of_gt hpositive]
    rw [← hEq]
    exact hscaled
  exact Matrix.le_iff.mpr hdiff

end TriGauss
end
end Landau.Sharp
