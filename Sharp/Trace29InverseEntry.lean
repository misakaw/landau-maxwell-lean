module
public import Sharp.Trace29PhysicalPathPrecision

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped BigOperators Matrix MatrixOrder
open Landau.Velocity

/-- A quadratic form lower bound controls each diagonal entry of the inverse. -/
theorem inverse_entry_le_of_floor {d : ℕ}
    (Q : Mat d) (c : ℝ) (j : Fin d)
    (hQ : Q.PosDef) (hc : 0 < c)
    (hfloor : c • (1 : Mat d) ≤ Q) :
    (Q⁻¹) j j ≤ 1 / c := by
  let e : Space d := Pi.single j 1
  let z : Space d := Q⁻¹ *ᵥ e
  have he : e ≠ 0 := by
    intro hz
    have hj := congrFun hz j
    simp [e] at hj
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQQinv : Q * Q⁻¹ = (1 : Mat d) := Matrix.mul_nonsing_inv Q hdet
  have hQz : Q *ᵥ z = e := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec]
    rw [hQQinv]
    simp
  have hentry : e ⬝ᵥ z = (Q⁻¹) j j := by
    dsimp [e, z]
    rw [single_dotProduct]
    simp [Matrix.mulVec]
  have hquadInv : 0 < e ⬝ᵥ z := by
    have hp := hQ.inv.dotProduct_mulVec_pos he
    simpa [z, Matrix.mulVec] using hp
  have hpsd : (Q - c • (1 : Mat d)).PosSemidef := Matrix.le_iff.mp hfloor
  have hfloorQuad := hpsd.dotProduct_mulVec_nonneg z
  simp only [star_trivial] at hfloorQuad
  have hquad : c * (z ⬝ᵥ z) ≤ e ⬝ᵥ z := by
    have hquad' : c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z) := by
      have hh : 0 ≤ z ⬝ᵥ (Q *ᵥ z) - c * (z ⬝ᵥ z) := by
        have h' := hfloorQuad
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h'
        have hid : z ⬝ᵥ (Q *ᵥ z - c • z) =
            z ⬝ᵥ (Q *ᵥ z) - c * (z ⬝ᵥ z) := by
          simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [hid] at h'
        exact h'
      linarith
    calc
      c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Q *ᵥ z) := hquad'
      _ = e ⬝ᵥ z := by rw [hQz, dotProduct_comm]
  have hsq : (e ⬝ᵥ z)^2 ≤ z ⬝ᵥ z := by
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)
    have hcoord : (e ⬝ᵥ z) = z j := by
      dsimp [e]
      rw [single_dotProduct]
      simp
    rw [hcoord]
    simpa [dotProduct, pow_two] using hsum
  have hqpos : 0 < (Q⁻¹) j j := by simpa [hentry] using hquadInv
  have hqbound : c * ((Q⁻¹) j j)^2 ≤ (Q⁻¹) j j := by
    have hsq' := mul_le_mul_of_nonneg_left hsq hc.le
    rw [hentry] at hsq'
    linarith [hquad, hsq']
  by_contra hnot
  have hgt : 1 / c < (Q⁻¹) j j := lt_of_not_ge hnot
  have hmul : 1 < c * (Q⁻¹) j j := by
    have hh := (div_lt_iff₀ hc).mp hgt
    nlinarith [hh]
  have hcontr := mul_pos (sub_pos.mpr hmul) hqpos
  nlinarith [hcontr, hqbound]

end Landau.Sharp.Trace29
end
