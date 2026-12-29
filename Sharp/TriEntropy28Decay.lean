module
public import Sharp.TriEntropy28Cap
public import Sharp.TriBayes28GaussianBounds
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {B : ℝ} {Q : TriGauss.Mat} {Y : Point3}

theorem entry_coercive (hB : 0 < B) (hQ : Q.PosDef) (hc : MatCap B Q)
    (z : Point3) :
    (3*B)⁻¹ * r2 z ≤ vdot z (Q⁻¹ *ᵥ z) := by
  let v := Q⁻¹ *ᵥ z
  have hv : Q *ᵥ v = z := by
    rw [show v = Q⁻¹ *ᵥ z from rfl, Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),Matrix.one_mulVec]
  have h (i : Fin 3) : z i^2 ≤ B*(z ⬝ᵥ v) := by
    let e : Point3 := Pi.single i 1
    have he : e ⬝ᵥ z = z i := by simp [e]
    have hii : e ⬝ᵥ (Q *ᵥ e) = Q i i := by simp [e]
    have hi : v ⬝ᵥ (Q *ᵥ e) = z i := by
      rw [hQ.isHermitian.isSymm.dotProduct_mulVec_comm,hv,he]
    have hp := hQ.posSemidef.dotProduct_mulVec_nonneg (B • v - z i • e)
    simp only [star_trivial,Matrix.mulVec_sub,Matrix.mulVec_smul,hv,sub_dotProduct,
      dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hi,hii,he,
      dotProduct_comm v z] at hp
    apply le_of_mul_le_mul_left _ hB
    linarith only [hp,mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc i i))
      (sq_nonneg (z i))]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < 3*B)]
  change ∑ i, z i^2 ≤ 3*B*(z ⬝ᵥ v)
  norm_num at hs
  linarith only [hs]

theorem det_floor (hB : 1 ≤ B) : ∃ d : ℝ, 0 < d ∧
    ∀ Q : TriGauss.Mat, Q.PosDef → MatCap B Q⁻¹ → d ≤ Q.det := by
  let box : Set TriGauss.Mat := {P | ∀ i j, P i j ∈ Icc (-B) B}
  have hb : IsCompact box := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hn : box.Nonempty := ⟨0,fun i j => by simp; linarith⟩
  obtain ⟨P,_,hm⟩ := hb.exists_isMaxOn hn (continuous_id.matrix_det).continuousOn
  have hp : 0 < max 1 P.det := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(max 1 P.det)⁻¹,inv_pos.mpr hp,fun Q hQ hqi => ?_⟩
  have hi : Q⁻¹ ∈ box := fun i j => abs_le.mp (hqi i j)
  have hu : Q⁻¹.det ≤ max 1 P.det := (hm hi).trans (le_max_right _ _)
  rw [inv_le_iff_one_le_mul₀ hp, mul_comm Q.det]
  exact (Matrix.det_nonsing_inv_mul_det Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')).symm.le.trans
    (mul_le_mul_of_nonneg_right hu hQ.det_pos.le)

#print axioms entry_coercive
#print axioms det_floor

end TriEntropy
end
end Landau.Sharp
