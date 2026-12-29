module
public import Sharp.Trace29Abstract
public import Sharp.Sway29Change
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder
open Landau.Velocity
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- The product of commuting positive semidefinite real matrices is positive
semidefinite, by conjugating one factor by the square root of the other. -/
theorem posSemidef_mul_of_commute {d : ℕ} (A B : Mat d)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : Commute A B) :
    (A*B).PosSemidef := by
  let R : Mat d := CFC.sqrt A
  have hR : Rᵀ = R := by
    dsimp [R]
    calc
      (CFC.sqrt A)ᵀ = (CFC.sqrt A)ᴴ := by simp
      _ = star (CFC.sqrt A) := (Matrix.star_eq_conjTranspose _).symm
      _ = CFC.sqrt A := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hR2 : R*R=A := by
    dsimp [R]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcommR : Commute R B := by
    dsimp [R]
    rw [CFC.sqrt_eq_real_sqrt A hA.nonneg]
    exact Commute.cfcₙ_real hcomm Real.sqrt
  have hconj : (R*B*R).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same R
    simpa [hR] using h
  have hEq : R*B*R=A*B := by
    calc
      R*B*R = R*(B*R) := by rw [Matrix.mul_assoc]
      _ = R*(R*B) := by rw [hcommR.eq.symm]
      _ = R*R*B := by rw [← Matrix.mul_assoc]
      _ = A*B := by rw [hR2]
  simpa [hEq] using hconj

/-- Chord majorant for the inverse on a positive spectral interval. -/
theorem inv_le_chord {d : ℕ} (Q : Mat d) (l u : ℝ)
    (hQ : Q.PosDef) (hl : 0 < l) (hu : l ≤ u)
    (hlo : l • (1:Mat d) ≤ Q) (hhi : Q ≤ u • (1:Mat d)) :
    Q⁻¹ ≤ (l*u)⁻¹ • ((l+u) • (1:Mat d)-Q) := by
  have hu0 : 0 < u := lt_of_lt_of_le hl hu
  let A : Mat d := Q-l • (1:Mat d)
  let B : Mat d := u • (1:Mat d)-Q
  have hQl : Q*(l • (1:Mat d))=l • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have hQu : Q*(u • (1:Mat d))=u • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have hlQ : (l • (1:Mat d))*Q=l • Q := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have huQ : (u • (1:Mat d))*Q=u • Q := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hQA : Commute Q A := by
    change Q*(Q-l • (1:Mat d))=(Q-l • (1:Mat d))*Q
    rw [Matrix.mul_sub, Matrix.sub_mul, hQl, hlQ]
  have hQB : Commute Q B := by
    change Q*(u • (1:Mat d)-Q)=(u • (1:Mat d)-Q)*Q
    rw [Matrix.mul_sub, Matrix.sub_mul, hQu, huQ]
  have hA : A.PosSemidef := by
    dsimp [A]
    exact Matrix.le_iff.mp hlo
  have hB : B.PosSemidef := by
    dsimp [B]
    exact Matrix.le_iff.mp hhi
  have hcommAB : Commute A B := by
    change (Q-l • (1:Mat d))*B=B*(Q-l • (1:Mat d))
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [hQB.eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hAB : (A*B).PosSemidef := posSemidef_mul_of_commute A B hA hB hcommAB
  have hcommQ : Commute Q (A*B) := by
    change Q*(A*B)=(A*B)*Q
    calc
      Q*(A*B)=(Q*A)*B := by rw [Matrix.mul_assoc]
      _=(A*Q)*B := by rw [hQA.eq]
      _=A*(Q*B) := by rw [← Matrix.mul_assoc]
      _=A*(B*Q) := by rw [hQB.eq]
      _=(A*B)*Q := by rw [Matrix.mul_assoc]
  have hQAB : (Q*(A*B)).PosSemidef :=
    posSemidef_mul_of_commute Q (A*B) hQ.posSemidef hAB hcommQ
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hleft : Q⁻¹*Q=1 := Matrix.nonsing_inv_mul Q hdet
  have hright : Q*Q⁻¹=1 := Matrix.mul_nonsing_inv Q hdet
  have hInvSym : (Q⁻¹)ᵀ=Q⁻¹ := by simpa using hQ.inv.isHermitian.eq
  have hconj : (Q⁻¹*(Q*(A*B))*Q⁻¹).PosSemidef := by
    have h := hQAB.conjTranspose_mul_mul_same Q⁻¹
    simpa [hInvSym] using h
  have hprod : A*B=(l+u) • (Q:Mat d)-Q*Q-(l*u) • (1:Mat d) := by
    dsimp [A,B]
    calc
      (Q-l • (1:Mat d))*(u • (1:Mat d)-Q) =
          Q*(u • (1:Mat d)-Q)-(l • (1:Mat d))*(u • (1:Mat d)-Q) := by
        rw [Matrix.sub_mul]
      _=Q*(u • (1:Mat d))-Q*Q-((l • (1:Mat d))*(u • (1:Mat d))-(l • (1:Mat d))*Q) := by
        rw [Matrix.mul_sub, Matrix.mul_sub]
      _=(l+u) • Q-Q*Q-(l*u) • (1:Mat d) := by
        rw [hQu, hlQ]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        module
  have hform : Q⁻¹*(Q*(A*B))*Q⁻¹ =
      (l+u) • (1:Mat d)-Q-(l*u) • Q⁻¹ := by
    calc
      Q⁻¹*(Q*(A*B))*Q⁻¹ = A*B*Q⁻¹ := by
        calc
          Q⁻¹*(Q*(A*B))*Q⁻¹ = (Q⁻¹*Q)*(A*B)*Q⁻¹ := by noncomm_ring
          _ = (1*(A*B))*Q⁻¹ := by rw [hleft]
          _ = A*B*Q⁻¹ := by simp
      _ = ((l+u) • (Q:Mat d)-Q*Q-(l*u) • (1:Mat d))*Q⁻¹ := by rw [hprod]
      _ = ((l+u) • (Q:Mat d))*Q⁻¹-(Q*Q)*Q⁻¹-((l*u) • (1:Mat d))*Q⁻¹ := by
        rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = (l+u) • (Q*Q⁻¹)-(Q*Q)*Q⁻¹-(l*u) • ((1:Mat d)*Q⁻¹) := by
        rw [Matrix.smul_mul, Matrix.smul_mul]
      _ = (l+u) • (1:Mat d)-Q-(l*u) • Q⁻¹ := by
        have hQQ : (Q*Q)*Q⁻¹=Q := by calc
          (Q*Q)*Q⁻¹=Q*(Q*Q⁻¹) := by rw [Matrix.mul_assoc]
          _=Q := by rw [hright, Matrix.mul_one]
        rw [hright, hQQ, Matrix.one_mul]
  have hscale : ((l*u)⁻¹) • (Q⁻¹*(Q*(A*B))*Q⁻¹) =
      ((l*u)⁻¹) • ((l+u) • (1:Mat d)-Q)-Q⁻¹ := by
    rw [hform]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      field_simp [ne_of_gt (mul_pos hl hu0)]
    · simp [hij]
      field_simp [ne_of_gt (mul_pos hl hu0)]
  have hdiff : (((l*u)⁻¹) • ((l+u) • (1:Mat d)-Q)-Q⁻¹).PosSemidef := by
    rw [← hscale]
    exact hconj.smul (inv_nonneg.mpr (mul_pos hl hu0).le)
  exact Matrix.le_iff.mpr hdiff

/-- Congruence transports the chord inverse bound through positive diagonal
coordinate changes. -/
theorem changeCov_inv_le_chord {d : ℕ} (Q K : Mat d) (L : Space d)
    (l u : ℝ) (hQ : Q.PosDef) (hl : 0 < l) (hu : l ≤ u)
    (hL : ∀ i, 0 < L i)
    (hlo : l • (1:Mat d) ≤ Q) (hhi : Q ≤ u • (1:Mat d))
    (hK : K=(l*u)⁻¹ • ((l+u) • (1:Mat d)-Q)) :
    (Sway.changeCov L Q)⁻¹ ≤
      Sway.changeCov (fun i => (L i)⁻¹) K := by
  let D : Mat d := Matrix.diagonal L
  let E : Mat d := Matrix.diagonal (fun i => (L i)⁻¹)
  have hDE : D*E=1 := by
    dsimp [D,E]
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [Matrix.diagonal_one] using congrArg Matrix.diagonal
      (funext fun i => mul_inv_cancel₀ (ne_of_gt (hL i)))
  have hED : E*D=1 := by
    dsimp [D,E]
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact inv_mul_cancel₀ (ne_of_gt (hL i))
  have hCpos : (Sway.changeCov L Q).PosDef := Sway.change_spd hL hQ
  have hInvEq : (Sway.changeCov L Q)⁻¹=E*Q⁻¹*E := by
    apply Matrix.inv_eq_left_inv
    dsimp [Sway.changeCov]
    calc
      E*Q⁻¹*E*(D*Q*D) = (E*Q⁻¹*(E*D))*Q*D := by noncomm_ring
      _ = (E*Q⁻¹*1)*Q*D := by rw [hED]
      _ = E*(Q⁻¹*Q)*D := by noncomm_ring
      _ = E*1*D := by rw [Matrix.nonsing_inv_mul Q
        ((Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit)]
      _ = 1 := by simp [hED]
  have hQinv : Q⁻¹ ≤ K := by rw [hK]; exact inv_le_chord Q l u hQ hl hu hlo hhi
  have hdiff : (K-Q⁻¹).PosSemidef := Matrix.le_iff.mp hQinv
  have hconj : (E*(K-Q⁻¹)*E).PosSemidef := by
    have h := hdiff.conjTranspose_mul_mul_same E
    have hEsym : Eᵀ=E := Matrix.diagonal_transpose _
    simpa [hEsym] using h
  have hchange : E*K*E-E*Q⁻¹*E=E*(K-Q⁻¹)*E := by noncomm_ring
  have hgoal : ((Sway.changeCov (fun i => (L i)⁻¹) K)-
      (Sway.changeCov L Q)⁻¹).PosSemidef := by
    rw [hInvEq]
    have hmat : Sway.changeCov (fun i => (L i)⁻¹) K=E*K*E := by rfl
    rw [hmat,hchange]
    exact hconj
  exact Matrix.le_iff.mpr hgoal

/-- The Gaussian score cost is monotone in covariance precision. -/
theorem gaussian_score_cost_mono {d : ℕ} (P J Γ : Mat d) (V : Space d)
    (hP : P.PosDef) (hPJ : P ≤ J) (hΓ : Γ.IsSymm) :
    vdot V (P*ᵥV) + Matrix.trace (Γ*P*Γ*P)/2 ≤
      vdot V (J*ᵥV) + Matrix.trace (Γ*J*Γ*J)/2 := by
  have hdiff : (J-P).PosSemidef := Matrix.le_iff.mp hPJ
  have hJpsd : J.PosSemidef := by
    have h := hP.posSemidef.add hdiff
    have heq : P+(J-P)=J := by abel
    rw [← heq]
    exact h
  have hv := hdiff.dotProduct_mulVec_nonneg V
  have hΓΔΓ : (Γ*(J-P)*Γ).PosSemidef := by
    have h := hdiff.conjTranspose_mul_mul_same Γ
    simpa [hΓ.eq] using h
  have hΓPΓ : (Γ*P*Γ).PosSemidef := by
    have h := hP.posSemidef.conjTranspose_mul_mul_same Γ
    simpa [hΓ.eq] using h
  have htrace₁ := trace_mul_psd_nonneg (Γ*(J-P)*Γ) J hΓΔΓ hJpsd
  have htrace₂ := trace_mul_psd_nonneg (Γ*P*Γ) (J-P) hΓPΓ hdiff
  have hmat : Γ*J*Γ*J-Γ*P*Γ*P =
      Γ*(J-P)*Γ*J+Γ*P*Γ*(J-P) := by noncomm_ring
  have htr : Matrix.trace (Γ*J*Γ*J)-Matrix.trace (Γ*P*Γ*P) =
      Matrix.trace (Γ*(J-P)*Γ*J)+Matrix.trace (Γ*P*Γ*(J-P)) := by
    rw [← Matrix.trace_sub, hmat, Matrix.trace_add]
  have hv' : 0 ≤ vdot V ((J-P)*ᵥV) := by
    simpa [vdot, dotProduct] using hv
  have hquad : vdot V (P*ᵥV) ≤ vdot V (J*ᵥV) := by
    have heq : vdot V (J*ᵥV)-vdot V (P*ᵥV)=vdot V ((J-P)*ᵥV) := by
      unfold vdot
      simp only [Matrix.sub_mulVec, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      congr 1
      ext i
      ring
    linarith [heq]
  have htrpos : 0 ≤ Matrix.trace (Γ*J*Γ*J)-Matrix.trace (Γ*P*Γ*P) := by
    rw [htr]
    linarith [htrace₁,htrace₂]
  nlinarith

end Landau.Sharp.Trace29
end
