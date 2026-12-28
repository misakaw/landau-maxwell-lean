module
public import Sharp.TriSpeed28Order
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
open scoped Matrix MatrixOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace TriGauss

def hotDiag (ξ : ℝ) : Mat := Matrix.diagonal (fun i : Fin 3 => if i = 0 then 1 else ξ)

def mixCovariance (D : Mat) (ξ lam : ℝ) : Mat :=
  (1 - ξ * lam) • D + lam • hotDiag ξ

theorem hotDiag_posSemidef (ξ : ℝ) (hξ : 0 ≤ ξ) : (hotDiag ξ).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp_all

/-- A covariance mixed with the axial/transverse heat diagonal has an inverse
bounded by the scaled inverse of the base covariance. -/
theorem mixCovariance_inv_le (D K : Mat) (ξ lam : ℝ)
    (hD : D.PosDef) (hDK : D⁻¹ ≤ K)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) (hα : 0 < 1 - ξ * lam) :
    (mixCovariance D ξ lam)⁻¹ ≤ (1 - ξ * lam)⁻¹ • K := by
  let α : ℝ := 1 - ξ * lam
  let E : Mat := hotDiag ξ
  let Q : Mat := mixCovariance D ξ lam
  have hE : E.PosSemidef := by
    dsimp [E]
    exact hotDiag_posSemidef ξ hξ
  have hα' : 0 < α := by simpa [α] using hα
  have hαD : (α • D).PosDef := hD.smul hα'
  have hlamE : (lam • E).PosSemidef := hE.smul hlam
  have hQlo : α • D ≤ Q := by
    apply Matrix.le_iff.mpr
    dsimp [Q, mixCovariance, α]
    simpa using hlamE
  have hQ : Q.PosDef := hαD.add_posSemidef (by
    simpa [Q, E, mixCovariance, α] using hlamE)
  have hinv := inv_antitone (α • D) Q hαD hQ hQlo
  have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hscale : (α • D)⁻¹ = α⁻¹ • D⁻¹ := by
    simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using
      (Matrix.inv_smul' (A := D) (Units.mk0 α (ne_of_gt hα')) hdetD)
  have hDK' : α⁻¹ • D⁻¹ ≤ α⁻¹ • K :=
    smul_le_smul_of_nonneg_left hDK (inv_nonneg.mpr hα'.le)
  calc
    Q⁻¹ ≤ (α • D)⁻¹ := hinv
    _ = α⁻¹ • D⁻¹ := hscale
    _ ≤ α⁻¹ • K := hDK'

theorem quadratic_form_mono (x : Point) (P Q : Mat) (hPQ : P ≤ Q) :
    vdot x (P *ᵥ x) ≤ vdot x (Q *ᵥ x) := by
  have h := (Matrix.le_iff.mp hPQ).dotProduct_mulVec_nonneg x
  change 0 ≤ vdot x ((Q - P) *ᵥ x) at h
  rw [Matrix.sub_mulVec, vdot_sub_right] at h
  linarith

theorem mixCovariance_quadratic_le (D K : Mat) (ξ lam : ℝ) (x : Point)
    (hD : D.PosDef) (hDK : D⁻¹ ≤ K) (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam)
    (hα : 0 < 1 - ξ * lam) :
    vdot x ((mixCovariance D ξ lam)⁻¹ *ᵥ x) ≤
      (1 - ξ * lam)⁻¹ * vdot x (K *ᵥ x) := by
  have hInv := mixCovariance_inv_le D K ξ lam hD hDK hξ hlam hα
  have hquad := quadratic_form_mono x (mixCovariance D ξ lam)⁻¹
    ((1 - ξ * lam)⁻¹ • K) hInv
  calc
    vdot x ((mixCovariance D ξ lam)⁻¹ *ᵥ x) ≤
        vdot x (((1 - ξ * lam)⁻¹ • K) *ᵥ x) := hquad
    _ = (1 - ξ * lam)⁻¹ * vdot x (K *ᵥ x) := by
      dsimp [vdot]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem trace_mul_psd_mono (C P Q : Mat) (hC : C.PosSemidef) (hPQ : P ≤ Q) :
    Matrix.trace (C * P) ≤ Matrix.trace (C * Q) := by
  have hdiff : (Q - P).PosSemidef := Matrix.le_iff.mp hPQ
  have hnonneg := trace_mul_psd_nonneg C (Q - P) hC hdiff
  rw [Matrix.mul_sub, Matrix.trace_sub] at hnonneg
  linarith

/-- The Gaussian covariance part of a mixed parameter score is monotone in
the inverse covariance in Loewner order. -/
theorem squareTrace_inverse_mono (B P Q : Mat) (hB : B.IsHermitian)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : P ≤ Q) :
    squareTrace B P ≤ squareTrace B Q :=
  squareTrace_mono B P Q hB hP hQ hPQ

def traceCross (Γ J K : Mat) : ℝ := Matrix.trace (Γ * K * J * K)

def hotProjector : Mat := hotDiag 0

def transverseProjector : Mat := Matrix.diagonal (fun i : Fin 3 => if i = 0 then 0 else 1)

theorem transverseProjector_posSemidef : transverseProjector.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [transverseProjector]

theorem hotProjector_posSemidef : hotProjector.PosSemidef := by
  simpa [hotProjector] using hotDiag_posSemidef 0 (by norm_num)

theorem mixCovariance_projected_trace_le (D K C : Mat) (ξ lam : ℝ)
    (hD : D.PosDef) (hDK : D⁻¹ ≤ K) (hK : K.PosSemidef) (hC : C.PosSemidef)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) (hα : 0 < 1 - ξ * lam) :
    Matrix.trace (C * (mixCovariance D ξ lam)⁻¹) ≤
      (1 - ξ * lam)⁻¹ * Matrix.trace (C * K) := by
  let α : ℝ := 1 - ξ * lam
  let Q : Mat := mixCovariance D ξ lam
  have hα' : 0 < α := by simpa [α] using hα
  have hQ : Q.PosDef := by
    have hαD : (α • D).PosDef := hD.smul hα'
    have hE := hotDiag_posSemidef ξ hξ
    have hlamE : (lam • hotDiag ξ).PosSemidef := hE.smul hlam
    exact hαD.add_posSemidef (by simpa [Q, mixCovariance, α] using hlamE)
  have hInv : Q⁻¹ ≤ α⁻¹ • K := by
    simpa [Q, α] using mixCovariance_inv_le D K ξ lam hD hDK hξ hlam hα
  have hKscaled : (α⁻¹ • K).PosSemidef := hK.smul (inv_nonneg.mpr hα'.le)
  have htrace := trace_mul_psd_mono C Q⁻¹ (α⁻¹ • K) hC hInv
  simpa [Q, α, Matrix.mul_smul, Matrix.trace_smul] using htrace

theorem trace_square_add_smul (X Y : Mat) (c : ℝ) :
    Matrix.trace ((X + c • Y) * (X + c • Y)) =
      Matrix.trace (X * X) + 2 * c * Matrix.trace (X * Y) + c ^ 2 * Matrix.trace (Y * Y) := by
  have hprod : (X + c • Y) * (X + c • Y) =
      X * X + c • (X * Y) + c • (Y * X) + c ^ 2 • (Y * Y) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul]
    module
  rw [hprod, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm Y X]
  ring

theorem squareTrace_mix_expand (Γ J K : Mat) (α lam : ℝ) (hα : α ≠ 0) :
    squareTrace (α • Γ + lam • J) (α⁻¹ • K) =
      squareTrace Γ K + 2 * (lam / α) * traceCross Γ J K +
        (lam / α) ^ 2 * squareTrace J K := by
  have hfactor : (α • Γ + lam • J) * (α⁻¹ • K) =
      Γ * K + (lam / α) • (J * K) := by
    simp [Matrix.add_mul, smul_smul, div_eq_mul_inv, hα]
    rw [mul_comm α⁻¹ lam]
  unfold squareTrace traceCross
  calc
    Matrix.trace ((α • Γ + lam • J) * (α⁻¹ • K) * (α • Γ + lam • J) * (α⁻¹ • K)) =
        Matrix.trace (((α • Γ + lam • J) * (α⁻¹ • K)) *
          ((α • Γ + lam • J) * (α⁻¹ • K))) := by noncomm_ring
    _ = Matrix.trace ((Γ * K + (lam / α) • (J * K)) *
          (Γ * K + (lam / α) • (J * K))) := by rw [hfactor]
    _ = Matrix.trace (Γ * K * Γ * K) +
          2 * (lam / α) * Matrix.trace (Γ * K * J * K) +
            (lam / α) ^ 2 * Matrix.trace (J * K * J * K) := by
          rw [trace_square_add_smul]
          simp only [Matrix.mul_assoc]

theorem squareTrace_mix_le (D K Γ J : Mat) (ξ lam : ℝ)
    (hD : D.PosDef) (hDK : D⁻¹ ≤ K)
    (hξ : 0 ≤ ξ) (hlam : 0 ≤ lam) (hα : 0 < 1 - ξ * lam)
    (hΓ : Γ.IsHermitian) (hJ : J.IsHermitian) (hK : K.PosSemidef) :
    squareTrace ( (1 - ξ * lam) • Γ + lam • J) (mixCovariance D ξ lam)⁻¹ ≤
      squareTrace Γ K + 2 * (lam / (1 - ξ * lam)) * traceCross Γ J K +
        (lam / (1 - ξ * lam)) ^ 2 * squareTrace J K := by
  let α : ℝ := 1 - ξ * lam
  let Q : Mat := mixCovariance D ξ lam
  have hα' : 0 < α := by simpa [α] using hα
  have hQpos : Q.PosDef := by
    have hE := hotDiag_posSemidef ξ hξ
    have hαD : (α • D).PosDef := hD.smul hα'
    have hlamE : (lam • hotDiag ξ).PosSemidef := hE.smul hlam
    exact hαD.add_posSemidef (by simpa [Q, mixCovariance, α] using hlamE)
  have hInvBound : Q⁻¹ ≤ α⁻¹ • K := by
    simpa [Q, α] using mixCovariance_inv_le D K ξ lam hD hDK hξ hlam hα
  have hKscaled : (α⁻¹ • K).PosSemidef := hK.smul (inv_nonneg.mpr hα'.le)
  have hP : ((α • Γ + lam • J)).IsHermitian := by
    have hαself : IsSelfAdjoint α := by simp [isSelfAdjoint_iff]
    have hlamself : IsSelfAdjoint lam := by simp [isSelfAdjoint_iff]
    have hαΓ : (α • Γ).IsHermitian := hΓ.smul hαself
    have hlamJ : (lam • J).IsHermitian := hJ.smul hlamself
    exact hαΓ.add hlamJ
  have hcost := squareTrace_inverse_mono (α • Γ + lam • J) Q⁻¹ (α⁻¹ • K)
    hP hQpos.inv.posSemidef hKscaled hInvBound
  have hExpand := squareTrace_mix_expand Γ J K α lam hα'.ne'
  dsimp [Q, α] at hcost
  rw [hExpand] at hcost
  exact hcost

theorem bracket_product_expand (C A R : Mat) :
    (C + A) * R * (C - A) * R = C * R * C * R - C * R * A * R +
      A * R * C * R - A * R * A * R := by
  noncomm_ring

/-- The restoration-stage trace cost follows from two PSD brackets. -/
theorem restoration_squareTrace_le (Q A : Mat) (c : ℝ)
    (hQ : Q.PosDef) (hplus : (c • Q + A).PosSemidef)
    (hminus : (c • Q - A).PosSemidef) :
    squareTrace A Q⁻¹ ≤ 3 * c ^ 2 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hright : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hInvSym : (Q⁻¹)ᵀ = Q⁻¹ := by
    simpa using hQ.inv.isHermitian.eq
  have hcong : (Q⁻¹ * (c • Q + A) * Q⁻¹).PosSemidef := by
    have h := hplus.conjTranspose_mul_mul_same Q⁻¹
    simpa [hInvSym] using h
  have htraceNonneg : 0 ≤ Matrix.trace ((Q⁻¹ * (c • Q + A) * Q⁻¹) * (c • Q - A)) :=
    trace_mul_psd_nonneg _ _ hcong hminus
  have hcycle : Matrix.trace ((Q⁻¹ * (c • Q + A) * Q⁻¹) * (c • Q - A)) =
      Matrix.trace ((c • Q + A) * Q⁻¹ * (c • Q - A) * Q⁻¹) := by
    calc
      Matrix.trace ((Q⁻¹ * (c • Q + A) * Q⁻¹) * (c • Q - A)) =
          Matrix.trace (Q⁻¹ * ((c • Q + A) * Q⁻¹ * (c • Q - A))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((c • Q + A) * Q⁻¹ * (c • Q - A)) * Q⁻¹) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((c • Q + A) * Q⁻¹ * (c • Q - A) * Q⁻¹) := by
            simp only [Matrix.mul_assoc]
  have hprod : (c • Q + A) * Q⁻¹ * (c • Q - A) * Q⁻¹ =
      c ^ 2 • (1 : Mat) - A * Q⁻¹ * A * Q⁻¹ := by
    let C : Mat := c • Q
    have hL : (c • Q) * Q⁻¹ = c • (1 : Mat) := by
      rw [Matrix.smul_mul, hright]
    calc
      (c • Q + A) * Q⁻¹ * (c • Q - A) * Q⁻¹ =
          C * Q⁻¹ * C * Q⁻¹ - C * Q⁻¹ * A * Q⁻¹ +
            A * Q⁻¹ * C * Q⁻¹ - A * Q⁻¹ * A * Q⁻¹ := by
              dsimp [C]
              exact bracket_product_expand _ _ _
      _ = c ^ 2 • (1 : Mat) - A * Q⁻¹ * A * Q⁻¹ := by
        have hcc : C * Q⁻¹ * C * Q⁻¹ = c ^ 2 • (1 : Mat) := by
          calc
            C * Q⁻¹ * C * Q⁻¹ = (C * Q⁻¹) * (C * Q⁻¹) := by noncomm_ring
            _ = (c • (1 : Mat)) * (c • (1 : Mat)) := by rw [show C = c • Q by rfl, hL]
            _ = c ^ 2 • (1 : Mat) := by simp [smul_smul]; ring
        have hca : C * Q⁻¹ * A * Q⁻¹ = c • (A * Q⁻¹) := by
          rw [show C = c • Q by rfl, hL]
          simp only [Matrix.smul_mul, Matrix.one_mul]
        have hac : A * Q⁻¹ * C * Q⁻¹ = c • (A * Q⁻¹) := by
          calc
            A * Q⁻¹ * C * Q⁻¹ = (A * Q⁻¹) * (C * Q⁻¹) := by noncomm_ring
            _ = (A * Q⁻¹) * (c • (1 : Mat)) := by
              rw [show C = c • Q by rfl]
              rw [hL]
            _ = c • (A * Q⁻¹) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
        rw [hcc, hca, hac]
        module
  rw [hcycle, hprod, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htraceNonneg
  norm_num at htraceNonneg ⊢
  dsimp [squareTrace]
  linarith

end TriGauss
end
end Landau.Sharp
