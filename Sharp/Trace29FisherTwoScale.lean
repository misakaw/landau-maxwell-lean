module
public import Sharp.Trace29Abstract
public import Sharp.Trace29PhysicalTrace
public import Sharp.Trace29PhysicalFisher

@[expose] public section
namespace Landau.Sharp.Trace29

open scoped Matrix MatrixOrder
set_option maxHeartbeats 3000000

/-- Separate the Loewner perturbation scale from the Frobenius scale. A
strictly improved inverse remainder absorbs the larger Loewner scale. -/
theorem fisher_covariance_bound_two_scale {d : ℕ} (Q A R : Mat d)
    (β δ η y : ℝ)
    (hβ : 0 < β) (hy : 0 ≤ y) (hyβ : y ≤ β)
    (hη : η * (1-δ) = δ)
    (hA : A.IsHermitian) (hR : R.PosSemidef)
    (hInv : Q⁻¹ = β⁻¹ • (1 : Mat d) + R)
    (hAQ : A * Q⁻¹ * A ≤ η^2 • Q)
    (hInvLo : β⁻¹ • (1 : Mat d) ≤ Q⁻¹)
    (hFrob : Matrix.trace (A*A) ≤ δ^2*y^2)
    (hRQ : Matrix.trace (R*Q) ≤ (1-δ)^2) :
    Matrix.trace (A*Q⁻¹*A*Q⁻¹) ≤ 3*δ^2 := by
  have hA2 : A*A ≤ (β*η^2) • Q := by
    have hAi : Aᵀ = A := by
      calc
        Aᵀ = Aᴴ := by simp
        _ = star A := (Matrix.star_eq_conjTranspose A).symm
        _ = A := hA.star_eq
    have hdiff : (Q⁻¹-β⁻¹ • (1:Mat d)).PosSemidef := Matrix.le_iff.mp hInvLo
    have hconj := hdiff.conjTranspose_mul_mul_same A
    have hconj' : (A*(Q⁻¹-β⁻¹ • (1:Mat d))*A).PosSemidef := by
      simpa [hAi] using hconj
    have hmat : A*Q⁻¹*A-A*(β⁻¹ • (1:Mat d))*A =
        A*(Q⁻¹-β⁻¹ • (1:Mat d))*A := by noncomm_ring
    have horder : A*(β⁻¹ • (1:Mat d))*A ≤ A*Q⁻¹*A := by
      apply Matrix.le_iff.mpr
      rw [hmat]
      exact hconj'
    have horder' : A*(β⁻¹ • (1:Mat d))*A ≤ η^2 • Q := horder.trans hAQ
    have hscale : A*(β⁻¹ • (1:Mat d))*A = β⁻¹ • (A*A) := by simp
    have hsmall : β⁻¹ • (A*A) ≤ η^2 • Q := by simpa [hscale] using horder'
    have hmul := smul_le_smul_of_nonneg_left hsmall hβ.le
    have hcancel : β • (β⁻¹ • (A*A)) = A*A := by
      rw [smul_smul]
      have hb : β*β⁻¹ = 1 := by field_simp
      rw [hb, one_smul]
    simpa [hcancel, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hEtaSq : η^2 * (1-δ)^2 = δ^2 := by nlinarith [hη]
  have hTerm2 : Matrix.trace (R*(A*A))/β ≤ δ^2 := by
    have h := trace_mul_psd_mono R (A*A) ((β*η^2) • Q) hR hA2
    have hscaled : Matrix.trace (R*((β*η^2) • Q)) =
        (β*η^2)*Matrix.trace (R*Q) := by simp
    rw [hscaled] at h
    have hcoef : 0 ≤ β*η^2 := mul_nonneg hβ.le (sq_nonneg η)
    have hbound : β*η^2*Matrix.trace (R*Q) ≤ β*δ^2 := by
      have hq := mul_le_mul_of_nonneg_left hRQ hcoef
      nlinarith [hq, hEtaSq]
    rw [div_le_iff₀ hβ]
    nlinarith [h, hbound]
  have hTerm3 : Matrix.trace (R*(A*Q⁻¹*A)) ≤ δ^2 := by
    have h := trace_mul_psd_mono R (A*Q⁻¹*A) (η^2 • Q) hR hAQ
    have hcoef : 0 ≤ η^2 := sq_nonneg η
    have hbound : η^2*Matrix.trace (R*Q) ≤ δ^2 := by
      have hq := mul_le_mul_of_nonneg_left hRQ hcoef
      nlinarith [hq, hEtaSq]
    rw [show Matrix.trace (R*(η^2 • Q)) = η^2*Matrix.trace (R*Q) by simp] at h
    exact h.trans hbound
  have hexpand : Matrix.trace (A*Q⁻¹*A*Q⁻¹) =
      Matrix.trace (A*A)/β^2 + Matrix.trace (R*(A*A))/β +
        Matrix.trace (R*(A*Q⁻¹*A)) := by
    let c : ℝ := β⁻¹
    have hprod : A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R) =
        c^2 • (A*A)+c • (A*R*A)+c • (A*A*R)+A*R*A*R := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one]
      module
    have h1 : Matrix.trace (A*R*A) = Matrix.trace (R*(A*A)) := by
      calc
        Matrix.trace (A*R*A) = Matrix.trace (A*(R*A)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((R*A)*A) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (R*(A*A)) := by simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (A*A*R) = Matrix.trace (R*(A*A)) := Matrix.trace_mul_comm _ _
    have h4 : Matrix.trace (A*R*A*R) = Matrix.trace (R*(A*R*A)) :=
      Matrix.trace_mul_comm (A*R*A) R
    have hmid : Matrix.trace (A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R)) =
        c^2*Matrix.trace (A*A)+2*c*Matrix.trace (R*(A*A))+
          Matrix.trace (R*(A*R*A)) := by
      calc
        _ = Matrix.trace (c^2 • (A*A)+c • (A*R*A)+c • (A*A*R)+A*R*A*R) :=
          congrArg Matrix.trace hprod
        _ = _ := by
          simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
          rw [h1,h2,h4]
          ring
    have hprod2 : A*Q⁻¹*A = c • (A*A)+A*R*A := by
      rw [hInv]
      dsimp [c]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      simp [Matrix.add_mul, Matrix.mul_assoc]
    have h3 : Matrix.trace (R*(A*Q⁻¹*A)) =
        c*Matrix.trace (R*(A*A))+Matrix.trace (R*(A*R*A)) := by
      rw [hprod2]
      simp only [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.mul_smul, smul_eq_mul]
    calc
      Matrix.trace (A*Q⁻¹*A*Q⁻¹) =
          Matrix.trace (A*(c • (1:Mat d)+R)*A*(c • (1:Mat d)+R)) := by rw [hInv]
      _ = c^2*Matrix.trace (A*A)+2*c*Matrix.trace (R*(A*A))+
            Matrix.trace (R*(A*R*A)) := hmid
      _ = Matrix.trace (A*A)/β^2+Matrix.trace (R*(A*A))/β+
            Matrix.trace (R*(A*Q⁻¹*A)) := by
              rw [h3]
              dsimp [c]
              field_simp
              ring
  rw [hexpand]
  have hmain : Matrix.trace (A*A)/β^2 ≤ δ^2*(y/β)^2 := by
    have h := div_le_div_of_nonneg_right hFrob (sq_nonneg β)
    have hEq : δ^2*y^2/β^2 = δ^2*(y/β)^2 := by field_simp
    rw [hEq] at h
    exact h
  have hratio : (y/β)^2 ≤ 1 := by
    have hy0 : 0 ≤ y/β := div_nonneg hy hβ.le
    have hy1 : y/β ≤ 1 := (div_le_one hβ).2 hyβ
    nlinarith [hy0, hy1]
  have hratio' := mul_le_mul_of_nonneg_left hratio (sq_nonneg δ)
  nlinarith [hmain, hTerm2, hTerm3, hratio']

/-- The regularized coefficient `δ/(1-δ)` gives the two relative Loewner
inequalities whenever each physical step has heat weight at least its drift
weight. -/
theorem physical_step_hpm {d : ℕ} (k b : Fin d)
    (w l δ j θ : ℝ) (a : Fin d → ℝ)
    (hw : l ≤ w) (hl : 0 ≤ l)
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1/6)
    (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hak : a k = 0)
    (haLower : ∀ b, -(1-j)*δ ≤ a b)
    (haAbs : ∀ b, |a b| ≤ δ) :
    0 ≤ (δ/(1-δ))*physicalStepVariance k w l δ j θ a b + l*a b ∧
    0 ≤ (δ/(1-δ))*physicalStepVariance k w l δ j θ a b - l*a b := by
  have hδle : δ ≤ 1 := by linarith
  have hden : 0 < 1-δ := by linarith
  have heta : 0 ≤ δ/(1-δ) := div_nonneg hδ hden.le
  have hscale : (δ/(1-δ))*(1-δ) = δ := by field_simp
  have habs := abs_le.mp (haAbs b)
  by_cases hbk : b = k
  · subst b
    have hv : 0 ≤ physicalStepVariance k w l δ j θ a k := by
      rw [physicalStepVariance]
      simp
      nlinarith [hw, hl, hδ, hak]
    constructor <;> nlinarith [mul_nonneg heta hv, mul_nonneg hl (sq_nonneg (a k))]
  · have hthetaA : -(1-j)*δ ≤ θ*a b := by
      by_cases hneg : a b < 0
      · have hmul := mul_le_mul_of_nonpos_right hθ1 hneg.le
        have hmono : a b ≤ θ*a b := by nlinarith [hmul]
        exact le_trans (haLower b) hmono
      · have hapos : 0 ≤ a b := le_of_not_gt hneg
        have hmul : 0 ≤ θ*a b := mul_nonneg hθ0 hapos
        nlinarith [hδ, hj0, hj1]
    have hcoef : j-δ ≤ j*(1-δ)+θ*a b := by nlinarith [hthetaA]
    have hv : (1-δ)*l ≤ physicalStepVariance k w l δ j θ a b := by
      unfold physicalStepVariance
      simp only [ite_eq_right hbk]
      have hmul := mul_le_mul_of_nonneg_left hcoef hl
      nlinarith [hw, hmul, hl]
    have hev : δ*l ≤ (δ/(1-δ))*physicalStepVariance k w l δ j θ a b := by
      have hmul := mul_le_mul_of_nonneg_left hv heta
      nlinarith [hscale]
    constructor
    · have hlow : -δ ≤ a b := (abs_le.mp (haAbs b)).1
      have hmul := mul_le_mul_of_nonneg_left hlow hl
      nlinarith [hev, hmul]
    · have hupp : a b ≤ δ := (abs_le.mp (haAbs b)).2
      have hmul := mul_le_mul_of_nonneg_left hupp hl
      nlinarith [hev, hmul]

/-- Physical finite-rotation Fisher bound with a regularized Loewner scale.
The scalar remainder budget is supplied explicitly so path construction can
prove it from its sharper drift-width estimate. -/
theorem physical_rotated_mixture_fisher_bound_two_scale {d : ℕ} [NeZero d]
    {ι : Type*} [Fintype ι]
    (O : ι → Mat d) (k : Fin d) (w l : ι → ℝ)
    (δ j θ η : ℝ) (a : Fin d → ℝ) (y : ℝ)
    (hd : 2 ≤ d) (hj : j * ((d : ℝ)-1) = 1) (hj0 : 0 ≤ j)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδlt : δ < 1) (hη : η*(1-δ)=δ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy : 0 < y)
    (hak : a k = 0) (hasum : ∑ b, a b = 0)
    (hasq : ∑ b, a b^2 ≤ δ^2)
    (hw : ∑ i, w i = y) (hl : ∀ i, 0 ≤ l i) (hly : ∑ i, l i ≤ y)
    (ha : ∀ b, a b ≤ j*δ)
    (hO : ∀ i, Matrix.transpose (O i)*O i = (1:Mat d))
    (hO' : ∀ i, O i*Matrix.transpose (O i) = (1:Mat d))
    (hplus : ∀ i b, 0 ≤ η*physicalStepVariance k (w i) (l i) δ j θ a b + l i*a b)
    (hminus : ∀ i b, 0 ≤ η*physicalStepVariance k (w i) (l i) δ j θ a b - l i*a b)
    (hQpos : (rotatedFamily O
      (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b)).PosDef)
    (hbudget : (d:ℝ) - (d:ℝ)*y/(y+j*∑ i, l i) ≤ (1-δ)^2) :
    Matrix.trace
      ((∑ i, l i • rotatedDiag (O i) a) *
       (rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b))⁻¹ *
       (∑ i, l i • rotatedDiag (O i) a) *
       (rotatedFamily O (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b))⁻¹) ≤
      3*δ^2 := by
  let Q : Mat d := rotatedFamily O
    (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b)
  let A : Mat d := ∑ i, l i • rotatedDiag (O i) a
  let D : ℝ := ∑ i, l i
  let β : ℝ := y+j*D
  have hβeq : β = ∑ i, (w i+j*l i) := by
    dsimp [β,D]
    calc
      y+j*∑ i,l i = (∑ i,w i)+j*∑ i,l i := by rw [hw]
      _ = (∑ i,w i)+∑ i,j*l i := by rw [← Finset.mul_sum]
      _ = ∑ i,(w i+j*l i) := by rw [Finset.sum_add_distrib]
  have hβle : y ≤ β := by
    dsimp [β,D]
    have hD : 0 ≤ ∑ i,l i := Finset.sum_nonneg fun i _ => hl i
    exact le_add_of_nonneg_right (mul_nonneg hj0 hD)
  have hβpos : 0 < β := lt_of_lt_of_le hy hβle
  have hβupper : β ≤ (d:ℝ)*y/((d:ℝ)-1) := by
    have hqNat : 0 < d-1 := by omega
    have hq : 0 < (d:ℝ)-1 := by
      have hdreal : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hjq : j*((d-1:ℕ):ℝ)=1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact hj
    have hmain := beta_upper_of_excess hqNat j y D β hjq hj0 hly (by rfl)
    simpa [Nat.cast_sub (by omega : 1 ≤ d), β, D] using hmain
  have htrace : Matrix.trace Q = (d:ℝ)*y := by
    dsimp [Q]
    apply physical_mixture_trace O _ w y hO
    · intro i
      exact physical_step_trace k (w i) (l i) δ j θ a hj hak hasum
    · exact hw
  have hupper : Q ≤ β • (1:Mat d) := by
    have hu := physical_covariance_upper O k w l j δ θ a β hO' hl hj0
      hδ0 hδ1 hθ0 hθ1 ha hβeq
    simpa [Q] using hu
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQpos.isUnit
  have hInvQ : Q⁻¹*Q = (1:Mat d) := Matrix.nonsing_inv_mul Q hdet
  let R : Mat d := Q⁻¹-β⁻¹ • (1:Mat d)
  have hInvLo : β⁻¹ • (1:Mat d) ≤ Q⁻¹ := inverse_lower_of_upper Q β hQpos hβpos hupper
  have hRpsd : R.PosSemidef := by simpa [R] using (Matrix.le_iff.mp hInvLo)
  have hInv : Q⁻¹ = β⁻¹ • (1:Mat d)+R := by dsimp [R]; module
  have hRtrace : Matrix.trace (R*Q) = (d:ℝ)-(d:ℝ)*y/β := by
    dsimp [R]
    rw [Matrix.sub_mul, Matrix.trace_sub]
    simp only [hInvQ, Matrix.trace_one, Fintype.card_fin]
    rw [show Matrix.trace ((β⁻¹ • (1:Mat d))*Q) = β⁻¹*Matrix.trace Q by simp,
      htrace]
    field_simp
  have hRQ : Matrix.trace (R*Q) ≤ (1-δ)^2 := by rw [hRtrace]; exact hbudget
  have hAQ : A*Q⁻¹*A ≤ η^2 • Q := by
    have horder := rotated_order_bound O
      (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) l a η hplus hminus
    have hPert : rotatedPerturbation O l a = ∑ i, l i • rotatedDiag (O i) a :=
      rotatedPerturbation_eq_sum O l a
    have hApert : A = rotatedPerturbation O l a := by
      dsimp [A]
      exact hPert.symm
    have hp : (η • Q+A).PosSemidef := by
      have hp' := Matrix.le_iff.mp horder.1
      simpa [Q, hApert, add_comm] using hp'
    have hm : (η • Q-A).PosSemidef := by
      have hm' := Matrix.le_iff.mp horder.2
      simpa [Q, hApert] using hm'
    have heta0 : 0 ≤ η := by
      by_contra hneg
      have hneg' : η < 0 := lt_of_not_ge hneg
      have hden : 0 < 1-δ := by linarith
      have hmul := mul_neg_of_neg_of_pos hneg' hden
      nlinarith [hη]
    exact aq_from_two_psd Q A η hQpos
      (by
        apply Matrix.isHermitian_iff_isSymm.mpr
        change Matrix.transpose (∑ i, l i • rotatedDiag (O i) a) =
          ∑ i, l i • rotatedDiag (O i) a
        simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, rotatedDiag_symmetric])
      heta0 hp hm
  have hAsym : A.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change Matrix.transpose (∑ i, l i • rotatedDiag (O i) a) =
      ∑ i, l i • rotatedDiag (O i) a
    simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, rotatedDiag_symmetric]
  have hFrob : Matrix.trace (A*A) ≤ δ^2*y^2 := by
    dsimp [A]
    exact rotated_sum_frobenius_bound O l a δ y hl hly hO hasq
  have hQeq : Q = rotatedFamily O
      (fun i b => physicalStepVariance k (w i) (l i) δ j θ a b) := rfl
  have hres := fisher_covariance_bound_two_scale Q A R β δ η y hβpos
    hy.le hβle hη hAsym hRpsd hInv hAQ hInvLo hFrob hRQ
  simpa [A,Q] using hres

end Landau.Sharp.Trace29
end
