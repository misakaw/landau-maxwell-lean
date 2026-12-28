module
public import Sharp.TriMoment28Ready
public import Sharp.TriMoment28Blend
public import Sharp.TriMoment28Chart
public import Sharp.TriMoment28Chord
public import Sharp.TriMoment28End
public import Sharp.TriSpeed28Cost
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
open Landau.Velocity (vdot)
open Set Filter Topology
open scoped Matrix MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rotation
open Arc (clock lost)
open Estimates (velocity)
open Estimates (lower upper)

def Q1 (q lam : ℝ) (N : ℕ) (σ : Pattern N) : TriGauss.Mat :=
  TriGauss.mixCovariance (reduced q N σ) (Estimates.width q) lam

def P1 (q lam : ℝ) (N : ℕ) (σ : Pattern N) : TriGauss.Mat :=
  (1 - Estimates.width q * lam) • gamma q N σ + lam • gap q N σ

def Q3 (q δ η z : ℝ) (N : ℕ) (σ : Pattern N) (τ : BoolPattern N) : TriGauss.Mat :=
  rescale (Estimates.width q) (physicalCov q δ η z N σ τ)

def P3 (q η : ℝ) (N : ℕ) (σ : Pattern N) (τ : BoolPattern N) : TriGauss.Mat :=
  rescale (Estimates.width q) (offAxis η q N N σ τ 0)

theorem sym_isHermitian (a b c d e : ℝ) : (sym a b c d e).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sym]

theorem source_isHermitian : source.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [source]

theorem splitCold_isHermitian : splitCold.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [splitCold]

theorem residue_isHermitian (q : ℝ) (N i : ℕ) (σ : Pattern i) :
    (residue q N i σ).IsHermitian := by
  induction i with
  | zero => simp [residue]
  | succ i ih =>
    dsimp [residue]
    have hrot := Matrix.isHermitian_mul_mul_conjTranspose
      (applyLetter (σ 0) (lost q N i)) (ih (fun j => σ j.succ))
    have hsrc : (forcing (clock q N i) (lost q N i) • source).IsHermitian :=
      source_isHermitian.smul (by simp [isSelfAdjoint_iff])
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hrot.add hsrc

theorem offAxis_isHermitian (η q : ℝ) (N i : ℕ) (σ : Pattern i)
    (τ : BoolPattern i) (θ : ℝ) :
    (offAxis η q N i σ τ θ).IsHermitian := by
  induction i generalizing θ with
  | zero => simp [offAxis]
  | succ i ih =>
    rw [offAxis]
    let L := applyLetter (σ 0) (lost q N i)
    let a := if τ 0 then Angular.jumps q N i else -Angular.jumps q N i
    have hrot : (L * offAxis η q N i (fun j => σ j.succ) (fun j => τ j.succ)
        (θ + a) * Lᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose L
          (ih (fun j => σ j.succ) (fun j => τ j.succ) (θ + a))
    have hdistCore : ((η * forcing (clock q N i) (lost q N i)) • splitCold).IsHermitian :=
      splitCold_isHermitian.smul (by simp [isSelfAdjoint_iff])
    have hdist : (distortion η (forcing (clock q N i) (lost q N i)) θ).IsHermitian := by
      simpa [distortion, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose (cold θ) hdistCore
    simpa [L, a, Matrix.conjTranspose_eq_transpose_of_trivial] using hrot.add hdist

theorem baseCov_isHermitian (q : ℝ) (N : ℕ) (σ : Pattern N) :
    (baseCov q N σ).IsHermitian := by
  have hI : (Estimates.width q • (1 : TriGauss.Mat)).IsHermitian :=
    Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  exact hI.add (residue_isHermitian q N N σ)

theorem stateMat_isHermitian (w : State) : (mat w).IsHermitian := by
  exact sym_isHermitian _ _ _ _ _

theorem flowSigma_isHermitian (q : ℝ) (w : State) : (flowSigma q w).IsHermitian := by
  have hI : (velocity q • (1 : TriGauss.Mat)).IsHermitian :=
    Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff])
  exact hI.add (sym_isHermitian _ _ _ _ _)

theorem rescale_isHermitian {s : ℝ} {P : TriGauss.Mat} (hP : P.IsHermitian) :
    (rescale s P).IsHermitian := by
  have h := Matrix.isHermitian_mul_mul_conjTranspose (scaleInv s) hP
  simpa only [rescale, Matrix.conjTranspose_eq_transpose_of_trivial, trans_inv] using h

theorem rawVelocity_isHermitian (q : ℝ) (P V : TriGauss.Mat)
    (hP : P.IsHermitian) (hV : V.IsHermitian) :
    (rawVelocity q P V).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hPij : P i j = P j i := by simpa using hP.apply j i
  have hVij : V i j = V j i := by simpa using hV.apply j i
  simp [rawVelocity, Matrix.of_apply, hPij, hVij, add_comm]

theorem gamma_isHermitian (q : ℝ) (N : ℕ) (σ : Pattern N) :
    (gamma q N σ).IsHermitian := by
  exact rescale_isHermitian (rawVelocity_isHermitian q (baseCov q N σ)
    (flowSigma q (terminal rule Cov.model q N σ))
    (baseCov_isHermitian q N σ) (flowSigma_isHermitian q _))

theorem gap_isHermitian (q : ℝ) (N : ℕ) (σ : Pattern N) :
    (gap q N σ).IsHermitian := by
  have htarget : (target (Estimates.width q)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [target]
    · have hji : j ≠ i := Ne.symm hij
      simp [target, hij, hji]
  exact htarget.sub (rescale_isHermitian (baseCov_isHermitian q N σ))

theorem Q1_pos (q : ℝ) (hq : q ∈ Ico (1/2 : ℝ) 1) (N : ℕ) (hN : 0 < N) (σ : Pattern N)
    (lam : ℝ) (hlam : 0 ≤ lam) (hα : 0 < 1 - Estimates.width q * lam) :
    (Q1 q lam N σ).PosDef := by
  let s := Estimates.width q
  have hD : (reduced q N σ).PosDef := Rotation.reduced_pos hq hN σ
  have hE : (TriGauss.hotDiag s).PosSemidef := TriGauss.hotDiag_posSemidef s
    (sub_nonneg.mpr (pow_le_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2.le))
  have hαD : ((1-s*lam) • reduced q N σ).PosDef := hD.smul (by simpa [s] using hα)
  have hLamE : (lam • TriGauss.hotDiag s).PosSemidef := hE.smul hlam
  exact hαD.add_posSemidef (by simpa [Q1, s, TriGauss.mixCovariance] using hLamE)

theorem P1_isHermitian (q lam : ℝ) (N : ℕ) (σ : Pattern N) :
    (P1 q lam N σ).IsHermitian := by
  have hα : IsSelfAdjoint (1-Estimates.width q*lam) := by simp [isSelfAdjoint_iff]
  have hl : IsSelfAdjoint lam := by simp [isSelfAdjoint_iff]
  exact (gamma_isHermitian q N σ).smul hα |>.add
    ((gap_isHermitian q N σ).smul hl)

/-- First-stage Gaussian covariance score cost, averaged over the actual finite tree.
The three coefficients are kept explicit so later bounds can choose the mixing rate. -/
theorem Q1_squareTrace_uniform_le (q : ℝ) (N : ℕ) (H : Ready q N)
    (lam : ℝ) (hlam : 0 ≤ lam) (hα : 0 < 1 - Estimates.width q * lam) :
    uniform (fun σ => TriGauss.squareTrace (P1 q lam N σ) (Q1 q lam N σ)⁻¹ / 2) ≤
      69/100 + (lam / (1 - Estimates.width q * lam)) * (31/100) +
        (lam / (1 - Estimates.width q * lam))^2 * (63/100) := by
  let s := Estimates.width q
  let r := lam / (1-s*lam)
  have hs : 0 ≤ s := sub_nonneg.mpr
    (pow_le_one₀ (show 0 ≤ q by linarith only [H.clock.1]) H.clock.2.le)
  have hD (σ : Pattern N) : (reduced q N σ).PosDef := reduced_pos H.clock H.pos σ
  have hDK (σ : Pattern N) : (reduced q N σ)⁻¹ ≤ metric q N σ :=
    inverse_bound H.clock H.pos σ
  have hK (σ : Pattern N) : (metric q N σ).PosSemidef := by
    have hinv := (hD σ).inv.posSemidef
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      hinv.add (Matrix.le_iff.mp (hDK σ))
  have hpoint (σ : Pattern N) :
      TriGauss.squareTrace (P1 q lam N σ) (Q1 q lam N σ)⁻¹ / 2 ≤
        TriGauss.squareTrace (gamma q N σ) (metric q N σ) / 2 +
          r * Matrix.trace (gamma q N σ * metric q N σ * gap q N σ * metric q N σ) +
          r^2 * (TriGauss.squareTrace (gap q N σ) (metric q N σ) / 2) := by
    have hcost := TriGauss.squareTrace_mix_le
      (reduced q N σ) (metric q N σ) (gamma q N σ) (gap q N σ) s lam
      (hD σ) (hDK σ) hs hlam hα (gamma_isHermitian q N σ)
      (gap_isHermitian q N σ) (hK σ)
    have hhalf := div_le_div_of_nonneg_right hcost (by norm_num : (0:ℝ) ≤ 2)
    dsimp [Q1, P1, r, s] at hhalf ⊢
    unfold TriGauss.mixCovariance at hhalf
    unfold TriGauss.traceCross at hhalf
    calc
      _ ≤ (TriGauss.squareTrace (gamma q N σ) (metric q N σ) +
            2 * (lam / (1 - Estimates.width q * lam)) *
              Matrix.trace (gamma q N σ * metric q N σ * gap q N σ * metric q N σ) +
            (lam / (1 - Estimates.width q * lam))^2 *
              TriGauss.squareTrace (gap q N σ) (metric q N σ)) / 2 := hhalf
      _ = TriGauss.squareTrace (gamma q N σ) (metric q N σ) / 2 +
            (lam / (1 - Estimates.width q * lam)) *
              Matrix.trace (gamma q N σ * metric q N σ * gap q N σ * metric q N σ) +
            (lam / (1 - Estimates.width q * lam))^2 *
              (TriGauss.squareTrace (gap q N σ) (metric q N σ) / 2) := by ring
  have hm := uniform_mono hpoint
  simp only [uniform_add, uniform_scale] at hm
  have hr : 0 ≤ r := div_nonneg hlam (le_of_lt hα)
  have hr2 : 0 ≤ r^2 := sq_nonneg r
  have hC := mul_le_mul_of_nonneg_left H.cross hr
  have hJ := mul_le_mul_of_nonneg_left H.diffSq hr2
  nlinarith [H.gammaSq, hC, hJ]

/-- The hot entry of the chord metric has a sharp scalar bound. -/
theorem metric_hot_le (q : ℝ) (N : ℕ) (hq : q ∈ Ico (1/2:ℝ) 1)
    (hN : 0 < N) (σ : Pattern N) :
    metric q N σ 0 0 ≤ 2 / (3 - Estimates.width q) := by
  let s := Estimates.width q
  have hs : 0 < s := width_pos hq
  have hlo : 0 < lower q := lower_pos hq
  have hhi : 0 < upper q := upper_pos hq
  have hbase := base_range ⟨hq.1,hq.2.le⟩ hN σ
  have hdiag : lower q ≤ baseCov q N σ 0 0 := by
    have hp := Matrix.le_iff.mp hbase.1
    have hd := hp.diag_nonneg (i := (0 : Fin 3))
    simpa [Matrix.one_apply] using hd
  have hraw : rawChord q (baseCov q N σ) 0 0 ≤ upper q := by
    have h' : lower q + upper q - baseCov q N σ 0 0 ≤ upper q := by linarith
    simpa [rawChord] using h'
  have hmetric : metric q N σ 0 0 =
      s^2 * ((lower q * upper q)⁻¹ *
        ((lower q + upper q) - baseCov q N σ 0 0)) := by
    rw [metric, chord, lift_apply]
    have hf : factorAt s 0 = s := by simp [factorAt]
    rw [hf]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show rawChord q (baseCov q N σ) 0 0 =
      lower q + upper q - baseCov q N σ 0 0 by simp [rawChord]]
    ring
  have hcoef : 0 ≤ s^2 * (lower q * upper q)⁻¹ :=
    mul_nonneg (sq_nonneg s) (inv_nonneg.mpr (mul_nonneg hlo.le hhi.le))
  calc
    metric q N σ 0 0 = s^2 * ((lower q * upper q)⁻¹ *
        ((lower q + upper q) - baseCov q N σ 0 0)) := hmetric
    _ ≤ s^2 * ((lower q * upper q)⁻¹ * upper q) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left (by linarith only [hdiag])
          (inv_nonneg.mpr (mul_nonneg hlo.le hhi.le))
      · exact sq_nonneg s
    _ = s^2 / lower q := by field_simp [hlo.ne', hhi.ne']
    _ = 1 / (1 + q^4/2) := by
      rw [Estimates.lower_eq]
      change s^2 / (s^2 * (1 + q^4/2)) = 1 / (1 + q^4/2)
      field_simp [hs.ne']
    _ = 2 / (3 - s) := by
      dsimp [s, Estimates.width]
      have hd : 3 - (1 - q^4) = 2 * (1 + q^4/2) := by ring
      rw [hd]
      field_simp

theorem metric_posSemidef (q : ℝ) (N : ℕ) (hq : q ∈ Ico (1/2:ℝ) 1)
    (hN : 0 < N) (σ : Pattern N) : (metric q N σ).PosSemidef := by
  have hD := reduced_pos hq hN σ
  have hDK := inverse_bound hq hN σ
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    hD.inv.posSemidef.add (Matrix.le_iff.mp hDK)

theorem Q1_inv_le (q : ℝ) (N : ℕ) (hq : q ∈ Ico (1/2:ℝ) 1)
    (hN : 0 < N) (σ : Pattern N) (lam : ℝ) (hlam : 0 ≤ lam)
    (hα : 0 < 1-Estimates.width q*lam) :
    (Q1 q lam N σ)⁻¹ ≤ (1-Estimates.width q*lam)⁻¹ • metric q N σ := by
  have hs : 0 ≤ Estimates.width q := sub_nonneg.mpr
    (pow_le_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2.le)
  simpa [Q1, TriGauss.mixCovariance] using
    TriGauss.mixCovariance_inv_le (reduced q N σ) (metric q N σ)
      (Estimates.width q) lam (reduced_pos hq hN σ) (inverse_bound hq hN σ)
      hs hlam hα

theorem transverse_trace_eq (P : TriGauss.Mat) :
    Matrix.trace (TriGauss.transverseProjector * P) = sideTr P := by
  simp [TriGauss.transverseProjector, sideTr, Matrix.trace, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ]

theorem Q1_transverse_trace_le (q : ℝ) (N : ℕ) (hq : q ∈ Ico (1/2:ℝ) 1)
    (hN : 0 < N) (σ : Pattern N) (lam : ℝ) (hlam : 0 ≤ lam)
    (hα : 0 < 1-Estimates.width q*lam) :
    Matrix.trace (TriGauss.transverseProjector * (Q1 q lam N σ)⁻¹) ≤
      (1-Estimates.width q*lam)⁻¹ * sideTr (metric q N σ) := by
  have hs : 0 ≤ Estimates.width q := sub_nonneg.mpr
    (pow_le_one₀ (show 0 ≤ q by linarith only [hq.1]) hq.2.le)
  have h := TriGauss.mixCovariance_projected_trace_le
    (reduced q N σ) (metric q N σ) TriGauss.transverseProjector
    (Estimates.width q) lam (reduced_pos hq hN σ) (inverse_bound hq hN σ)
    (metric_posSemidef q N hq hN σ) TriGauss.transverseProjector_posSemidef
    hs hlam hα
  simpa [Q1, TriGauss.mixCovariance, transverse_trace_eq] using h

theorem Q1_transverse_trace_uniform_le (q : ℝ) (N : ℕ) (H : Ready q N)
    (lam : ℝ) (hlam : 0 ≤ lam) (hα : 0 < 1-Estimates.width q*lam) :
    uniform (fun σ => Matrix.trace (TriGauss.transverseProjector * (Q1 q lam N σ)⁻¹)) ≤
      (1-Estimates.width q*lam)⁻¹ * (7/4) := by
  have hpt := fun σ => Q1_transverse_trace_le q N H.clock H.pos σ lam hlam hα
  have hm := uniform_mono hpt
  rw [uniform_scale] at hm
  have hnonneg : 0 ≤ (1-Estimates.width q*lam)⁻¹ := inv_nonneg.mpr (le_of_lt hα)
  have hready := mul_le_mul_of_nonneg_left H.trace2 hnonneg
  nlinarith [hm, hready]

theorem Q1_hot_precision_le (q : ℝ) (N : ℕ) (H : Ready q N)
    (σ : Pattern N) (lam : ℝ) (hlam : 0 ≤ lam)
    (hα : 0 < 1-Estimates.width q*lam) :
    (Q1 q lam N σ)⁻¹ 0 0 ≤
      (1-Estimates.width q*lam)⁻¹ * (2/(3-Estimates.width q)) := by
  have hInv := Q1_inv_le q N H.clock H.pos σ lam hlam hα
  have hd := (Matrix.le_iff.mp hInv).diag_nonneg (i := (0 : Fin 3))
  have hcoord : (Q1 q lam N σ)⁻¹ 0 0 ≤
      (1-Estimates.width q*lam)⁻¹ * metric q N σ 0 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using hd
  have hαnonneg : 0 ≤ (1-Estimates.width q*lam)⁻¹ := inv_nonneg.mpr (le_of_lt hα)
  exact hcoord.trans (mul_le_mul_of_nonneg_left (metric_hot_le q N H.clock H.pos σ)
    hαnonneg)

theorem alpha1_inv_le (q lam : ℝ) (h : Estimates.width q * lam ≤ 1/200) :
    (1-Estimates.width q*lam)⁻¹ ≤ 200/199 := by
  have ha : 0 < 1-Estimates.width q*lam := by linarith
  rw [inv_le_iff_one_le_mul₀ ha]
  nlinarith [h]

theorem Q1_hot_precision_le_682 (q : ℝ) (N : ℕ) (H : Ready q N)
    (σ : Pattern N) (lam : ℝ) (hlam : 0 ≤ lam)
    (hw : Estimates.width q ≤ 77/1521)
    (hmix : Estimates.width q*lam ≤ 1/200) :
    (Q1 q lam N σ)⁻¹ 0 0 ≤ 341/500 := by
  have hα : 0 < 1-Estimates.width q*lam := by linarith
  have hinv := Q1_hot_precision_le q N H σ lam hlam hα
  have hs : 0 < 3-Estimates.width q := by linarith [hw]
  have hnum : (400:ℝ) ≤ (341/500) * (199*(3-Estimates.width q)) := by
    nlinarith [hw]
  have hrat : (200/199:ℝ) * (2/(3-Estimates.width q)) ≤ 341/500 := by
    rw [show (200/199:ℝ) * (2/(3-Estimates.width q)) =
      400 / (199*(3-Estimates.width q)) by field_simp [hs.ne']; ring]
    exact (div_le_iff₀ (mul_pos (by norm_num) hs)).2 hnum
  exact hinv.trans (by
    calc
      (1-Estimates.width q*lam)⁻¹ * (2/(3-Estimates.width q)) ≤
          (200/199:ℝ) * (2/(3-Estimates.width q)) :=
            mul_le_mul_of_nonneg_right (alpha1_inv_le q lam hmix) (by positivity)
      _ ≤ 341/500 := hrat)

theorem Q1_transverse_trace_uniform_le_44_25 (q : ℝ) (N : ℕ) (H : Ready q N)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hmix : Estimates.width q*lam ≤ 1/200) :
    uniform (fun σ => Matrix.trace
      (TriGauss.transverseProjector * (Q1 q lam N σ)⁻¹)) ≤ 44/25 := by
  have hα : 0 < 1-Estimates.width q*lam := by linarith
  have hgeneral := Q1_transverse_trace_uniform_le q N H lam hlam hα
  have halpha := alpha1_inv_le q lam hmix
  have hnonneg : (0:ℝ) ≤ 7/4 := by norm_num
  have hbound : (1-Estimates.width q*lam)⁻¹*(7/4) ≤ (200/199:ℝ)*(7/4) :=
    mul_le_mul_of_nonneg_right halpha hnonneg
  have hnum : (200/199:ℝ)*(7/4) ≤ 44/25 := by norm_num
  exact hgeneral.trans (hbound.trans hnum)



theorem Q3_pos (q δ η z : ℝ) (N : ℕ) (hq : q ∈ Ico (1/2 : ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0 : ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0 : ℝ) 1) (σ : Pattern N) (τ : BoolPattern N) :
    (Q3 q δ η z N σ τ).PosDef := by
  exact rescale_pos (width_pos hq)
    (physical_pos hq hN hδ hη hz σ τ)

theorem P3_isHermitian (η q : ℝ) (N : ℕ) (σ : Pattern N) (τ : BoolPattern N) :
    (P3 q η N σ τ).IsHermitian := by
  exact rescale_isHermitian (offAxis_isHermitian η q N N σ τ 0)

end Rotation
end
end Landau.Sharp.TriMoment
