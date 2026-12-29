module
public import Sharp.TriSpeed28TreeCost
public import Sharp.TriMoment28Stein
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
open Set Filter Topology
open scoped Matrix MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rotation

theorem rescale_smul (s c : ℝ) (P : TriGauss.Mat) :
    rescale s (c • P) = c • rescale s P := by
  simp [rescale]

theorem Q3_lower (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) (σ : Pattern N) (τ : BoolPattern N) :
    (1-4*δ/3) • reduced q N σ ≤ Q3 q δ η z N σ τ := by
  have hc := caged_end ⟨hq.1,hq.2.le⟩ hN hη σ τ
  have hp := base_pos hq hN σ
  have hs : 0 ≤ Estimates.width q := (width_pos hq).le
  have hl := blend_lower hc hp.posSemidef.nonneg hs hδ.1 hz
  have hr := rescale_mono (Estimates.width q) hl
  rw [show rescale (Estimates.width q) ((1-4*δ/3) • baseCov q N σ) =
      (1-4*δ/3) • reduced q N σ by
        rw [rescale_smul]; rfl] at hr
  simpa [Q3, physicalCov] using hr

theorem Q3_caged (q δ η : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hη : |η| ≤ δ/2) (σ : Pattern N) (τ : BoolPattern N) :
    Caged (δ/3) (reduced q N σ) (P3 q η N σ τ) := by
  simpa [reduced, P3] using
    (caged_end ⟨hq.1,hq.2.le⟩ hN hη σ τ).rescale (Estimates.width q)

theorem inv_le_of_lower (Q D K : TriGauss.Mat) (α : ℝ)
    (hQ : Q.PosDef) (hD : D.PosDef) (hDK : D⁻¹ ≤ K)
    (hα : 0 < α) (hlower : α • D ≤ Q) : Q⁻¹ ≤ α⁻¹ • K := by
  have hαD : (α • D).PosDef := hD.smul hα
  have hinv := TriGauss.inv_antitone (α • D) Q hαD hQ hlower
  have hdetD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hscale : (α • D)⁻¹ = α⁻¹ • D⁻¹ := by
    simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using
      (Matrix.inv_smul' (A := D) (Units.mk0 α hα.ne') hdetD)
  have hDK' : α⁻¹ • D⁻¹ ≤ α⁻¹ • K :=
    smul_le_smul_of_nonneg_left hDK (inv_nonneg.mpr hα.le)
  calc
    Q⁻¹ ≤ (α • D)⁻¹ := hinv
    _ = α⁻¹ • D⁻¹ := hscale
    _ ≤ α⁻¹ • K := hDK'

theorem alpha3_inv_le (δ : ℝ) (hδ : δ ≤ 1/200) :
    (1-4*δ/3)⁻¹ ≤ 150/149 := by
  have hα : 0 < 1-4*δ/3 := by linarith
  rw [inv_le_iff_one_le_mul₀ hα]
  nlinarith

theorem Q3_inv_le (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) (σ : Pattern N) (τ : BoolPattern N) :
    (Q3 q δ η z N σ τ)⁻¹ ≤ (1-4*δ/3)⁻¹ • metric q N σ := by
  have hQ := Q3_pos q δ η z N hq hN hδ hη hz σ τ
  have hD := reduced_pos hq hN σ
  have hDK := inverse_bound hq hN σ
  exact inv_le_of_lower (Q3 q δ η z N σ τ) (reduced q N σ) (metric q N σ)
    (1-4*δ/3) hQ hD hDK (by linarith only [hδ.2])
    (Q3_lower q δ η z N hq hN hδ hη hz σ τ)

theorem Q3_hot_precision_le_069 (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) (σ : Pattern N) (τ : BoolPattern N)
    (hw : Estimates.width q ≤ 77/1521) :
    (Q3 q δ η z N σ τ)⁻¹ 0 0 ≤ 69/100 := by
  have hInv := Q3_inv_le q δ η z N hq hN hδ hη hz σ τ
  have hd := (Matrix.le_iff.mp hInv).diag_nonneg (i := (0 : Fin 3))
  have hcoord : (Q3 q δ η z N σ τ)⁻¹ 0 0 ≤
      (1-4*δ/3)⁻¹ * metric q N σ 0 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using hd
  have halpha := alpha3_inv_le δ hδ.2
  have hbase : 2/(3-Estimates.width q) ≤ 17/25 := by
    have hd : 0 < 3-Estimates.width q := by linarith [hw]
    rw [div_le_iff₀ hd]
    nlinarith [hw]
  have hnum : (150/149:ℝ)*(17/25) ≤ 69/100 := by norm_num
  have hαnonneg : 0 ≤ (1-4*δ/3)⁻¹ := inv_nonneg.mpr (by linarith only [hδ.2])
  have hbasepos : 0 ≤ 2/(3-Estimates.width q) :=
    div_nonneg (by norm_num) (by linarith [hw])
  exact hcoord.trans <| calc
    (1-4*δ/3)⁻¹ * metric q N σ 0 0 ≤
        (150/149:ℝ) * (2/(3-Estimates.width q)) := by
          exact (mul_le_mul_of_nonneg_left
            (metric_hot_le q N hq hN σ) hαnonneg).trans
            (mul_le_mul_of_nonneg_right halpha hbasepos)
    _ ≤ 69/100 := by nlinarith [hnum]

theorem Q3_transverse_trace_le (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) (σ : Pattern N) (τ : BoolPattern N) :
    Matrix.trace (TriGauss.transverseProjector * (Q3 q δ η z N σ τ)⁻¹) ≤
      (1-4*δ/3)⁻¹ * sideTr (metric q N σ) := by
  have hInv := Q3_inv_le q δ η z N hq hN hδ hη hz σ τ
  have hK := metric_posSemidef q N hq hN σ
  have hscaled : ((1-4*δ/3)⁻¹ • metric q N σ).PosSemidef :=
    hK.smul (inv_nonneg.mpr (by linarith only [hδ.2]))
  have htrace := TriGauss.trace_mul_psd_mono TriGauss.transverseProjector
    (Q3 q δ η z N σ τ)⁻¹ ((1-4*δ/3)⁻¹ • metric q N σ)
    TriGauss.transverseProjector_posSemidef hInv
  simpa [Matrix.mul_smul, Matrix.trace_smul, transverse_trace_eq] using htrace

theorem Q3_transverse_square_uniform_le (q δ η z : ℝ) (N : ℕ) (H : Ready q N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) :
    uniform (fun σ => Arc.uniform (fun τ =>
      (Matrix.trace (TriGauss.transverseProjector * (Q3 q δ η z N σ τ)⁻¹))^2)) ≤
      ((1-4*δ/3)⁻¹)^2 * (9/2) := by
  have hInvNonneg : 0 ≤ (1-4*δ/3)⁻¹ := inv_nonneg.mpr (by linarith only [hδ.2])
  have hpoint (σ : Pattern N) (τ : BoolPattern N) :
      (Matrix.trace (TriGauss.transverseProjector *
          (Q3 q δ η z N σ τ)⁻¹))^2 ≤
        ((1-4*δ/3)⁻¹)^2 * (sideTr (metric q N σ))^2 := by
    have htr := Q3_transverse_trace_le q δ η z N H.clock H.pos hδ hη hz σ τ
    have hQ := Q3_pos q δ η z N H.clock H.pos hδ hη hz σ τ
    have hleft : 0 ≤ Matrix.trace (TriGauss.transverseProjector *
        (Q3 q δ η z N σ τ)⁻¹) :=
      TriGauss.trace_mul_psd_nonneg _ _ TriGauss.transverseProjector_posSemidef
        hQ.inv.posSemidef
    have hside : 0 ≤ sideTr (metric q N σ) := by
      unfold sideTr
      exact add_nonneg ((metric_posSemidef q N H.clock H.pos σ).diag_nonneg (i := 1))
        ((metric_posSemidef q N H.clock H.pos σ).diag_nonneg (i := 2))
    have hright : 0 ≤ (1-4*δ/3)⁻¹ * sideTr (metric q N σ) :=
      mul_nonneg hInvNonneg hside
    have hsquare := (sq_le_sq₀ hleft hright).2 htr
    simpa [mul_pow] using hsquare
  have hinner (σ : Pattern N) : Arc.uniform (fun τ =>
      (Matrix.trace (TriGauss.transverseProjector * (Q3 q δ η z N σ τ)⁻¹))^2) ≤
      ((1-4*δ/3)⁻¹)^2 * (sideTr (metric q N σ))^2 := by
    have h := Angular.uniform_mono (hpoint σ)
    simpa [Angular.uniform_scale, Angular.uniform_const] using h
  have hm := uniform_mono hinner
  rw [uniform_scale] at hm
  have hready := mul_le_mul_of_nonneg_left H.trace4 (sq_nonneg ((1-4*δ/3)⁻¹))
  nlinarith [hm, hready]

theorem Q3_transverse_square_uniform_le_14_3 (q δ η z : ℝ) (N : ℕ) (H : Ready q N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) :
    uniform (fun σ => Arc.uniform (fun τ =>
      (Matrix.trace (TriGauss.transverseProjector * (Q3 q δ η z N σ τ)⁻¹))^2)) ≤
      14/3 := by
  have h := Q3_transverse_square_uniform_le q δ η z N H hδ hη hz
  have hinv := alpha3_inv_le δ hδ.2
  have hsq : (1-4*δ/3)⁻¹ ^ 2 ≤ (150/149:ℝ)^2 :=
    (sq_le_sq₀ (inv_nonneg.mpr (by linarith only [hδ.2])) (by norm_num)).2 hinv
  have hbound : ((1-4*δ/3)⁻¹)^2 * (9/2) ≤ 14/3 := by
    calc
      ((1-4*δ/3)⁻¹)^2 * (9/2) = (1-4*δ/3)⁻¹^2 * (9/2) := by ring
      _ ≤ (150/149:ℝ)^2 * (9/2) := mul_le_mul_of_nonneg_right hsq (by norm_num)
      _ ≤ 14/3 := by norm_num
  exact h.trans hbound

theorem Q3_P3_squareTrace_le (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) (σ : Pattern N) (τ : BoolPattern N) :
    TriGauss.squareTrace (P3 q η N σ τ) (Q3 q δ η z N σ τ)⁻¹ ≤
      3 * (δ / (3*(1-4*δ/3)))^2 := by
  let α := 1-4*δ/3
  let c := δ/(3*α)
  have hα : 0 < α := by dsimp [α]; linarith only [hδ.2]
  have hc : 0 ≤ c := by
    dsimp [c, α]
    exact div_nonneg hδ.1 (mul_nonneg (by norm_num) (by linarith only [hδ.2]))
  have hQ := Q3_pos q δ η z N hq hN hδ hη hz σ τ
  have hD := reduced_pos hq hN σ
  have hlow := Q3_lower q δ η z N hq hN hδ hη hz σ τ
  have hCaged := Q3_caged q δ η N hq hN hη σ τ
  have hcalpha : c*α = δ/3 := by
    dsimp [c]
    have hden : 3*α ≠ 0 := mul_ne_zero (by norm_num) hα.ne'
    field_simp [hden, hα.ne']
  have hCbound : (δ/3) • reduced q N σ ≤ c • Q3 q δ η z N σ τ := by
    calc
      (δ/3) • reduced q N σ = c • (α • reduced q N σ) := by
        rw [smul_smul, hcalpha]
      _ ≤ c • Q3 q δ η z N σ τ := smul_le_smul_of_nonneg_left hlow hc
  have hupper : P3 q η N σ τ ≤ c • Q3 q δ η z N σ τ := by
    exact hCaged.2.trans hCbound
  have hplusOrder : -(c • Q3 q δ η z N σ τ) ≤ P3 q η N σ τ := by
    calc
      -(c • Q3 q δ η z N σ τ) ≤ -((δ/3) • reduced q N σ) := neg_le_neg hCbound
      _ ≤ P3 q η N σ τ := by simpa using hCaged.1
  have hplus : (c • Q3 q δ η z N σ τ + P3 q η N σ τ).PosSemidef := by
    have hplusOrder0 : (0:TriGauss.Mat) ≤
        c • Q3 q δ η z N σ τ + P3 q η N σ τ := by
      simpa [sub_eq_add_neg, add_comm] using (sub_nonneg.mpr hplusOrder)
    simpa using (Matrix.le_iff.mp hplusOrder0)
  have hminus : (c • Q3 q δ η z N σ τ - P3 q η N σ τ).PosSemidef :=
    Matrix.le_iff.mp hupper
  have hcost := TriGauss.restoration_squareTrace_le
    (Q3 q δ η z N σ τ) (P3 q η N σ τ) c hQ hplus hminus
  simpa [c, α] using hcost

theorem Q3_P3_squareTrace_uniform_le (q δ η z : ℝ) (N : ℕ)
    (hq : q ∈ Ico (1/2:ℝ) 1) (hN : 0 < N)
    (hδ : δ ∈ Icc (0:ℝ) (1/200)) (hη : |η| ≤ δ/2)
    (hz : z ∈ Icc (0:ℝ) 1) :
    uniform (fun σ => Arc.uniform (fun τ =>
      TriGauss.squareTrace (P3 q η N σ τ) (Q3 q δ η z N σ τ)⁻¹)) ≤
      3 * (δ / (3*(1-4*δ/3)))^2 := by
  have hpt (σ : Pattern N) (τ : BoolPattern N) :=
    Q3_P3_squareTrace_le q δ η z N hq hN hδ hη hz σ τ
  have hinner (σ : Pattern N) : Arc.uniform (fun τ =>
      TriGauss.squareTrace (P3 q η N σ τ) (Q3 q δ η z N σ τ)⁻¹) ≤
      3 * (δ / (3*(1-4*δ/3)))^2 := by
    have ht := Angular.uniform_mono (hpt σ)
    simpa only [Angular.uniform_const] using ht
  have ho := uniform_mono hinner
  simpa only [uniform_const] using ho

end Rotation
end
end Landau.Sharp.TriMoment
