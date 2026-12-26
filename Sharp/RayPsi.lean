module
public import Sharp.BrownianGain
public import Sharp.GainSlope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}


theorem brownianPsi_variance_right
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P)
    {c : ℝ≥0} (hc : c ≠ 0) (z : Space q) {a : ℝ}
    (ha : HasDerivWithinAt (fun x : ℝ => brownianPsi P B x.toNNReal z) a (Ioi (c:ℝ)) c) :
    1/((c:ℝ)+q+r2 z) ≤ 2*a := by
  have := r2_nonneg z
  apply log_gain_right (by positivity) ha
  intro y hy
  have hc' : 0 < (c:ℝ) := by positivity
  let t : ℝ≥0 := ⟨y-c,sub_nonneg.mpr hy.le⟩
  have he : c+t = y.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ (hc'.trans hy).le]
    change (c:ℝ)+(y-c) = y
    ring
  have hh := brownianPsi_gain hB hi hc t z
  rw [he] at hh
  rw [Real.toNNReal_coe,one_mul]
  exact hh

/-- The part of the zero-time entropy that changes under
    simultaneous scaling of transverse displacement and variance. -/
def rayPsi (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ)
    (c u : ℝ≥0) (z : Space q) (x : ℝ) :=
  brownianPsi P B (c + u * (x^2).toNNReal) (x • z)

theorem rayPsi_gain (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P)
    {c : ℝ≥0} (hc : c ≠ 0) (u : ℝ≥0) (z : Space q) {x : ℝ} (hx : 1 ≤ x) :
    Real.log ((c:ℝ)+u+q+r2 z+(u:ℝ)*(x^2-1)) - Real.log ((c:ℝ)+u+q+r2 z) ≤
      2*(rayPsi P B c u z x - rayPsi P B c u z 1) := by
  have hx' : 1 ≤ x^2 := by nlinarith
  let t : ℝ≥0 := ⟨(u:ℝ)*(x^2-1), mul_nonneg u.coe_nonneg (sub_nonneg.mpr hx')⟩
  have hz : r2 z ≤ r2 (x • z) := by
    rw [scaled_radius]
    exact le_mul_of_one_le_left (r2_nonneg z) hx'
  have he : c+u+t = c+u*(x^2).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,NNReal.coe_add,NNReal.coe_add,NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
    change (c:ℝ)+u+u*(x^2-1) = (c:ℝ)+u*x^2
    ring
  have hh := brownianPsi_joint_gain hB hi (by positivity : c+u ≠ 0) t hz
  rw [he,NNReal.coe_add] at hh
  simp only [rayPsi,one_pow,Real.toNNReal_one,mul_one,one_smul]
  exact hh

theorem rayPsi_derivative (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P)
    {c : ℝ≥0} (hc : c ≠ 0) {u : ℝ≥0} {z : Space q} {a : ℝ}
    (ha : HasDerivWithinAt (rayPsi P B c u z) a (Ioi 1) 1) :
    (u:ℝ)/((c:ℝ)+u+q+r2 z) ≤ a := by
  have hv : 0 < (c:ℝ)+u+q+r2 z := by have := r2_nonneg z; positivity
  suffices 2*(u:ℝ)/((c:ℝ)+u+q+r2 z) ≤ 2*a by
    rw [mul_div_assoc] at this
    linarith only [this]
  apply log_gain_right hv ha
  intro y hy
  apply le_trans _ (rayPsi_gain hB hi hc u z hy.le)
  refine sub_le_sub ?_ le_rfl
  apply Real.log_le_log (by have := sub_pos.mpr hy; positivity)
  linarith only [mul_nonneg u.coe_nonneg (sq_nonneg (y-1))]

end
end Landau.Sharp
