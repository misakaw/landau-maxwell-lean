module
public import Sharp.ClockRoot
public import Sharp.FisherClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


/-- The chord remainder for the reciprocal, with the trace term kept.
Equality holds at both spectral endpoints. -/
theorem clock_chord {M R q : ℝ} (hm : 0 < M)
    (hl : 1-R ≤ M) (hu : q*M ≤ q+R) :
    (1-R)*(q+R)*((1-M)^2/M) ≤ R^2+(1-M)*R*(q-1+R) := by
  rw [← mul_div_assoc,div_le_iff₀ hm]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def clockTrace {d : ℕ} (M : Fin d → ℝ) := ∑ i, (1-M i)^2/M i

theorem clock_trace (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    (1-thermalFactor d t)*(order d+thermalFactor d t)*clockTrace (prescribed μ t) ≤
      (d:ℝ)*thermalFactor d t^2 := by
  let q := order d
  let R := thermalFactor d t
  let M := prescribed μ t
  have hq : 0 < q := order_pos hd
  have hR : 0 < R := thermalFactor_pos d t
  have hl (i : Fin d) : 1-R ≤ M i := by
    dsimp only [M,prescribed,R]
    linarith only [mul_nonneg hR.le (hs.diffusivity_nonneg hd i)]
  have hu (i : Fin d) : q*M i ≤ q+R := by
    have hu' : q*diffusivity μ i ≤ q+1 := by
      rw [diffusivity,show order d = q from rfl,mul_div_cancel₀ _ hq.ne']
      unfold q order
      linarith only [hs.diag_nonneg i]
    change q*(1+R*(diffusivity μ i-1)) ≤ q+R
    linarith only [mul_le_mul_of_nonneg_right hu' hR.le]
  have hsum : ∑ i, (1-M i) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,(hs.prescribed_allowed hd ht.le).trace,sub_self]
  change (1-R)*(q+R)*clockTrace M ≤ (d:ℝ)*R^2
  rw [clockTrace,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    clock_chord (prescribed_strict hd hs ht i) (hl i) (hu i))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.sum_mul,hsum,zero_mul,zero_mul,add_zero]

theorem clock_decay_chord {q z : ℝ} (hq : 1 ≤ q) (hz : 0 ≤ z) :
    (q+1)*z*Real.exp (-z) ≤ (1-Real.exp (-z))*(q+Real.exp (-z)) := by
  have h₁ := Real.self_le_sinh_iff.mpr hz
  rw [Real.sinh_eq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (sub_nonneg.mpr hq)
  have h₃ : (q+1)*z ≤ q*(Real.exp z - 1) + (1-Real.exp (-z)) := by
    linarith only [h₁,h₂]
  have hi : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq (by
    linear_combination q*hi)

theorem clock_trace_decay (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) :
    relaxationRate d*t * clockTrace (prescribed μ t) ≤ thermalFactor d t := by
  have hq : 1 ≤ order d := by
    unfold order
    linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have he := clock_decay_chord hq (mul_pos (relaxationRate_pos hd) ht).le
  rw [show order d+1 = (d:ℝ) by unfold order;ring,← neg_mul] at he
  have hi : 0 ≤ clockTrace (prescribed μ t) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (prescribed_strict hd hs ht i).le
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ (mul_pos hd' (thermalFactor_pos d t))
  have hb := (mul_le_mul_of_nonneg_right he hi).trans (clock_trace hd hs ht)
  unfold thermalFactor at *
  linarith only [hb]

#print axioms clock_trace_decay

end
end Landau.Sharp
