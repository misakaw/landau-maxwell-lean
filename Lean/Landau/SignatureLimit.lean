module

public import Landau.SignalWave
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-! The Gaussian characteristic function of each projected driver increment. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}

variable [NeZero d]

theorem cosine_jet (u : ℝ) :
    Tendsto (fun δ : ℝ => (Real.cos (Real.sqrt δ*u) - 1) / δ)
      (𝓝[>] 0) (𝓝 (-(u^2)/2)) := by
  have hf : Tendsto (fun δ : ℝ => Real.sqrt δ*u/2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun δ : ℝ => Real.sqrt δ*u/2) := by fun_prop
    simpa using (ht.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have hg := (continuousAt_dslope_same.mpr (Real.differentiable_sin (0:ℝ))).tendsto.comp hf
  rw [dslope_same,Real.deriv_sin,Real.cos_zero] at hg
  have hh := (hg.pow 2).const_mul (-(u^2)/2)
  rw [one_pow,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  let y := Real.sqrt δ * u / 2
  have he := sub_smul_dslope Real.sin 0 y
  rw [sub_zero,smul_eq_mul,Real.sin_zero,sub_zero] at he
  have hc : Real.cos (Real.sqrt δ*u) - 1 = -2 * (y * dslope Real.sin 0 y)^2 := by
    rw [he,show Real.sqrt δ*u = 2*y by dsimp [y]; ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq y]
  change -(u^2)/2 * dslope Real.sin 0 y ^ 2 = _
  rw [hc,eq_div_iff hp.ne']
  have hy : y^2 = δ*u^2/4 := by
    unfold y
    rw [div_pow,mul_pow,Real.sq_sqrt hp.le]
    norm_num
  rw [mul_pow,hy]
  ring

omit [NeZero d] in
theorem signature_cont (u : Load d) : Continuous (fun δ => signature δ u) := by
  unfold signature uniform
  fun_prop

@[simp] theorem signature_zero (u : Load d) : signature 0 u = 1 := by
  simp [signature,uniform_const]

theorem signature_jet (u : Load d) :
    Tendsto (fun δ => (signature δ u - 1)/δ) (𝓝[>] (0:ℝ))
      (𝓝 (-(uniform fun a => (u a)^2)/2)) := by
  have hh := (tendsto_finsetSum (Finset.univ : Finset (Channel d))
    (fun a _ => cosine_jet (u a))).const_mul (Fintype.card (Channel d) : ℝ)⁻¹
  have he : (Fintype.card (Channel d) : ℝ)⁻¹ * (∑ a, -(u a^2)/2) =
      -(uniform fun a => (u a)^2)/2 := by
    simp only [uniform,← Finset.sum_div,Finset.sum_neg_distrib]
    ring
  rw [he] at hh
  refine hh.congr fun δ => ?_
  unfold signature
  rw [← uniform_offset]
  simp only [uniform,← Finset.sum_div,mul_div_assoc]

theorem signature_log_jet (u : Load d) :
    Tendsto (fun δ => Real.log (signature δ u) / δ) (𝓝[>] (0:ℝ))
      (𝓝 (-(uniform fun a => (u a)^2)/2)) := by
  have h₀ : Tendsto (fun δ => signature δ u) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [signature_zero] using
      ((signature_cont u).continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))).tendsto
  have hg := (continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)).tendsto.comp h₀
  rw [dslope_same,Real.deriv_log,inv_one] at hg
  have hh := (signature_jet u).mul hg
  rw [mul_one] at hh
  refine hh.congr fun δ => ?_
  have he := sub_smul_dslope Real.log 1 (signature δ u)
  rw [Real.log_one,sub_zero,smul_eq_mul] at he
  simp only [Function.comp_apply,div_mul_eq_mul_div,he]

theorem signature_limit (u : Load d) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n => signature (mesh 1 n) u ^ (grid (mesh 1 n) t - grid (mesh 1 n) s))
      refineNat (𝓝 (Real.exp ((t-s)*(-(uniform fun a => (u a)^2)/2)))) := by
  have he := ((grid_limit zero_lt_one (hs.trans hst)).sub (grid_limit zero_lt_one hs)).mul
    ((signature_log_jet u).comp (mesh_right zero_lt_one))
  have hp : Tendsto (fun n => signature (mesh 1 n) u) refineNat (𝓝 1) := by
    simpa only [signature_zero,Function.comp_def] using ((signature_cont u).tendsto 0).comp (mesh_limit 1)
  refine he.rexp.congr' ?_
  filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hδ := mesh_pos zero_lt_one n
  have h₁ : 0 < signature (mesh 1 n) u := hn
  simp only [Function.comp_apply]
  rw [← Real.exp_log (pow_pos h₁ (grid (mesh 1 n) t-grid (mesh 1 n) s)),Real.log_pow,Nat.cast_sub (grid_mono hδ hst)]
  congr 1
  field_simp

end
end Landau.Velocity.Walk
