module
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
namespace Landau.Sharp
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual.Delta.Axes

def expRem3 (k t : ℝ) :=
  (Real.exp (-k*t) - 1 + k*t - (k^2/2)*t^2) / t^3

private def expRem3_num0 (k t : ℝ) :=
  Real.exp (-k*t) - 1 + k*t - (k^2/2)*t^2
private def expRem3_num1 (k t : ℝ) :=
  -k*Real.exp (-k*t) + k - k^2*t
private def expRem3_num2 (k t : ℝ) :=
  k^2*Real.exp (-k*t) - k^2
private def expRem3_num3 (k t : ℝ) :=
  -k^3*Real.exp (-k*t)

private theorem exp_inner_deriv (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-k*x)) (-k*Real.exp (-k*t)) t := by
  convert (Real.hasDerivAt_exp (-k*t)).comp t ((hasDerivAt_id' t).const_mul (-k)) using 1
  · ext x; simp only [Function.comp_apply]
  · ring

private theorem expRem3_num0_deriv (k t : ℝ) :
    HasDerivAt (expRem3_num0 k) (expRem3_num1 k t) t := by
  have he := exp_inner_deriv k t
  have hi := hasDerivAt_id' t
  have h2 := hi.pow 2
  convert (((he.sub_const 1).add (hi.const_mul k)).sub (h2.const_mul (k^2/2))) using 1
  · ext x; simp [expRem3_num0]
  · simp [expRem3_num1]; ring

private theorem expRem3_num1_deriv (k t : ℝ) :
    HasDerivAt (expRem3_num1 k) (expRem3_num2 k t) t := by
  have he := exp_inner_deriv k t
  have hi := hasDerivAt_id' t
  convert (((he.const_mul (-k)).add_const k).sub (hi.const_mul (k^2))) using 1
  · ext x; simp [expRem3_num1]
  · simp [expRem3_num2]; ring

private theorem expRem3_num2_deriv (k t : ℝ) :
    HasDerivAt (expRem3_num2 k) (expRem3_num3 k t) t := by
  have he := exp_inner_deriv k t
  convert (he.const_mul (k^2)).sub_const (k^2) using 1
  · ext x; simp [expRem3_num2]
  · simp [expRem3_num3]; ring

private theorem expRem3_num0_tendsto (k : ℝ) :
    Tendsto (expRem3_num0 k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (expRem3_num0 k) 0 := by
    unfold expRem3_num0
    fun_prop
  simpa [expRem3_num0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_num1_tendsto (k : ℝ) :
    Tendsto (expRem3_num1 k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (expRem3_num1 k) 0 := by
    unfold expRem3_num1
    fun_prop
  simpa [expRem3_num1] using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_num2_tendsto (k : ℝ) :
    Tendsto (expRem3_num2 k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (expRem3_num2 k) 0 := by
    unfold expRem3_num2
    fun_prop
  simpa [expRem3_num2] using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_den0_tendsto : Tendsto (fun t : ℝ => t^3)
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => t^3) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_den1_tendsto : Tendsto (fun t : ℝ => 3*t^2)
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => 3*t^2) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_den2_tendsto : Tendsto (fun t : ℝ => 6*t)
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => 6*t) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem expRem3_num3_div_den3_tendsto (k : ℝ) :
    Tendsto (fun t : ℝ => expRem3_num3 k t / 6) (𝓝[>] (0:ℝ))
      (𝓝 (-k^3/6)) := by
  have hid : Tendsto (fun t : ℝ => -k*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))).const_mul (-k)
  have he : Tendsto (fun t : ℝ => Real.exp (-k*t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hid
  simpa [expRem3_num3, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    he.const_mul (-k^3) |>.div_const 6

private theorem expRem3_num2_div_den2_tendsto (k : ℝ) :
    Tendsto (fun t : ℝ => expRem3_num2 k t / (6*t)) (𝓝[>] (0:ℝ))
      (𝓝 (-k^3/6)) := by
  exact HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall (expRem3_num2_deriv k))
    (Filter.Eventually.of_forall fun t => by
      simpa using (hasDerivAt_id' t).const_mul (6:ℝ))
    (Filter.Eventually.of_forall fun _ => by norm_num)
    (expRem3_num2_tendsto k) expRem3_den2_tendsto
    (expRem3_num3_div_den3_tendsto k)

theorem expRem3_tendsto (k : ℝ) :
    Tendsto (expRem3 k) (𝓝[>] (0:ℝ)) (𝓝 (-k^3/6)) := by
  have h12 : Tendsto (fun t => expRem3_num1 k t / (3*t^2)) (𝓝[>] (0:ℝ))
      (𝓝 (-k^3/6)) := by
    exact HasDerivAt.lhopital_zero_nhdsGT
      (Filter.Eventually.of_forall (expRem3_num1_deriv k))
      (Filter.Eventually.of_forall fun t => by
        convert ((hasDerivAt_id' t).pow 2).const_mul (3:ℝ) using 1; ring_nf)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hpos : 0 < t := by simpa using ht
        exact mul_ne_zero (by norm_num) hpos.ne')
      (expRem3_num1_tendsto k) expRem3_den1_tendsto
      (expRem3_num2_div_den2_tendsto k)
  have h01 : Tendsto (fun t => expRem3_num0 k t / t^3) (𝓝[>] (0:ℝ))
      (𝓝 (-k^3/6)) := by
    exact HasDerivAt.lhopital_zero_nhdsGT
      (Filter.Eventually.of_forall (expRem3_num0_deriv k))
      (Filter.Eventually.of_forall fun t => by
        convert (hasDerivAt_id' t).pow 3 using 1; ring_nf)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hpos : 0 < t := by simpa using ht
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hpos.ne'))
      (expRem3_num0_tendsto k) expRem3_den0_tendsto h12
  exact h01.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; rfl)

theorem exp_eq_taylor3 {k t : ℝ} (ht : t ≠ 0) :
    Real.exp (-k*t) = 1 - k*t + (k^2/2)*t^2 + t^3*expRem3 k t := by
  unfold expRem3
  field_simp [ht]
  ring

#print axioms expRem3_tendsto
#print axioms exp_eq_taylor3

end Dual.Delta.Axes
end
end Landau.Sharp
