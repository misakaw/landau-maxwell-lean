module
public import Sharp.Trace29TailPath
public import Sharp.ShadowLaw29Affine
public import Sharp.TangentSpectral28
public import Sharp.Lyre29Tilt
public import Sharp.Chime29Moment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Trace29Tail
open Chime (Moments)
open Lyre (Light)
open Tangent
open ShadowLaw
variable {d q : ℕ} {μ : Measure (Space d)} {f : Space d → ℝ} {n : ℕ}

theorem moments_of_light (hlight : Light μ) : Moments μ := by
  obtain ⟨a,ha,he⟩ := hlight
  intro n f hf
  obtain ⟨C,hC,hgrowth⟩ := hf.growthBound
  let m : ℕ := 2*n
  let δ : ℝ := min 1 (a/(2*((m:ℝ)+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ a/(2*((m:ℝ)+1)) := min_le_right _ _
  have hδinv : 1 ≤ δ⁻¹ := by
    by_contra hn
    have hl : δ⁻¹ < 1 := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_right hl hδ
    rw [inv_mul_cancel₀ hδ.ne'] at hm
    nlinarith
  have hmδ : (m:ℝ)*δ ≤ a/2 := by
    have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have htmp : (m:ℝ)*(a/(2*((m:ℝ)+1))) ≤ a/2 := by
      have hx : 0 < (m:ℝ)+1 := by positivity
      field_simp
      nlinarith [ha, hm0]
    exact (mul_le_mul_of_nonneg_left hδa hm0).trans htmp
  have hpoly (u : ℝ) (hu : 0 ≤ u) :
      (1+u)^(m:ℕ) ≤ (δ⁻¹)^(m:ℕ)*Real.exp (((m:ℝ)*δ)*u) := by
    have heu := Real.add_one_le_exp (δ*u)
    have hbase : 1+u ≤ δ⁻¹*Real.exp (δ*u) := by
      have hmul := mul_le_mul_of_nonneg_left heu (inv_nonneg.mpr hδ.le)
      calc
        1+u ≤ δ⁻¹+u := by nlinarith [hδinv]
        _ = δ⁻¹*(δ*u)+δ⁻¹*1 := by field_simp [hδ.ne']; ring
        _ ≤ δ⁻¹*Real.exp (δ*u) := by simpa [mul_add] using hmul
    calc
      (1+u)^(m:ℕ) ≤ (δ⁻¹*Real.exp (δ*u))^(m:ℕ) := by
        exact pow_le_pow_left₀ (by linarith) hbase _
      _ = (δ⁻¹)^(m:ℕ)*Real.exp (((m:ℝ)*δ)*u) := by
        rw [mul_pow,← Real.exp_natCast_mul]
        congr 1
        ring
  have hgrowth' (x : Space d) :
      ‖f x‖ ≤ (C*(1+(d:ℝ))^n*(δ⁻¹)^m)*Real.exp (a*‖x‖) := by
    have hr : 0 ≤ ‖x‖ := norm_nonneg _
    have hr2 : r2 x ≤ (d:ℝ)*‖x‖^2 := r2_norm x
    have hbase : 1+r2 x ≤ (1+(d:ℝ))*(1+‖x‖)^2 := by
      nlinarith [sq_nonneg (‖x‖-1), sq_nonneg ‖x‖, hr2]
    have hpow := pow_le_pow_left₀ (by linarith [r2_nonneg x]) hbase n
    have hg := hgrowth x
    have hexp := hpoly ‖x‖ (norm_nonneg _)
    calc
      ‖f x‖ ≤ C*(1+r2 x)^n := hg
      _ ≤ C*((1+(d:ℝ))*(1+‖x‖)^2)^n := by
        exact mul_le_mul_of_nonneg_left hpow hC
      _ = C*(1+(d:ℝ))^n*(1+‖x‖)^(m:ℕ) := by
        rw [mul_pow, pow_mul]
        ring
      _ ≤ C*(1+(d:ℝ))^n*((δ⁻¹)^m*Real.exp (((m:ℝ)*δ)*‖x‖)) := by
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (C*(1+(d:ℝ))^n*(δ⁻¹)^m)*Real.exp (a*‖x‖) := by
        calc
          C*(1+(d:ℝ))^n*((δ⁻¹)^m*Real.exp (((m:ℝ)*δ)*‖x‖)) =
              (C*(1+(d:ℝ))^n*(δ⁻¹)^m)*Real.exp (((m:ℝ)*δ)*‖x‖) := by ring
          _ ≤ (C*(1+(d:ℝ))^n*(δ⁻¹)^m)*Real.exp (a*‖x‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right (by linarith [hmδ]) (norm_nonneg _)
  have hm' : AEStronglyMeasurable f μ := hf.smooth.continuous.aestronglyMeasurable
  have hdom : Integrable (fun x => (C*(1+(d:ℝ))^n*(δ⁻¹)^m)*Real.exp (a*‖x‖)) μ :=
    he.const_mul _
  exact hdom.mono' hm' (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hgrowth' x)

end Trace29Tail
end
end Landau.Sharp
