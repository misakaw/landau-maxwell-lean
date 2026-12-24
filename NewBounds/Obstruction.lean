module

public import NewBounds.Differential

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}




variable {C A K : ℝ}

private theorem rescale {l : ℝ} (hl : 0 < l) :
    Tendsto (fun t : ℝ => l*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨by simpa using h0.const_mul l,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos hl ht

theorem exp_slope (k : ℝ) :
    Tendsto (fun t : ℝ => (1-Real.exp (-k*t))/t) (𝓝[>] (0:ℝ)) (𝓝 k) := by
  have hd : HasDerivAt (fun t => Real.exp (-k*t)) (-k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-k)).exp
  have hl := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).neg
  rw [neg_neg] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [slope_def_field,mul_zero,Real.exp_zero,sub_zero]
  ring

/-- Use two contracting time scales to test any comparison retaining
the squared anisotropy penalty. -/
theorem local_obstruction {q H : ℝ → ℝ} (hC : 0 < C) (hA : 0 < A) (hK : 0 < K)
    (hq : Tendsto (fun t => (1-q t)/t) (𝓝[>] (0:ℝ)) (𝓝 (C/A)))
    (hH : Tendsto (fun t => t*H t) (𝓝[>] (0:ℝ)) (𝓝 (1/K)))
    (h : ∀ x y : ℝ, 0 < x → x < y →
      q y + (1-Real.exp (-2*(y-x)))*(H y)^2*(1-q x)^2/(256*C) ≤
        Real.exp (-2*(y-x))*q x) :
    2/C + 1/(128*K^2*A^2) ≤ 1/A := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hh := tendsto_const_nhds (x := (1:ℝ)) |>.sub (h0.mul hq)
    rw [zero_mul,sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    rw [mul_div_cancel₀ _ hp.ne',sub_sub_cancel]
  have bound_l (l : ℝ) (hl : 1 < l) :
      2/C + 1/(128*K^2*l^2*A^2) ≤ 1/A := by
    have hl' : 0 < l := by linarith
    have ht := rescale hl'
    have hy := hq.comp ht
    have hz := hH.comp ht
    have hlim := (exp_slope (2*(l-1))).mul
      (h1.add ((((hz.div_const l).pow 2).mul (hq.pow 2)).div_const (256*C)))
    have hlim' := (hy.const_mul l).sub hq
    have hi : 2*(l-1)*(1+((1/K)/l)^2*(C/A)^2/(256*C)) ≤ l*(C/A)-C/A := by
      apply le_of_tendsto_of_tendsto hlim hlim'
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have hp : 0 < t := ht0
      have hs := h t (l*t) hp (by nlinarith)
      dsimp only [Function.comp_apply]
      rw [show -(2*(l-1))*t = -2*(l*t-t) by ring]
      field_simp at hs ⊢
      linarith only [hs]
    have hd : 0 < l-1 := by linarith
    field_simp at hi ⊢
    linarith only [hi]
  have hl : Tendsto (fun l : ℝ => l) (𝓝[>] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hb := tendsto_const_nhds (x := 2/C) |>.add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div
      (((hl.pow 2).const_mul (128*K^2)).mul_const (A^2)) (by positivity))
  simp only [one_pow,mul_one] at hb
  exact le_of_tendsto hb ((eventually_mem_set.mpr self_mem_nhdsWithin).mono bound_l)

end
end Landau.Velocity.Gap
