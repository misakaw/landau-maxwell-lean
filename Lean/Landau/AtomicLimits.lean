module

public import Landau.AtomAsymptotic
public import Landau.EntropyFrame

@[expose] public section

/-! The two short-time limits in arbitrary coordinates. The effective
dimension uses affine collinearity of the actual initial velocities. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

variable {ν : Curve d} {A : Cloud ι d}

structure AtomicLimits (ν : Curve d) (A : Cloud ι d) : Prop where
  entropy : ∃ C : ℝ, Tendsto
    (fun h => entropyAt ν h - A.exponent/2 * Real.log (1/h)) (𝓝[>] (0:ℝ)) (𝓝 C)
  production :
    Tendsto (fun h => h * dissipationAt ν h) (𝓝[>] (0:ℝ)) (𝓝 (A.exponent/2))

theorem Cloud.physical_entropy (h : Weak ν) (hS : StaticEstimate d)
    (hs : Normalized A.start) (he : ν 0 = A.start) :
    ∃ C, Tendsto (fun t => entropyAt ν t + A.exponent/2 * Real.log t)
      (𝓝[>] (0:ℝ)) (𝓝 C) := by
  have h₀ : Normalized (ν 0) := he.symm ▸ hs
  obtain ⟨P,_,hp,hP⟩ := h₀.axes
  have hv := P.standard_path zero_lt_one h hP
  have he' : P.path 1 ν 0 = (A.moved P).start := by
    rw [P.path_zero,A.start_moved,he]
  obtain ⟨C,hc⟩ := entropy_expansion hv hS he'
  rw [A.exponent_moved] at hc
  refine ⟨C,hc.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg (fun a => a + A.exponent/2 * Real.log t) (h.frame_at hS h₀ hp ht).1

theorem Cloud.limits_of_balance (h : Weak ν) (hS : StaticEstimate d)
    (hs : Normalized A.start) (he : ν 0 = A.start)
    (hi : Dynamics.IntegratedLoss (entropyAt ν) (dissipationAt ν)) : AtomicLimits ν A := by
  obtain ⟨C,hc⟩ := physical_entropy h hS hs he
  refine ⟨⟨C,?_⟩,hi.logarithmic_rate (h.production_antitone hS (he.symm ▸ hs)) hc⟩
  simpa only [one_div,Real.log_inv,mul_neg,sub_neg_eq_add] using hc

theorem AtomicLimits.exponential (h : AtomicLimits ν A) :
    Tendsto (fun t => (Real.exp (2*t)-1) * dissipationAt ν t) (𝓝[>] (0:ℝ)) (𝓝 A.exponent) := by
  have hd : HasDerivAt (fun t => Real.exp (2*t)) 2 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).exp
  have he := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).mul h.production
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [slope_def_field,mul_zero,Real.exp_zero,sub_zero,← mul_assoc,div_mul_cancel₀ _ ht0.ne']

end
end Landau.Velocity.Atom
