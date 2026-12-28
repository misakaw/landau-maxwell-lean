module
public import Sharp.WorkCut28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}


def recip (s : ℝ) : ℝ := (Real.sqrt s)⁻¹

theorem scale_gauss (hs : 0 < s) (x : Space d) :
    gauss s x = (recip s)^d * gauss 1 (recip s • x) := by
  have he : Real.sqrt (Real.pi*(2*s)) = Real.sqrt (Real.pi*(2*1)) * Real.sqrt s := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  unfold gauss
  rw [he,mul_inv_rev,mul_pow,r2_smul]
  unfold recip
  rw [inv_pow (Real.sqrt s) 2,Real.sq_sqrt hs.le]
  rw [show -(s⁻¹ * r2 x) / (2*1) = -r2 x / (2*s) by field_simp]
  ring

theorem scale_D (hs : 0 < s) (x : Space d) (i : Fin d) :
    D i (gauss s) x = (recip s)^(d+1) * D i (gauss 1) (recip s • x) := by
  have he : (recip s)^2 = s⁻¹ := by rw [recip,inv_pow,Real.sq_sqrt hs.le]
  rw [D_gauss,D_gauss,scale_gauss hs,Pi.smul_apply,smul_eq_mul,pow_succ]
  rw [div_eq_mul_inv,← he]
  ring

theorem scaled_mix (μ : Measure (Space d)) (hs : 0 < s) (x : Space d) :
    mix μ 1 s x = (recip s)^d * average μ (recip s) (gauss 1) (recip s • x) := by
  unfold Velocity.average mix
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [kernel,scale_gauss hs,one_smul,smul_sub]

theorem scaled_partial (μ : Measure (Space d)) [IsFiniteMeasure μ] (hs : 0 < s)
    (x : Space d) (i : Fin d) :
    D i (mix μ 1 s) x = (recip s)^(d+1) *
      average μ (recip s) (D i (gauss 1)) (recip s • x) := by
  change D i (average μ 1 (gauss s)) x = _
  rw [(GaussTerm.normal hs).D_average i 1 μ]
  unfold Velocity.average
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [scale_D hs,one_smul,smul_sub]

theorem log_score (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hs : 0 < s)
    (x : Space d) (i : Fin d) :
    D i (logMix μ 1 s) x = D i (mix μ 1 s) x / mix μ 1 s x := by
  have he := D_exp i x (smooth_logMix μ 1 hs)
  simp_rw [exp_logMix μ 1 hs] at he
  rw [eq_div_iff (mix_pos _ _ _ hs).ne',he,mul_comm]

#print axioms log_score

end Work

end
end Landau.Sharp
