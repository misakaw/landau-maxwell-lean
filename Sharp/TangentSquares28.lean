module
public import Sharp.TangentStandard28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def fourthCost := ProbabilityTheory.variance fluct (gaussianReal 0 1)

theorem centered_var (h : IsBrownianReal B P) (n : ℕ) (k : Fin (n+1)) :
    ProbabilityTheory.variance (centeredInc B n k) P = fourthCost := by
  rw [fourthCost,← covariance_self (centered_L2 h n k).aemeasurable,
    ← covariance_self fluct_meas.aemeasurable]
  exact (unitInc_law h n k).covariance_comp fluct_meas.aemeasurable fluct_meas.aemeasurable

def centeredTotal (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (w : Ω) :=
  ∑ k, centeredInc B n k w

theorem total_var (h : IsBrownianReal B P) (n : ℕ) :
    ProbabilityTheory.variance (centeredTotal B n) P = ((n:ℝ)+1)*fourthCost := by
  have hsum : centeredTotal B n = ∑ k, centeredInc B n k := by
    funext w
    rw [Finset.sum_apply,centeredTotal]
  rw [hsum,IndepFun.variance_sum (fun k _ => centered_L2 h n k)
    (fun _ _ _ _ hij => (centered_indep h n).indepFun hij)]
  simp [centered_var h]

theorem total_L2 (h : IsBrownianReal B P) (n : ℕ) : MemLp (centeredTotal B n) 2 P :=
  memLp_finsetSum Finset.univ (fun k _ => centered_L2 h n k)

variable [IsProbabilityMeasure P]

theorem total_mean (h : IsBrownianReal B P) (n : ℕ) :
    (∫ w, centeredTotal B n w ∂P) = 0 := by
  rw [show centeredTotal B n = (fun w => ∑ k, centeredInc B n k w) from rfl,
    integral_finsetSum _ (fun k _ => (centered_L2 h n k).integrable (by norm_num))]
  simp only [centered_mean h,Finset.sum_const_zero]

theorem total_sq (h : IsBrownianReal B P) (n : ℕ) :
    (∫ w, centeredTotal B n w ^ 2 ∂P) = ((n:ℝ)+1)*fourthCost := by
  have hv := total_var h n
  rw [variance_eq_integral (total_L2 h n).aemeasurable,total_mean h] at hv
  simpa only [sub_zero] using hv

end Tangent

end
end Landau.Sharp
