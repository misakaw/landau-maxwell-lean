module
public import Sharp.SpeedRoot
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g x k : ℝ}

def remainder (μ : Measure (Space d)) (i : Fin d) (g t x : ℝ) :=
  Real.exp (2*g*t*(x-1))*(2*t*(clockRootD μ i t x)^2) +
    (Real.exp (2*t*(x-1))-Real.exp (2*g*t*(x-1))) *
      (2*t*∑ j, (clockRootD μ j t x)^2) / d

theorem remainder_bound (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g) (i : Fin d)
    (hk : 2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d*x/2*k) :
    remainder μ i g t x ≤ relaxationRate d*x/2*(k+2*g*t/(d:ℝ)) := by
  have hL := relaxationRate_pos hd
  have hv := hx.1
  have hn := hx.2
  have h₁ : Real.exp (2*t*(x-1)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn))
  have h₂ : Real.exp (2*g*t*(x-1)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn))
  have h₃ : Real.exp (2*t*(x-1))-Real.exp (2*g*t*(x-1)) ≤ 2*g*t := by
    linarith only [h₁,Real.add_one_le_exp (2*g*t*(x-1)),
      mul_nonneg (by positivity : 0 ≤ 2*g*t) hv]
  have h₄ := (clockRootD_sum hd hs ht hv).trans
    (mul_le_of_le_one_right (by positivity) (thermalFactor_le hd (mul_nonneg ht.le hv)))
  have hp : 0 ≤ 2*t*∑ j, (clockRootD μ j t x)^2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h' := div_le_div_of_nonneg_right (mul_le_mul h₃ h₄ hp (by positivity))
    (by positivity : 0 ≤ (d:ℝ))
  refine (add_le_add ((mul_le_of_le_one_left
    (by positivity : 0 ≤ 2*t*(clockRootD μ i t x)^2) h₂).trans hk) h').trans_eq ?_
  ring

theorem root_rough (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hx : x ∈ Icc (0:ℝ) 1) (i : Fin d) :
    2*t*(clockRootD μ i t x)^2 ≤ relaxationRate d * x/2*1 := by
  have hr := hx.1
  have hl := relaxationRate_pos hd
  have ha := Finset.single_le_sum (s := Finset.univ) (f := fun i => (clockRootD μ i t x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*t)).trans
    ((clockRootD_sum hd hs ht hr).trans (mul_le_mul_of_nonneg_left
      (thermalFactor_le hd (mul_nonneg ht.le hr)) (by positivity)))

#print axioms remainder_bound
#print axioms root_rough

end Speed

end
end Landau.Sharp
