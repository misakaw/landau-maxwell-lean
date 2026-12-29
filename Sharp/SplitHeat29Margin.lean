module
public import Sharp.SplitHeat29Laws
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Leading
variable {j : ℝ}

theorem allowance (hj : 0 ≤ j) (hj' : j ≤ 1/2) :
    area j 1 + j*n j/3 ≤ budget j := by
  have ht : 0 ≤ 1835+6568*j-13120*j^2-7680*j^3-1600*j^4 := by
    have h₂ : j^2 ≤ j/2 := by nlinarith
    have h₃ := pow_le_pow_left₀ hj hj' 3
    have h₄ := pow_le_pow_left₀ hj hj' 4
    linarith only [hj,h₂,h₃,h₄]
  simp only [area,b0,b1,b2,b3,b4,budget,n]
  linarith only [mul_nonneg hj ht]

theorem major_cont (j : ℝ) : Continuous (major j) := by
  have he : major j = fun z => b0 j + 2*b1 j*z + 3*b2 j*z^2 + 4*b3 j*z^3 + 5*b4 j*z^4 :=
    funext (major_eq j)
  rw [he]
  fun_prop

theorem cost_cont (hj : 0 ≤ j) : ContinuousOn (cost j) (Icc 0 1) := by
  have hp : ∀ z ∈ Icc (0:ℝ) 1, p j z ≠ 0 := fun z hz =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (p_ge hj hz.2))
  have hc : Continuous (p j) := by unfold p; fun_prop
  have hC : Continuous (C j) := by unfold C B; fun_prop
  have hcp := hC.continuousOn.div hc.continuousOn hp
  unfold cost axial V A W D Y B
  fun_prop

/-- A uniform positive allowance for the scalar first-order model.
There is no finite-time limiting argument in this statement. -/
theorem allowance_integral (hj : 0 ≤ j) (hj' : j ≤ 1/2) :
    (∫ z in (0:ℝ)..1, cost j z) + j*n j/3 ≤ budget j := by
  have hc := (cost_cont hj).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have hm := (major_cont j).intervalIntegrable (μ:=volume) 0 1
  have he := intervalIntegral.integral_mono_on zero_le_one hc hm
    (fun _ hz => cost_le hj hz.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => area_derivative j z) hm,
    show area j 0 = 0 by simp [area],sub_zero] at he
  exact (add_le_add he le_rfl).trans (allowance hj hj')

#print axioms allowance_integral
end Leading

end SplitHeat
end Dual
end
end Landau.Sharp
