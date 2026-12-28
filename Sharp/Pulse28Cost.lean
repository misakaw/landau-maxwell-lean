module
public import Sharp.Pulse28Rate
public import Sharp.AngleLaw28Approx
public import Sharp.PlaneTilt28Kernel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

def bias (δ t τ : ℝ) :=
  (1-δ)*Real.exp (-8*t)*(speed τ^2+speed τ^4+speed τ^6)/3

def cost (δ t τ : ℝ) (k : Space 2) :=
  (1-bias δ t τ)*k 0^2+(1+bias δ t τ)*k 1^2

theorem bias_range (hd : δ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    bias δ t τ ∈ Icc (0:ℝ) 1 := by
  have hv := speed_range hτ
  have h (n : ℕ) := pow_le_one₀ (n:=n) hv.1.le hv.2
  have hr := Real.exp_le_one_iff.mpr (by linarith : -8*t ≤ 0)
  have hd' : 0 ≤ 1-δ := sub_nonneg.mpr hd.2
  have hg : (1-δ)*Real.exp (-8*t) ≤ 1 :=
    (mul_le_of_le_one_right hd' hr).trans (sub_le_self 1 hd.1)
  unfold bias
  constructor
  · positivity
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
  apply (mul_le_of_le_one_left (by positivity) hg).trans
  linarith only [h 2,h 4,h 6]

theorem cost_range (hd : δ ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (k : Space 2) :
    cost δ t τ k ∈ Icc 0 (2*frequencyEnergy k) := by
  have hb := bias_range hd ht hτ
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg _))
      (mul_nonneg (add_nonneg zero_le_one hb.1) (sq_nonneg _))
  rw [frequencyEnergy,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hb.1]) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [hb.2]) (sq_nonneg _))

theorem cost_zero (δ t : ℝ) (k : Space 2) :
    cost δ t 0 k = ∑ j, PlaneTilt.matrix 0 δ t j*(k j)^2 := by
  simp [cost,bias,speed,PlaneTilt.matrix,Fin.sum_univ_two]
  ring

theorem cost_noise (δ t τ : ℝ) (k : Space 2) :
    let Q := angularNoiseCovariance (speed τ) (Real.exp (-8*t)) δ;
    -(Q 0*k 0^2 + Q 1*k 1^2)/2 = damp τ (cost δ t τ k) := by
  have he : τ*average τ = (1-speed τ^2)/2 := by linarith only [scaled_average τ]
  simp only [angularNoiseCovariance,ite_true,ite_false,one_ne_zero,damp,he,cost,bias]
  ring

#print axioms cost_range
#print axioms cost_noise

end Pulse

end
end Landau.Sharp
