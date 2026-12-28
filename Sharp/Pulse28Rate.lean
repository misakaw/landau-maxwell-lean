module
public import Sharp.Pulse28Scalar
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

def speed (τ : ℝ) := Real.exp (-τ)
def average (τ : ℝ) := decay (-(2*τ))
def damp (τ a : ℝ) := -(τ*average τ*a)
def turn (τ p : ℝ) := -(2*τ*average τ*p)
def angle (τ z : ℝ) := speed τ*Real.sqrt (1-speed τ^2)*z

def diffDamp (τ a : ℝ) := -(average τ*a)*decay (damp τ a)
def diffTurn (τ p : ℝ) : ℂ := ((-(2*average τ*p):ℝ):ℂ)*spin (turn τ p)
def diffAngle (τ z : ℝ) := -(speed τ^2*average τ*z^2)*Real.sinc (angle τ z/2)^2

def rate (τ a p z : ℝ) : ℂ :=
  diffDamp τ a+(Real.exp (damp τ a):ℂ)*(diffTurn τ p+wave (turn τ p)*diffAngle τ z)

theorem speed_range (ht : 0 ≤ τ) : speed τ ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩

theorem average_range (ht : 0 ≤ τ) : average τ ∈ Icc (0:ℝ) 1 := decay_range (by linarith)

theorem scaled_average (τ : ℝ) : 2*τ*average τ = 1-speed τ^2 := by
  have h := mul_decay (-(2*τ))
  rw [average,speed,← Real.exp_natCast_mul,show (↑(2:ℕ):ℝ)* -τ = -(2*τ) by ring]
  linarith

theorem damp_id (τ a : ℝ) : τ*diffDamp τ a = Real.exp (damp τ a)-1 := by
  rw [← mul_decay,diffDamp]
  unfold damp
  ring

theorem turn_id (τ p : ℝ) : (τ:ℂ)*diffTurn τ p = wave (turn τ p)-1 := by
  rw [← mul_spin,diffTurn]
  unfold turn
  push_cast
  ring

theorem angle_id (ht : 0 ≤ τ) (z : ℝ) :
    τ*diffAngle τ z = Real.cos (angle τ z)-1 := by
  have hv := speed_range ht
  have hh : 0 ≤ 1-speed τ^2 := sub_nonneg.mpr (pow_le_one₀ hv.1.le hv.2)
  have ha : (angle τ z)^2 = 2*τ*(speed τ^2*average τ*z^2) := by
    rw [angle,mul_pow,mul_pow,Real.sq_sqrt hh,← scaled_average]
    ring
  rw [cos_diff,ha,diffAngle]
  ring

theorem rate_id (ht : 0 ≤ τ) (a p z : ℝ) :
    (τ:ℂ)*rate τ a p z =
      (Real.exp (damp τ a):ℂ)*wave (turn τ p)*Real.cos (angle τ z)-1 := by
  have hd : (τ:ℂ)*diffDamp τ a = (Real.exp (damp τ a):ℂ)-1 := by exact_mod_cast damp_id τ a
  have hr : (τ:ℂ)*diffAngle τ z = (Real.cos (angle τ z):ℂ)-1 := by exact_mod_cast angle_id ht z
  unfold rate
  linear_combination hd + (Real.exp (damp τ a):ℂ)*(turn_id τ p) +
    (Real.exp (damp τ a):ℂ)*wave (turn τ p)*hr

theorem rate_zero (a p z : ℝ) :
    rate 0 a p z = -(a:ℂ)-2*Complex.I*p-(z:ℂ)^2 := by
  simp [rate,diffDamp,diffAngle,diffTurn,damp,angle,turn,average,speed]
  ring

#print axioms rate_id
#print axioms rate_zero

end Pulse

end
end Landau.Sharp
