module
public import Sharp.Early28Profile
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

theorem hot_edge (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) :
    Tendsto (fun n => edge (ρ n) k (σ n) i k 1 / (τ n)^3)
      atTop (𝓝 (a^3/24)) := by
  have hc := (u.c h.time).div_const 2
  have h₁ := ((hc.add (v.cA i hi)).sub v.hA).pow 2
  have h₂ := ((hc.add (u.coldSign h.time hi)).sub v.hA).pow 2
  have hh := ((h.coldVar u hi).mul h₁).add ((h.coldMean u hi).mul h₂)
  rw [show 6*a*(-a/2+ -7/4*a- -13/6*a)^2 +
    0*(-a/2+ -2*a- -13/6*a)^2 = a^3/24 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold edge angle
  ring

theorem cold_edge (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) :
    Tendsto (fun n => edge (ρ n) k (σ n) k i 1 / (τ n)^2)
      atTop (𝓝 (219/16*a^2)) := by
  have hu := deflect h.time v.hA
  have hv := deflect h.time (v.cA i hi)
  have h₁ := ((((u.cOne h.time).div_const 2).add hu).sub hv).pow 2
  have h₂ := ((((u.c h.time).div_const 2).add (u.hotSign h.time k)).sub (v.cA i hi)).pow 2
  have hh := ((h.hotVar u).mul h₁).add ((h.mean u).mul h₂)
  rw [show 12*a^2*(1/2+1-1/2)^2+3*(-a/2+ -2*a- -7/4*a)^2 = 219/16*a^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold edge angle
  ring

theorem other_edge (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) (hj : j ≠ k) :
    Tendsto (fun n => edge (ρ n) k (σ n) j i 0 / (τ n)^2) atTop (𝓝 0) := by
  have hv := Small.temp_zero (f:=fun n => clockVar (ρ n) (σ n) j) h.time (h.coldVar u hj)
  have hb := Small.temp_zero (f:=fun n => meanSq (ρ n) (σ n) j) h.time (h.coldMean u hj)
  have h₁ := ((v.cA j hj).sub (v.cA i hi)).pow 2
  have h₂ := ((u.coldSign h.time hj).sub (v.cA i hi)).pow 2
  have hh := (hv.mul h₁).add (hb.mul h₂)
  rw [zero_mul,zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold edge angle
  ring

theorem pair_miss (h : Narrow ρ k τ) (u : Slice τ σ a) (v : Slopes ρ k τ σ a)
    (hi : i ≠ k) (hj : j ≠ k) :
    Tendsto (fun n => miss (ρ n) k (σ n) i j / (τ n)^2) atTop (𝓝 0) := by
  have h₁ := ((v.cA i hi).sub (v.cA j hj)).mul (h.diffTemp u hi hj)
  have h₂ := ((u.coldSign h.time hi).sub (v.cA i hi)).mul (h.coldMean u hi)
  have h₃ := ((u.coldSign h.time hj).sub (v.cA j hj)).mul (h.coldMean u hj)
  have hh := (h₁.add h₂).add h₃
  simp only [mul_zero,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold miss
  ring

#print axioms hot_edge
#print axioms cold_edge
#print axioms other_edge
#print axioms pair_miss

end Early

end Dual

end
end Landau.Sharp
