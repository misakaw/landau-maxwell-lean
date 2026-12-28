module
public import Sharp.Early28Slice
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

def remainder (s : ℝ) :=
  3*Axial.timeX s - (1/2+5/4*s)*(1-thermalFactor 3 s)

def rest (s : ℝ) :=
  (1/2+s) - (1/2+5/4*s)*thermalFactor 3 s

theorem thermalSlope :
    Tendsto (fun s => (1-thermalFactor 3 s)/s) (𝓝[>] (0:ℝ)) (𝓝 6) := by
  apply Chord.first_limit (by simp [thermalFactor])
  apply ((Chord.thermal_ode 3 0).const_sub 1).congr_deriv
  simp [thermalFactor,r3]

theorem remainder_limit :
    Tendsto (fun s => remainder s/s^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Chord.quadratic_limit (g:=fun t =>
    3*Axial.r (Axial.timeX t) - 5/4*(1-thermalFactor 3 t) -
    (1/2+5/4*t)*(6*thermalFactor 3 t))
  · simp [remainder,Axial.timeX,thermalFactor]
  · intro t
    apply (((Axial.timeX_deriv t).const_mul 3).sub
      ((((hasDerivAt_id' t).const_mul (5/4:ℝ)).const_add (1/2:ℝ)).mul
        ((Chord.thermal_ode 3 t).const_sub 1))).congr_deriv
    rw [r3]
    ring
  · norm_num [Axial.r,Axial.timeX,thermalFactor]
  apply (((((Axial.timeX_deriv 0).const_sub 1).const_mul 3).sub
    (((Chord.thermal_ode 3 0).const_sub 1).const_mul (5/4:ℝ))).sub
      ((((hasDerivAt_id' (0:ℝ)).const_mul (5/4:ℝ)).const_add (1/2:ℝ)).mul
        ((Chord.thermal_ode 3 0).const_mul 6))).congr_deriv
  norm_num [Axial.r,Axial.timeX,thermalFactor,r3]

theorem rest_limit : Tendsto (fun s => rest s/s) (𝓝[>] (0:ℝ)) (𝓝 (11/4)) := by
  apply Chord.first_limit (by simp [rest,thermalFactor])
  apply (((hasDerivAt_id' (0:ℝ)).const_add (1/2:ℝ)).sub
    ((((hasDerivAt_id' (0:ℝ)).const_mul (5/4:ℝ)).const_add (1/2:ℝ)).mul
      (Chord.thermal_ode 3 0))).congr_deriv
  norm_num [thermalFactor,r3]

def error (μ₀ : Measure (Space 3)) (k : Fin 3) (s : ℝ) :=
  remainder s + diffusivity μ₀ k * rest s

theorem Narrow.scaledError (h : Narrow ρ k τ) (u : Slice τ σ a) :
    Tendsto (fun n => error (ρ n) k (σ n)/(σ n*τ n)) atTop (𝓝 0) := by
  have hu := u.time h.time
  have hh := ((remainder_limit.comp hu).mul u.limit).add (h.thin.mul (rest_limit.comp hu))
  rw [zero_mul,zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards with n
  have ht := h.pos n
  have hs := u.pos n
  simp only [Function.comp_def,error]
  field_simp

#print axioms remainder_limit
#print axioms Narrow.scaledError

end Early

end Dual

end
end Landau.Sharp
