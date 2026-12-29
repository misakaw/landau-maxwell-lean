module
public import Sharp.SplitHeat29LineWeak
public import Sharp.Line28Limit
public import Sharp.HigherBeam28ExpAsymptotic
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

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

theorem n_pos (hd : 2 ≤ d) : 0 < Axial.n (order d) :=
  add_pos zero_lt_one (one_div_pos.mpr (order_pos hd))

theorem X' (t : ℝ) : HasDerivAt Orbit.clock.u (Orbit.clock.c t) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).exp).sub_const 1).div_const 2
  change HasDerivAt (fun x => (Real.exp (2*x)-1)/2) (Real.exp (2*t)) t
  exact h.congr_deriv (by ring)

theorem X_first : Tendsto (fun t => Orbit.clock.u t/t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply Chord.first_limit (Orbit.clock_valid 0).initial
  simpa [Orbit.clock] using X' 0

theorem c_first : Tendsto (fun t => (Orbit.clock.c t-1)/t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  apply Chord.first_limit (by simp [Orbit.clock])
  apply ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp).sub_const 1).congr_deriv
  norm_num

theorem X_second : Tendsto (fun t => (Orbit.clock.u t-t)/t^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply Chord.quadratic_limit (g:=fun s => Orbit.clock.c s-1)
    (by simp [Orbit.clock]) (fun s => (X' s).sub (hasDerivAt_id' s))
    (by simp [Orbit.clock])
  apply ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp).sub_const 1).congr_deriv
  norm_num

theorem E_scale (hd : 2 ≤ d) :
    Tendsto (fun t => E d t/t) (𝓝[>] (0:ℝ)) (𝓝 (4*Axial.n (order d))) := by
  apply Chord.first_limit (by simp [E,thermalFactor])
  apply (E' hd 0).congr_deriv
  simp only [g,speed,thermalFactor,mul_zero,Real.exp_zero]
  ring

theorem cap_scale (hd : 2 ≤ d) :
    Tendsto (fun t => Line.cap d t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (8*Axial.n (order d))) := by
  have he : Line.cap d = Small.axisVar d := by
    funext s
    rw [Line.cap,Axial.cap,Small.axisVar,unit_eq,order_eq]
  rw [he,show 8*Axial.n (order d) = 2*relaxationRate d by rw [rel_eq hd];ring]
  exact Small.var_slope hd

#print axioms X_second
#print axioms cap_scale

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
