module
public import Sharp.SplitHeat29RectangleWeights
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

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

def shift (T : ℝ) : Profile where
  H t := scale t*(scale T/(1-scale T)-Orbit.clock.u t)
  D t := 2*scale T/(1-scale T)-4*Orbit.clock.u t-
    2*(scale t*(scale T/(1-scale T)-Orbit.clock.u t))
  κ := 0
  axial t := (scale t)^2*(2*scale T-scale t)
  speed t := 2*(1-scale t)*scale t*(4*scale T-3*scale t)

theorem shift_speed (T t : ℝ) :
    HasDerivAt (shift T).axial ((shift T).speed t) t := by
  have h := Chord.scale_ode t
  apply ((h.pow 2).mul (h.const_sub (2*scale T))).congr_deriv
  simp only [shift]
  norm_num
  ring

theorem product (t : ℝ) : scale t*Orbit.clock.c t = 2*Orbit.clock.u t := by
  change (1-Real.exp (-2*t))*Real.exp (2*t) = 2*((Real.exp (2*t)-1)/2)
  rw [sub_mul,← Real.exp_add,show -2*t+2*t=0 by ring,Real.exp_zero]
  ring

theorem shift_diag (T t : ℝ) : HasDerivAt (shift T).H ((shift T).D t) t := by
  apply ((Chord.scale_ode t).mul ((X' t).const_sub (scale T/(1-scale T)))).congr_deriv
  simp only [shift]
  linarith only [product t, show 2*scale T/(1-scale T)=2*(scale T/(1-scale T)) by ring]

theorem clk (t : ℝ) : Orbit.clock.u t = scale t/(2*(1-scale t)) := by
  have ht := remaining t
  have hc : Orbit.clock.c t = 1/(1-scale t) := by
    change Real.exp (2*t) = _
    rw [scale,sub_sub_cancel,neg_mul,Real.exp_neg,one_div,inv_inv]
  have h := product t
  rw [hc] at h
  field_simp at h ⊢
  linarith only [h]

theorem matches_eq (T : ℝ) :
    1/wh T = 2*(shift T).axial T ∧ 1/wc T = 2*(shift T).H T := by
  constructor
  · simp only [wh,shift,one_div,inv_inv]
    ring
  simp only [wc,shift,clk]
  rw [one_div,inv_div]
  have ht := remaining T
  field_simp
  ring

theorem represent {p : Box} (v : State d T t p) :
    (shift T).axial t = p.aH ∧ (shift T).H t = p.aC ∧
      (shift T).speed t = p.da ∧ (shift T).D t = p.db := by
  simp only [shift,v.current,v.last,v.clock_u]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms shift_diag
#print axioms matches_eq
#print axioms represent

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
