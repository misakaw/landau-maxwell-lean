module
public import Sharp.SplitHeat29TangentVariation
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

def dJh (d : ℕ) (t : ℝ) := 2*Real.exp (-2*t)-fast d*Jh d t
def dFh (d : ℕ) (t : ℝ) :=
  4*(order d+1)*Orbit.clock.c t*thermalFactor d t -
  (order d+4*(order d+1)*Orbit.clock.u t)*(4*Axial.n (order d)*thermalFactor d t) +
  2 + dJh d t

theorem Bc' (t : ℝ) : HasDerivAt Bc (-4*Bc t) t := by
  apply ((((hasDerivAt_id' t).const_mul (-2:ℝ)).exp).pow 2).congr_deriv
  unfold Bc
  norm_num
  ring

theorem c' (t : ℝ) : HasDerivAt Orbit.clock.c (2*Orbit.clock.c t) t := by
  apply (((hasDerivAt_id' t).const_mul 2).exp).congr_deriv
  simp only [Orbit.clock];ring

theorem thermal_rate (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (thermalFactor d) (-4*Axial.n (order d)*thermalFactor d t) t := by
  exact (thermal' hd t).congr_deriv (by unfold g speed;ring)

theorem Jh' (hd : 2 ≤ d) (t : ℝ) : HasDerivAt (Jh d) (dJh d t) t := by
  have hq := order_pos hd
  apply (((((hasDerivAt_id' t).const_mul (-2:ℝ)).exp).sub
    (((hasDerivAt_id' t).const_mul (-(fast d))).exp)).div_const (Axial.n (order d))).congr_deriv
  unfold dJh Jh fast Axial.n
  field_simp
  ring

theorem Fh' (hd : 2 ≤ d) (t : ℝ) : HasDerivAt (Fh d) (dFh d t) t := by
  have h := ((X' t).const_mul (4*(order d+1))).const_add (order d)
  apply ((((h.mul (thermal_rate hd t)).add ((hasDerivAt_id' t).const_mul 2)).add
    (Jh' hd t)).sub_const (order d)).congr_deriv
  unfold dFh
  ring

theorem Fc' (d : ℕ) (t : ℝ) :
    HasDerivAt (Fc d) (-2*Axial.n (order d)) t := by
  apply (((hasDerivAt_id' t).const_mul (2*Axial.n (order d))).const_sub (1/4)).congr_deriv
  ring

theorem dJh_zero (d : ℕ) : dJh d 0 = 2 := by simp [dJh,Jh]

theorem dJh_zero' (hd : 2 ≤ d) :
    HasDerivAt (dJh d) (-12-4*beta d) 0 := by
  apply (((((hasDerivAt_id' (0:ℝ)).const_mul (-2:ℝ)).exp).const_mul 2).sub
    ((Jh' hd 0).const_mul (fast d))).congr_deriv
  rw [dJh_zero]
  simp only [beta,fast,mul_zero,Real.exp_zero]
  ring

#print axioms Fh'
#print axioms dJh_zero'

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
