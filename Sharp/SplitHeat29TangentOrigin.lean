module
public import Sharp.SplitHeat29TangentRates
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

theorem X_zero' : HasDerivAt Orbit.clock.u 1 0 := by
  simpa only [(clock_zero 0).2] using X' 0

theorem c_zero' : HasDerivAt Orbit.clock.c 2 0 := by
  simpa only [(clock_zero 0).2,mul_one] using c' 0

theorem R_zero (d : ℕ) : thermalFactor d 0 = 1 := by simp [thermalFactor]
theorem B_zero : Bc 0 = 1 := by simp [Bc]

theorem R_zero' (hd : 2 ≤ d) :
    HasDerivAt (thermalFactor d) (-4*Axial.n (order d)) 0 := by
  simpa only [R_zero,mul_one] using thermal_rate hd 0

theorem F_zero' (hd : 2 ≤ d) : dFh d 0 = 4 := by
  have hq := order_pos hd
  simp only [dFh,dJh_zero,R_zero,(clock_zero 0).1,(clock_zero 0).2,mul_zero,mul_one,
    add_zero,Axial.n]
  field_simp
  ring

theorem F_second (hd : 2 ≤ d) :
    HasDerivAt (dFh d) (-36-20*beta d-8*order d) 0 := by
  have hq := order_pos hd
  have ha := (c_zero'.const_mul (4*(order d+1))).mul (R_zero' hd)
  have hb := ((X_zero'.const_mul (4*(order d+1))).const_add (order d)).mul
    ((R_zero' hd).const_mul (4*Axial.n (order d)))
  apply (((ha.sub hb).add_const 2).add (dJh_zero' hd)).congr_deriv
  simp only [R_zero,(clock_zero 0).1,(clock_zero 0).2,mul_zero,mul_one,add_zero,beta,Axial.n]
  field_simp
  ring

theorem Yh_eq (d : ℕ) (t : ℝ) :
    Yh d t = 2*(order d+1)*Orbit.clock.u t*thermalFactor d t+t+Jh d t/2 := by
  unfold Yh Hh Vh Bh
  ring

theorem Yc_eq (d : ℕ) (t : ℝ) :
    Yc d t = -2*Axial.n (order d)*Orbit.clock.u t*thermalFactor d t+Jc d t/2 := by
  unfold Yc Hc Vc beta Axial.n
  ring

theorem Yh_zero (d : ℕ) : Yh d 0 = 0 := by simp [Yh_eq,Jh,(clock_zero 0).1]
theorem Yc_zero (d : ℕ) : Yc d 0 = 1/2 := by simp [Yc_eq,Jc,Jh,(clock_zero 0).1]

theorem Yh_zero' (hd : 2 ≤ d) : HasDerivAt (Yh d) (2*order d+4) 0 := by
  rw [show Yh d = _ from funext (Yh_eq d)]
  have ha := (X_zero'.const_mul (2*(order d+1))).mul (R_zero' hd)
  apply ((ha.add (hasDerivAt_id' 0)).add ((Jh' hd 0).div_const 2)).congr_deriv
  rw [dJh_zero,R_zero,(clock_zero 0).1]
  ring

theorem Yc_zero' (hd : 2 ≤ d) : HasDerivAt (Yc d) (-3*Axial.n (order d)) 0 := by
  rw [show Yc d = _ from funext (Yc_eq d)]
  have ha := (X_zero'.const_mul (-2*Axial.n (order d))).mul (R_zero' hd)
  have hb := (((hasDerivAt_id' (0:ℝ)).const_mul (-2:ℝ)).exp).sub
    ((Jh' hd 0).const_mul (beta d))
  apply (ha.add (hb.div_const 2)).congr_deriv
  rw [dJh_zero,R_zero,(clock_zero 0).1]
  simp only [mul_zero,Real.exp_zero,Axial.n,beta]
  ring

#print axioms F_second
#print axioms Yc_zero'

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
