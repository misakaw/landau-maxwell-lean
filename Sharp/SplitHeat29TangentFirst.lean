module
public import Sharp.SplitHeat29TangentOrigin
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

def drive (d : ℕ) (s : ℝ) :=
  (Orbit.clock.c s - 4*Axial.n (order d)*Orbit.clock.u s)*thermalFactor d s
def W (d : ℕ) (s : ℝ) := drive d s+1
def hotBase (d : ℕ) (s : ℝ) :=
  2*(W d s-thermalFactor d s) + (Orbit.clock.c s)^2*thermalFactor d s/2 +
  2*Orbit.clock.c s*(-2*Yh d s+Yc d s) + 4*s*Orbit.clock.c s -
    4*Fh d s - dFh d s + 2*Fc d s + 4*s

def hotLin (d : ℕ) (s u v : ℝ) :=
  2*u*W d s - 2*thermalFactor d s*u^2 + (Orbit.clock.c s)^2*thermalFactor d s/2 +
  2*Orbit.clock.c s*(-2*Yh d s+Yc d s) + 4*s*Orbit.clock.c s -
    4*Fh d s - dFh d s + 2*Fc d s + 8*s*v

def coldLin (d : ℕ) (s v : ℝ) :=
  2*v*(-beta d*drive d s-2*beta d*s) + 2*beta d*thermalFactor d s*v^2 -
    (Orbit.clock.c s)^2*thermalFactor d s/2 +
    2*Orbit.clock.c s*(beta d*Yh d s-Axial.n (order d)*Yc d s) +
    2*beta d*Fh d s - 2*Axial.n (order d)*Fc d s + 2*Axial.n (order d)

theorem drive_zero (d : ℕ) : drive d 0 = 1 := by
  simp [drive,R_zero,(clock_zero 0).1,(clock_zero 0).2]

theorem drive_zero' (hd : 2 ≤ d) :
    HasDerivAt (drive d) (2-8*Axial.n (order d)) 0 := by
  apply ((c_zero'.sub (X_zero'.const_mul (4*Axial.n (order d)))).mul
    (R_zero' hd)).congr_deriv
  simp only [Pi.sub_apply,R_zero,(clock_zero 0).1,(clock_zero 0).2]
  ring

theorem hot_zero (hd : 2 ≤ d) : hotBase d 0 = 0 := by
  rw [hotBase,W,drive_zero,R_zero,(clock_zero 0).2,Yh_zero,Yc_zero,Fh_zero,F_zero' hd,Fc]
  ring

theorem cold_zero (d : ℕ) : coldLin d 0 (1/2) = 0 := by
  rw [coldLin,drive_zero,R_zero,(clock_zero 0).2,Yh_zero,Yc_zero,Fh_zero,Fc]
  unfold beta Axial.n
  ring

/-- Cancellation of the full linear term in the axial charge. -/
theorem hotBase_zero' (hd : 2 ≤ d) : HasDerivAt (hotBase d) 0 0 := by
  have ha := (((drive_zero' hd).add_const 1).sub (R_zero' hd)).const_mul 2
  have hb := ((c_zero'.pow 2).mul (R_zero' hd)).div_const 2
  have hc := (c_zero'.const_mul 2).mul (((Yh_zero' hd).const_mul (-2)).add (Yc_zero' hd))
  have hs := (hasDerivAt_id' (0:ℝ)).const_mul 4
  have hx := (((ha.add hb).add hc).add (hs.mul c_zero')).sub ((Fh' hd 0).const_mul 4)
  apply (((hx.sub (F_second hd)).add ((Fc' d 0).const_mul 2)).add hs).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,R_zero,(clock_zero 0).2,Yh_zero,Yc_zero,F_zero' hd]
  unfold beta Axial.n
  norm_num
  ring

#print axioms hotBase_zero'
#print axioms cold_zero

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
