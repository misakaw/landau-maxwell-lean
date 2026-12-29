module
public import Sharp.SplitHeat29LineLinear
public import Sharp.SplitHeat29Margin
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

def trialHeat (T : ℝ) : Profile where
  H t := t*(4*T-2*t)
  D t := 4*T-4*t
  κ := 0
  axial t := t^2*(11*T-5*t)
  speed t := 22*t*T-15*t^2

def hotWeight (T : ℝ) := 1/(12*T^3)
def coldWeight (T : ℝ) := 1/(4*T^2)

theorem heat_side (T t : ℝ) : HasDerivAt (trialHeat T).H ((trialHeat T).D t) t := by
  change HasDerivAt (fun s => s*(4*T-2*s)) (4*T-4*t) t
  apply ((hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul 2).const_sub (4*T))).congr_deriv
  ring

theorem heat_axis (T t : ℝ) : HasDerivAt (trialHeat T).axial ((trialHeat T).speed t) t := by
  change HasDerivAt (fun s => s^2*(11*T-5*s)) (22*t*T-15*t^2) t
  apply (((hasDerivAt_id' t).pow 2).mul
    (((hasDerivAt_id' t).const_mul 5).const_sub (11*T))).congr_deriv
  norm_num
  ring

theorem matchH (T : ℝ) : 1/hotWeight T = 2*(trialHeat T).axial T := by
  simp only [hotWeight,one_div,inv_inv,trialHeat]
  ring

theorem matchC (T : ℝ) : 1/coldWeight T = 2*(trialHeat T).H T := by
  simp only [coldWeight,one_div,inv_inv,trialHeat]
  ring

def beta (d : ℕ) := 1/order d

theorem j_pos (hd : 2 ≤ d) : 0 < beta d := one_div_pos.mpr (order_pos hd)

theorem j_le (hd : 3 ≤ d) : beta d ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  unfold order
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem n_eq (d : ℕ) : Leading.n (beta d) = Axial.n (order d) := rfl

#print axioms heat_axis
#print axioms heat_side

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
