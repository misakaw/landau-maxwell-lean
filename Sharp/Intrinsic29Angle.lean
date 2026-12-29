module
public import Sharp.Intrinsic29Lapse
public import Sharp.Intrinsic29Rotor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Arch (fraction time cutoff rewind gap clock_pos)
variable {G : ℕ → Grid T} {a : ℕ → ℝ} {h j θ : ℝ}
variable {l : ℝ}
def angle (d : ℕ) (ξ r θ : ℝ) :=
  θ * Real.sqrt (width d ξ) * Real.sqrt (pace d ξ r (θ^2))

def outHot (d : ℕ) (ξ r θ : ℝ) :=
  Real.exp (lapse d ξ r (θ^2)+(1-beta d)*instant d ξ r) *
    Real.sqrt (pace d ξ r (θ^2)) * Real.sinc (angle d ξ r θ)

def outCold (d : ℕ) (ξ r θ : ℝ) :=
  Real.exp (beta d*lapse d ξ r (θ^2)-(1-beta d)*instant d ξ r) *
    Real.sqrt (pace d ξ r (θ^2)) * Real.sinc (angle d ξ r θ)

def bias (d : ℕ) (ξ r θ : ℝ) :=
  turnHot (pace d ξ r (θ^2)) (lapse d ξ r (θ^2)) (angle d ξ r θ)

def expand (d : ℕ) (ξ r θ : ℝ) :=
  turnCold (beta d) (width d ξ) (pace d ξ r (θ^2)) (lapse d ξ r (θ^2))

def project (d : ℕ) (ξ r θ : ℝ) :=
  turnPlane (beta d) (width d ξ) (pace d ξ r (θ^2)) (lapse d ξ r (θ^2)) (angle d ξ r θ)

theorem angle_sq (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) :
    angle d ξ r θ ^ 2 = 2*lapse d ξ r (θ^2) := by
  rw [angle,mul_pow,mul_pow,Real.sq_sqrt (width_nonneg hd ha.width),
    Real.sq_sqrt (pace_pos hd ha).le,lapse_eq_pace hd ha]

theorem angle_eq (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) (ht : 0 ≤ θ) :
    angle d ξ r θ = Real.sqrt (2*lapse d ξ r (θ^2)) := by
  rw [← angle_sq hd ha,Real.sqrt_sq]
  unfold angle
  positivity

theorem angle_sin (d : ℕ) (ξ r θ : ℝ) :
    Real.sin (angle d ξ r θ) =
      θ * Real.sqrt (width d ξ) * Real.sqrt (pace d ξ r (θ^2)) *
        Real.sinc (angle d ξ r θ) :=
  sin_eq _

theorem hot_factor (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) :
    Real.exp (lapse d ξ r (θ^2))*Real.cos (angle d ξ r θ) =
      1+θ^2*width d ξ*bias d ξ r θ :=
  turnHot_eq (lapse_eq_pace hd ha) (angle_sq hd ha)

theorem cold_factor (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) :
    Real.exp (beta d*lapse d ξ r (θ^2)) = 1+θ^2*expand d ξ r θ :=
  turnCold_eq (lapse_eq_pace hd ha) _

theorem plane_factor (hd : 4 ≤ d) (ha : Valid ξ r (θ^2)) :
    Real.exp (beta d*lapse d ξ r (θ^2))*(Real.cos (angle d ξ r θ)-1) =
      θ^2*project d ξ r θ :=
  turnPlane_eq (lapse_eq_pace hd ha) (angle_sq hd ha) _

theorem speed_sqrt (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    Real.sqrt (speed d ξ r) = Real.exp ((1-beta d)*instant d ξ r) := by
  rw [speed_exp hd hξ hr,show 2*(1-beta d)*instant d ξ r =
    (1-beta d)*instant d ξ r+(1-beta d)*instant d ξ r by ring,
    Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le]

@[simp] theorem angle_at (d : ℕ) (ξ r : ℝ) : angle d ξ r 0 = 0 := by simp [angle]

theorem outHot_at (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    outHot d ξ r 0 = speed d ξ r := by
  simp [outHot]
  rw [← speed_sqrt hd hξ hr,← sq,Real.sq_sqrt (speed_pos hd hξ hr).le]

theorem outCold_at (hd : 4 ≤ d) (hξ : ξ ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    outCold d ξ r 0 = 1 := by
  simp [outCold,speed_sqrt hd hξ hr,Real.exp_neg,(Real.exp_pos _).ne']

theorem bias_at (d : ℕ) (ξ r : ℝ) : bias d ξ r 0 = 0 := by
  simp [bias,turnHot_at]

theorem center_at (d : ℕ) (ξ r : ℝ) :
    expand d ξ r 0 + beta d*project d ξ r 0 = 0 := by
  simp [expand,project,turn_cancel]

#print axioms hot_factor
#print axioms outCold_at
#print axioms center_at

end Intrinsic
end
end Landau.Sharp
