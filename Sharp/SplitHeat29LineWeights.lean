module
public import Sharp.SplitHeat29LineAxes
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

def weight (d : ℕ) (w z v T t : ℝ) :=
  ((w+order d*z)/(d:ℝ))*Real.exp (2*(t-T)) +
    (v-(w+order d*z)/(d:ℝ))*Real.exp (fast d*(t-T))

def R (d : ℕ) (w z T : ℝ) := weight d w z w T
def L (d : ℕ) (w z T : ℝ) := weight d w z z T

theorem weights (k : Fin d) (w z T t : ℝ) :
    evolve (axis k w z) T t = axis k (R d w z T t) (L d w z T t) := by
  funext i
  rw [evolve,avg,axis_sum]
  unfold R L weight axis
  split <;> rfl

theorem R' (hd : 2 ≤ d) (k : Fin d) (w z T t : ℝ) :
    HasDerivAt (R d w z T) (4*R d w z T t - 2*(1/order d)*(order d*L d w z T t)) t := by
  have he := evolve_deriv hd (axis k w z) T t k
  simpa only [weights,axis_others,axis,ite_true] using he

theorem L' (hd : 2 ≤ d) (w z T t : ℝ) :
    HasDerivAt (L d w z T)
      (4*L d w z T t-2*(1/order d)*(R d w z T t+(order d-1)*L d w z T t)) t := by
  let i : Fin d := ⟨1,hd⟩
  let k : Fin d := ⟨0,by omega⟩
  have h : i ≠ k := by simp [i,k]
  have he := evolve_deriv hd (axis k w z) T t i
  simpa only [weights,axis_others,axis,ite_eq_right h] using he

theorem L_pos (hd : 2 ≤ d) {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (ht : t ≤ T) :
    0 < L d w z T t := by
  let i : Fin d := ⟨1,hd⟩
  let k : Fin d := ⟨0,by omega⟩
  have h : i ≠ k := by simp [i,k]
  have hp : ∀ i, 0 < axis k w z i := fun i => by unfold axis;split <;> assumption
  simpa only [weights,axis,ite_eq_right h] using evolve_pos hd hp ht i

theorem weight_top (d : ℕ) (w z v T : ℝ) : weight d w z v T T = v := by simp [weight]

#print axioms R'
#print axioms L'
#print axioms L_pos

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
